module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part25.Row11175Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part25.Row11175Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11175 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11175_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11175Pattern row11175Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box11175_13_start : Option (Grid 12) := box11175_13_startRows.map Grid.ofRows
private theorem box11175_13_start_eq : (some (angleStart row11175Pattern row11175Cuts (208590549928640, 208959985835573))) = box11175_13_start := by decide +kernel

private def box11175_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_13_start.bind (run row11175Orientation.signs 7 0x82b5b28554ba74a982b5b2857261))).map Grid.toRows)
private def box11175_13_gram0_run0 : Option (Grid 12) := box11175_13_gram0_run0Rows.map Grid.ofRows
private theorem box11175_13_gram0_run0_eq : (box11175_13_start.bind (run row11175Orientation.signs 7 0x82b5b28554ba74a982b5b2857261)) = box11175_13_gram0_run0 := by decide +kernel

private theorem box11175_13_gram0_run : box11175_13_start.bind (run row11175Orientation.signs 7 0x82b5b28554ba74a982b5b2857261) = box11175_13_gram0_run0 :=
  box11175_13_gram0_run0_eq

private def box11175_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_13_gram0_run0 0 0 3 6 (111448605487233) false).map Grid.toRows)
private def box11175_13_gram0_left : Option (Grid 12) := box11175_13_gram0_leftRows.map Grid.ofRows
private theorem box11175_13_gram0_left_eq : splitChild? row11175Orientation.signs box11175_13_gram0_run0 0 0 3 6 (111448605487233) false = box11175_13_gram0_left := by decide +kernel

private def box11175_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_13_gram0_run0 0 0 3 6 (111448605487233) true).map Grid.toRows)
private def box11175_13_gram0_right : Option (Grid 12) := box11175_13_gram0_rightRows.map Grid.ofRows
private theorem box11175_13_gram0_right_eq : splitChild? row11175Orientation.signs box11175_13_gram0_run0 0 0 3 6 (111448605487233) true = box11175_13_gram0_right := by decide +kernel

private theorem box11175_13_gram1_run : box11175_13_gram0_left.bind (run row11175Orientation.signs 0 0x0) = box11175_13_gram0_left :=
  run_from_zero row11175Orientation.signs 0 box11175_13_gram0_left

private def box11175_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_13_gram0_left 0 0 3 4 (105097415515507) false).map Grid.toRows)
private def box11175_13_gram1_left : Option (Grid 12) := box11175_13_gram1_leftRows.map Grid.ofRows
private theorem box11175_13_gram1_left_eq : splitChild? row11175Orientation.signs box11175_13_gram0_left 0 0 3 4 (105097415515507) false = box11175_13_gram1_left := by decide +kernel

private def box11175_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_13_gram0_left 0 0 3 4 (105097415515507) true).map Grid.toRows)
private def box11175_13_gram1_right : Option (Grid 12) := box11175_13_gram1_rightRows.map Grid.ofRows
private theorem box11175_13_gram1_right_eq : splitChild? row11175Orientation.signs box11175_13_gram0_left 0 0 3 4 (105097415515507) true = box11175_13_gram1_right := by decide +kernel

private def box11175_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_13_gram1_left.bind (run row11175Orientation.signs 1 0x3210))).map Grid.toRows)
private def box11175_13_gram2_run0 : Option (Grid 12) := box11175_13_gram2_run0Rows.map Grid.ofRows
private theorem box11175_13_gram2_run0_eq : (box11175_13_gram1_left.bind (run row11175Orientation.signs 1 0x3210)) = box11175_13_gram2_run0 := by decide +kernel

private theorem box11175_13_gram2_run : box11175_13_gram1_left.bind (run row11175Orientation.signs 1 0x3210) = box11175_13_gram2_run0 :=
  box11175_13_gram2_run0_eq

private def box11175_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_13_gram2_run0 0 0 3 6 (69565448794780) false).map Grid.toRows)
private def box11175_13_gram2_left : Option (Grid 12) := box11175_13_gram2_leftRows.map Grid.ofRows
private theorem box11175_13_gram2_left_eq : splitChild? row11175Orientation.signs box11175_13_gram2_run0 0 0 3 6 (69565448794780) false = box11175_13_gram2_left := by decide +kernel

private def box11175_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_13_gram2_run0 0 0 3 6 (69565448794780) true).map Grid.toRows)
private def box11175_13_gram2_right : Option (Grid 12) := box11175_13_gram2_rightRows.map Grid.ofRows
private theorem box11175_13_gram2_right_eq : splitChild? row11175Orientation.signs box11175_13_gram2_run0 0 0 3 6 (69565448794780) true = box11175_13_gram2_right := by decide +kernel

private theorem box11175_13_gram3_run : box11175_13_gram2_left.bind (run row11175Orientation.signs 0 0x0) = box11175_13_gram2_left :=
  run_from_zero row11175Orientation.signs 0 box11175_13_gram2_left

private def box11175_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_13_gram2_left 0 0 3 4 (66389853808917) false).map Grid.toRows)
private def box11175_13_gram3_left : Option (Grid 12) := box11175_13_gram3_leftRows.map Grid.ofRows
private theorem box11175_13_gram3_left_eq : splitChild? row11175Orientation.signs box11175_13_gram2_left 0 0 3 4 (66389853808917) false = box11175_13_gram3_left := by decide +kernel

private def box11175_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_13_gram2_left 0 0 3 4 (66389853808917) true).map Grid.toRows)
private def box11175_13_gram3_right : Option (Grid 12) := box11175_13_gram3_rightRows.map Grid.ofRows
private theorem box11175_13_gram3_right_eq : splitChild? row11175Orientation.signs box11175_13_gram2_left 0 0 3 4 (66389853808917) true = box11175_13_gram3_right := by decide +kernel

private theorem box11175_13_gram4_run : box11175_13_gram3_left.bind (run row11175Orientation.signs 0 0x0) = box11175_13_gram3_left :=
  run_from_zero row11175Orientation.signs 0 box11175_13_gram3_left

private def box11175_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_13_gram3_left 0 0 3 6 (48623870448554) false).map Grid.toRows)
private def box11175_13_gram4_left : Option (Grid 12) := box11175_13_gram4_leftRows.map Grid.ofRows
private theorem box11175_13_gram4_left_eq : splitChild? row11175Orientation.signs box11175_13_gram3_left 0 0 3 6 (48623870448554) false = box11175_13_gram4_left := by decide +kernel

private def box11175_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_13_gram3_left 0 0 3 6 (48623870448554) true).map Grid.toRows)
private def box11175_13_gram4_right : Option (Grid 12) := box11175_13_gram4_rightRows.map Grid.ofRows
private theorem box11175_13_gram4_right_eq : splitChild? row11175Orientation.signs box11175_13_gram3_left 0 0 3 6 (48623870448554) true = box11175_13_gram4_right := by decide +kernel

private def box11175_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_13_gram4_left.bind (run row11175Orientation.signs 2 0x93646031))).map Grid.toRows)
private def box11175_13_gram5_run0 : Option (Grid 12) := box11175_13_gram5_run0Rows.map Grid.ofRows
private theorem box11175_13_gram5_run0_eq : (box11175_13_gram4_left.bind (run row11175Orientation.signs 2 0x93646031)) = box11175_13_gram5_run0 := by decide +kernel

private theorem box11175_13_gram5_run : box11175_13_gram4_left.bind (run row11175Orientation.signs 2 0x93646031) = box11175_13_gram5_run0 :=
  box11175_13_gram5_run0_eq

private def box11175_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_13_gram5_run0 0 0 3 4 (47036072955622) false).map Grid.toRows)
private def box11175_13_gram5_left : Option (Grid 12) := box11175_13_gram5_leftRows.map Grid.ofRows
private theorem box11175_13_gram5_left_eq : splitChild? row11175Orientation.signs box11175_13_gram5_run0 0 0 3 4 (47036072955622) false = box11175_13_gram5_left := by decide +kernel

private def box11175_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_13_gram5_run0 0 0 3 4 (47036072955622) true).map Grid.toRows)
private def box11175_13_gram5_right : Option (Grid 12) := box11175_13_gram5_rightRows.map Grid.ofRows
private theorem box11175_13_gram5_right_eq : splitChild? row11175Orientation.signs box11175_13_gram5_run0 0 0 3 4 (47036072955622) true = box11175_13_gram5_right := by decide +kernel

private def box11175_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_13_gram5_left.bind (run row11175Orientation.signs 23 0x84323261213082b5b2853284426382b5b2858243326082b5b2858493824360313260936484936143604393414031))).map Grid.toRows)
private def box11175_13_gram6_run0 : Option (Grid 12) := box11175_13_gram6_run0Rows.map Grid.ofRows
private theorem box11175_13_gram6_run0_eq : (box11175_13_gram5_left.bind (run row11175Orientation.signs 23 0x84323261213082b5b2853284426382b5b2858243326082b5b2858493824360313260936484936143604393414031)) = box11175_13_gram6_run0 := by decide +kernel

private theorem box11175_13_gram6_run : box11175_13_gram5_left.bind (run row11175Orientation.signs 23 0x84323261213082b5b2853284426382b5b2858243326082b5b2858493824360313260936484936143604393414031) = box11175_13_gram6_run0 :=
  box11175_13_gram6_run0_eq

def box11175_13_gram6 : Tree 12 := .close 23 0x84323261213082b5b2853284426382b5b2858243326082b5b2858493824360313260936484936143604393414031
private theorem box11175_13_gram6_checked : box11175_13_gram6.checkToFrom row11175Orientation.signs (fun _ => false) box11175_13_gram5_left = true :=
  Tree.checkToFrom_close_eq box11175_13_gram6_run (by decide +kernel)

private def box11175_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_13_gram5_right.bind (run row11175Orientation.signs 11 0x8432324082b5b2858493426382433240936484934031))).map Grid.toRows)
private def box11175_13_gram7_run0 : Option (Grid 12) := box11175_13_gram7_run0Rows.map Grid.ofRows
private theorem box11175_13_gram7_run0_eq : (box11175_13_gram5_right.bind (run row11175Orientation.signs 11 0x8432324082b5b2858493426382433240936484934031)) = box11175_13_gram7_run0 := by decide +kernel

private theorem box11175_13_gram7_run : box11175_13_gram5_right.bind (run row11175Orientation.signs 11 0x8432324082b5b2858493426382433240936484934031) = box11175_13_gram7_run0 :=
  box11175_13_gram7_run0_eq

def box11175_13_gram7 : Tree 12 := .close 11 0x8432324082b5b2858493426382433240936484934031
private theorem box11175_13_gram7_checked : box11175_13_gram7.checkToFrom row11175Orientation.signs (fun _ => false) box11175_13_gram5_right = true :=
  Tree.checkToFrom_close_eq box11175_13_gram7_run (by decide +kernel)

def box11175_13_gram5 : Tree 12 := .split 2 0x93646031 3 4 (47036072955622) box11175_13_gram6 box11175_13_gram7
private theorem box11175_13_gram5_checked : box11175_13_gram5.checkToFrom row11175Orientation.signs (fun _ => false) box11175_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box11175_13_gram5_run box11175_13_gram5_left_eq box11175_13_gram5_right_eq box11175_13_gram6_checked box11175_13_gram7_checked

private def box11175_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_13_gram4_right.bind (run row11175Orientation.signs 1 0x9364))).map Grid.toRows)
private def box11175_13_gram8_run0 : Option (Grid 12) := box11175_13_gram8_run0Rows.map Grid.ofRows
private theorem box11175_13_gram8_run0_eq : (box11175_13_gram4_right.bind (run row11175Orientation.signs 1 0x9364)) = box11175_13_gram8_run0 := by decide +kernel

private theorem box11175_13_gram8_run : box11175_13_gram4_right.bind (run row11175Orientation.signs 1 0x9364) = box11175_13_gram8_run0 :=
  box11175_13_gram8_run0_eq

private def box11175_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_13_gram8_run0 0 0 3 4 (47036072955622) false).map Grid.toRows)
private def box11175_13_gram8_left : Option (Grid 12) := box11175_13_gram8_leftRows.map Grid.ofRows
private theorem box11175_13_gram8_left_eq : splitChild? row11175Orientation.signs box11175_13_gram8_run0 0 0 3 4 (47036072955622) false = box11175_13_gram8_left := by decide +kernel

private def box11175_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_13_gram8_run0 0 0 3 4 (47036072955622) true).map Grid.toRows)
private def box11175_13_gram8_right : Option (Grid 12) := box11175_13_gram8_rightRows.map Grid.ofRows
private theorem box11175_13_gram8_right_eq : splitChild? row11175Orientation.signs box11175_13_gram8_run0 0 0 3 4 (47036072955622) true = box11175_13_gram8_right := by decide +kernel

private def box11175_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_13_gram8_left.bind (run row11175Orientation.signs 13 0x82b5b28582436031326061948493914360319364814360434031))).map Grid.toRows)
private def box11175_13_gram9_run0 : Option (Grid 12) := box11175_13_gram9_run0Rows.map Grid.ofRows
private theorem box11175_13_gram9_run0_eq : (box11175_13_gram8_left.bind (run row11175Orientation.signs 13 0x82b5b28582436031326061948493914360319364814360434031)) = box11175_13_gram9_run0 := by decide +kernel

private theorem box11175_13_gram9_run : box11175_13_gram8_left.bind (run row11175Orientation.signs 13 0x82b5b28582436031326061948493914360319364814360434031) = box11175_13_gram9_run0 :=
  box11175_13_gram9_run0_eq

private def box11175_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_13_gram9_run0 0 0 3 6 (59094659621667) false).map Grid.toRows)
private def box11175_13_gram9_left : Option (Grid 12) := box11175_13_gram9_leftRows.map Grid.ofRows
private theorem box11175_13_gram9_left_eq : splitChild? row11175Orientation.signs box11175_13_gram9_run0 0 0 3 6 (59094659621667) false = box11175_13_gram9_left := by decide +kernel

private def box11175_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_13_gram9_run0 0 0 3 6 (59094659621667) true).map Grid.toRows)
private def box11175_13_gram9_right : Option (Grid 12) := box11175_13_gram9_rightRows.map Grid.ofRows
private theorem box11175_13_gram9_right_eq : splitChild? row11175Orientation.signs box11175_13_gram9_run0 0 0 3 6 (59094659621667) true = box11175_13_gram9_right := by decide +kernel

private def box11175_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_13_gram9_left.bind (run row11175Orientation.signs 27 0x438284323261213082b5b285328442638243326082b5b28532848493426382436031326082b5b2859364426382436143604360313260))).map Grid.toRows)
private def box11175_13_gram10_run0 : Option (Grid 12) := box11175_13_gram10_run0Rows.map Grid.ofRows
private theorem box11175_13_gram10_run0_eq : (box11175_13_gram9_left.bind (run row11175Orientation.signs 27 0x438284323261213082b5b285328442638243326082b5b28532848493426382436031326082b5b2859364426382436143604360313260)) = box11175_13_gram10_run0 := by decide +kernel

private theorem box11175_13_gram10_run : box11175_13_gram9_left.bind (run row11175Orientation.signs 27 0x438284323261213082b5b285328442638243326082b5b28532848493426382436031326082b5b2859364426382436143604360313260) = box11175_13_gram10_run0 :=
  box11175_13_gram10_run0_eq

def box11175_13_gram10 : Tree 12 := .close 27 0x438284323261213082b5b285328442638243326082b5b28532848493426382436031326082b5b2859364426382436143604360313260
private theorem box11175_13_gram10_checked : box11175_13_gram10.checkToFrom row11175Orientation.signs (fun _ => false) box11175_13_gram9_left = true :=
  Tree.checkToFrom_close_eq box11175_13_gram10_run (by decide +kernel)

private def box11175_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_13_gram9_right.bind (run row11175Orientation.signs 32 0x97647463743272613261213097ba74ba32847263426382433261b721213082b5b285b1a43284726342638243b482b1823261213082b5b2853284426382b5b28532847163824382b5b28561948493426382439143326082b5b28593648243604360313260))).map Grid.toRows)
private def box11175_13_gram11_run0 : Option (Grid 12) := box11175_13_gram11_run0Rows.map Grid.ofRows
private theorem box11175_13_gram11_run0_eq : (box11175_13_gram9_right.bind (run row11175Orientation.signs 32 0x97647463743272613261213097ba74ba32847263426382433261b721213082b5b285b1a43284726342638243b482b1823261213082b5b2853284426382b5b28532847163824382b5b28561948493426382439143326082b5b28593648243604360313260)) = box11175_13_gram11_run0 := by decide +kernel

private def box11175_13_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_13_gram11_run0.bind (run row11175Orientation.signs 18 0x97647463743272613261213097ba74ba32847263426382433261b721213082b5b285b1a4))).map Grid.toRows)
private def box11175_13_gram11_run32 : Option (Grid 12) := box11175_13_gram11_run32Rows.map Grid.ofRows
private theorem box11175_13_gram11_run32_eq : (box11175_13_gram11_run0.bind (run row11175Orientation.signs 18 0x97647463743272613261213097ba74ba32847263426382433261b721213082b5b285b1a4)) = box11175_13_gram11_run32 := by decide +kernel

private theorem box11175_13_gram11_run : box11175_13_gram9_right.bind (run row11175Orientation.signs 50 0x97647463743272613261213097ba74ba32847263426382433261b721213082b5b285b1a43284726342638243b482b1823261213082b5b2853284426382b5b28532847163824382b5b28561948493426382439143326082b5b28593648243604360313260) = box11175_13_gram11_run32 :=
  run_from_eq row11175Orientation.signs 32 18 0x97647463743272613261213097ba74ba32847263426382433261b721213082b5b285b1a43284726342638243b482b1823261213082b5b2853284426382b5b28532847163824382b5b28561948493426382439143326082b5b28593648243604360313260 box11175_13_gram11_run0_eq (box11175_13_gram11_run32_eq)

def box11175_13_gram11 : Tree 12 := .close 50 0x97647463743272613261213097ba74ba32847263426382433261b721213082b5b285b1a43284726342638243b482b1823261213082b5b2853284426382b5b28532847163824382b5b28561948493426382439143326082b5b28593648243604360313260
private theorem box11175_13_gram11_checked : box11175_13_gram11.checkToFrom row11175Orientation.signs (fun _ => false) box11175_13_gram9_right = true :=
  Tree.checkToFrom_close_eq box11175_13_gram11_run (by decide +kernel)

def box11175_13_gram9 : Tree 12 := .split 13 0x82b5b28582436031326061948493914360319364814360434031 3 6 (59094659621667) box11175_13_gram10 box11175_13_gram11
private theorem box11175_13_gram9_checked : box11175_13_gram9.checkToFrom row11175Orientation.signs (fun _ => false) box11175_13_gram8_left = true :=
  Tree.checkToFrom_split_eq box11175_13_gram9_run box11175_13_gram9_left_eq box11175_13_gram9_right_eq box11175_13_gram10_checked box11175_13_gram11_checked

private def box11175_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_13_gram8_right.bind (run row11175Orientation.signs 15 0x8432842082b5b28584934263824380438490324093648493904390414031))).map Grid.toRows)
private def box11175_13_gram12_run0 : Option (Grid 12) := box11175_13_gram12_run0Rows.map Grid.ofRows
private theorem box11175_13_gram12_run0_eq : (box11175_13_gram8_right.bind (run row11175Orientation.signs 15 0x8432842082b5b28584934263824380438490324093648493904390414031)) = box11175_13_gram12_run0 := by decide +kernel

private theorem box11175_13_gram12_run : box11175_13_gram8_right.bind (run row11175Orientation.signs 15 0x8432842082b5b28584934263824380438490324093648493904390414031) = box11175_13_gram12_run0 :=
  box11175_13_gram12_run0_eq

def box11175_13_gram12 : Tree 12 := .close 15 0x8432842082b5b28584934263824380438490324093648493904390414031
private theorem box11175_13_gram12_checked : box11175_13_gram12.checkToFrom row11175Orientation.signs (fun _ => false) box11175_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box11175_13_gram12_run (by decide +kernel)

def box11175_13_gram8 : Tree 12 := .split 1 0x9364 3 4 (47036072955622) box11175_13_gram9 box11175_13_gram12
private theorem box11175_13_gram8_checked : box11175_13_gram8.checkToFrom row11175Orientation.signs (fun _ => false) box11175_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box11175_13_gram8_run box11175_13_gram8_left_eq box11175_13_gram8_right_eq box11175_13_gram9_checked box11175_13_gram12_checked

def box11175_13_gram4 : Tree 12 := .split 0 0x0 3 6 (48623870448554) box11175_13_gram5 box11175_13_gram8
private theorem box11175_13_gram4_checked : box11175_13_gram4.checkToFrom row11175Orientation.signs (fun _ => false) box11175_13_gram3_left = true :=
  Tree.checkToFrom_split_eq box11175_13_gram4_run box11175_13_gram4_left_eq box11175_13_gram4_right_eq box11175_13_gram5_checked box11175_13_gram8_checked

private def box11175_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_13_gram3_right.bind (run row11175Orientation.signs 19 0x82b5b2858240849682b5b28586528240849682b5b2858652213082b5b2858265653232404031))).map Grid.toRows)
private def box11175_13_gram13_run0 : Option (Grid 12) := box11175_13_gram13_run0Rows.map Grid.ofRows
private theorem box11175_13_gram13_run0_eq : (box11175_13_gram3_right.bind (run row11175Orientation.signs 19 0x82b5b2858240849682b5b28586528240849682b5b2858652213082b5b2858265653232404031)) = box11175_13_gram13_run0 := by decide +kernel

private theorem box11175_13_gram13_run : box11175_13_gram3_right.bind (run row11175Orientation.signs 19 0x82b5b2858240849682b5b28586528240849682b5b2858652213082b5b2858265653232404031) = box11175_13_gram13_run0 :=
  box11175_13_gram13_run0_eq

private def box11175_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_13_gram13_run0 0 0 3 6 (48623870448554) false).map Grid.toRows)
private def box11175_13_gram13_left : Option (Grid 12) := box11175_13_gram13_leftRows.map Grid.ofRows
private theorem box11175_13_gram13_left_eq : splitChild? row11175Orientation.signs box11175_13_gram13_run0 0 0 3 6 (48623870448554) false = box11175_13_gram13_left := by decide +kernel

private def box11175_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_13_gram13_run0 0 0 3 6 (48623870448554) true).map Grid.toRows)
private def box11175_13_gram13_right : Option (Grid 12) := box11175_13_gram13_rightRows.map Grid.ofRows
private theorem box11175_13_gram13_right_eq : splitChild? row11175Orientation.signs box11175_13_gram13_run0 0 0 3 6 (48623870448554) true = box11175_13_gram13_right := by decide +kernel

private def box11175_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_13_gram13_left.bind (run row11175Orientation.signs 32 0x42baa276b285a67474838243b4828432873184318130813282b5b285826381638062865282b5b2858263865282b5b2858263865282b5b2858263865282b5b285876382637263865265326031))).map Grid.toRows)
private def box11175_13_gram14_run0 : Option (Grid 12) := box11175_13_gram14_run0Rows.map Grid.ofRows
private theorem box11175_13_gram14_run0_eq : (box11175_13_gram13_left.bind (run row11175Orientation.signs 32 0x42baa276b285a67474838243b4828432873184318130813282b5b285826381638062865282b5b2858263865282b5b2858263865282b5b2858263865282b5b285876382637263865265326031)) = box11175_13_gram14_run0 := by decide +kernel

private def box11175_13_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_13_gram14_run0.bind (run row11175Orientation.signs 6 0x42baa276b285a67474838243))).map Grid.toRows)
private def box11175_13_gram14_run32 : Option (Grid 12) := box11175_13_gram14_run32Rows.map Grid.ofRows
private theorem box11175_13_gram14_run32_eq : (box11175_13_gram14_run0.bind (run row11175Orientation.signs 6 0x42baa276b285a67474838243)) = box11175_13_gram14_run32 := by decide +kernel

private theorem box11175_13_gram14_run : box11175_13_gram13_left.bind (run row11175Orientation.signs 38 0x42baa276b285a67474838243b4828432873184318130813282b5b285826381638062865282b5b2858263865282b5b2858263865282b5b2858263865282b5b285876382637263865265326031) = box11175_13_gram14_run32 :=
  run_from_eq row11175Orientation.signs 32 6 0x42baa276b285a67474838243b4828432873184318130813282b5b285826381638062865282b5b2858263865282b5b2858263865282b5b2858263865282b5b285876382637263865265326031 box11175_13_gram14_run0_eq (box11175_13_gram14_run32_eq)

def box11175_13_gram14 : Tree 12 := .close 38 0x42baa276b285a67474838243b4828432873184318130813282b5b285826381638062865282b5b2858263865282b5b2858263865282b5b2858263865282b5b285876382637263865265326031
private theorem box11175_13_gram14_checked : box11175_13_gram14.checkToFrom row11175Orientation.signs (fun _ => false) box11175_13_gram13_left = true :=
  Tree.checkToFrom_close_eq box11175_13_gram14_run (by decide +kernel)

private def box11175_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_13_gram13_right.bind (run row11175Orientation.signs 13 0x826363828652863282b5b2858263865282b5b285826386526532))).map Grid.toRows)
private def box11175_13_gram15_run0 : Option (Grid 12) := box11175_13_gram15_run0Rows.map Grid.ofRows
private theorem box11175_13_gram15_run0_eq : (box11175_13_gram13_right.bind (run row11175Orientation.signs 13 0x826363828652863282b5b2858263865282b5b285826386526532)) = box11175_13_gram15_run0 := by decide +kernel

private theorem box11175_13_gram15_run : box11175_13_gram13_right.bind (run row11175Orientation.signs 13 0x826363828652863282b5b2858263865282b5b285826386526532) = box11175_13_gram15_run0 :=
  box11175_13_gram15_run0_eq

def box11175_13_gram15 : Tree 12 := .close 13 0x826363828652863282b5b2858263865282b5b285826386526532
private theorem box11175_13_gram15_checked : box11175_13_gram15.checkToFrom row11175Orientation.signs (fun _ => false) box11175_13_gram13_right = true :=
  Tree.checkToFrom_close_eq box11175_13_gram15_run (by decide +kernel)

def box11175_13_gram13 : Tree 12 := .split 19 0x82b5b2858240849682b5b28586528240849682b5b2858652213082b5b2858265653232404031 3 6 (48623870448554) box11175_13_gram14 box11175_13_gram15
private theorem box11175_13_gram13_checked : box11175_13_gram13.checkToFrom row11175Orientation.signs (fun _ => false) box11175_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box11175_13_gram13_run box11175_13_gram13_left_eq box11175_13_gram13_right_eq box11175_13_gram14_checked box11175_13_gram15_checked

def box11175_13_gram3 : Tree 12 := .split 0 0x0 3 4 (66389853808917) box11175_13_gram4 box11175_13_gram13
private theorem box11175_13_gram3_checked : box11175_13_gram3.checkToFrom row11175Orientation.signs (fun _ => false) box11175_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box11175_13_gram3_run box11175_13_gram3_left_eq box11175_13_gram3_right_eq box11175_13_gram4_checked box11175_13_gram13_checked

private theorem box11175_13_gram16_run : box11175_13_gram2_right.bind (run row11175Orientation.signs 0 0x0) = box11175_13_gram2_right :=
  run_from_zero row11175Orientation.signs 0 box11175_13_gram2_right

private def box11175_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_13_gram2_right 0 0 3 4 (66389853808917) false).map Grid.toRows)
private def box11175_13_gram16_left : Option (Grid 12) := box11175_13_gram16_leftRows.map Grid.ofRows
private theorem box11175_13_gram16_left_eq : splitChild? row11175Orientation.signs box11175_13_gram2_right 0 0 3 4 (66389853808917) false = box11175_13_gram16_left := by decide +kernel

private def box11175_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_13_gram2_right 0 0 3 4 (66389853808917) true).map Grid.toRows)
private def box11175_13_gram16_right : Option (Grid 12) := box11175_13_gram16_rightRows.map Grid.ofRows
private theorem box11175_13_gram16_right_eq : splitChild? row11175Orientation.signs box11175_13_gram2_right 0 0 3 4 (66389853808917) true = box11175_13_gram16_right := by decide +kernel

private theorem box11175_13_gram17_run : box11175_13_gram16_left.bind (run row11175Orientation.signs 0 0x0) = box11175_13_gram16_left :=
  run_from_zero row11175Orientation.signs 0 box11175_13_gram16_left

private def box11175_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_13_gram16_left 0 0 3 6 (90507027141006) false).map Grid.toRows)
private def box11175_13_gram17_left : Option (Grid 12) := box11175_13_gram17_leftRows.map Grid.ofRows
private theorem box11175_13_gram17_left_eq : splitChild? row11175Orientation.signs box11175_13_gram16_left 0 0 3 6 (90507027141006) false = box11175_13_gram17_left := by decide +kernel

private def box11175_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_13_gram16_left 0 0 3 6 (90507027141006) true).map Grid.toRows)
private def box11175_13_gram17_right : Option (Grid 12) := box11175_13_gram17_rightRows.map Grid.ofRows
private theorem box11175_13_gram17_right_eq : splitChild? row11175Orientation.signs box11175_13_gram16_left 0 0 3 6 (90507027141006) true = box11175_13_gram17_right := by decide +kernel

private def box11175_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_13_gram17_left.bind (run row11175Orientation.signs 1 0x5463))).map Grid.toRows)
private def box11175_13_gram18_run0 : Option (Grid 12) := box11175_13_gram18_run0Rows.map Grid.ofRows
private theorem box11175_13_gram18_run0_eq : (box11175_13_gram17_left.bind (run row11175Orientation.signs 1 0x5463)) = box11175_13_gram18_run0 := by decide +kernel

private theorem box11175_13_gram18_run : box11175_13_gram17_left.bind (run row11175Orientation.signs 1 0x5463) = box11175_13_gram18_run0 :=
  box11175_13_gram18_run0_eq

private def box11175_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_13_gram18_run0 0 0 3 4 (47036072955622) false).map Grid.toRows)
private def box11175_13_gram18_left : Option (Grid 12) := box11175_13_gram18_leftRows.map Grid.ofRows
private theorem box11175_13_gram18_left_eq : splitChild? row11175Orientation.signs box11175_13_gram18_run0 0 0 3 4 (47036072955622) false = box11175_13_gram18_left := by decide +kernel

private def box11175_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_13_gram18_run0 0 0 3 4 (47036072955622) true).map Grid.toRows)
private def box11175_13_gram18_right : Option (Grid 12) := box11175_13_gram18_rightRows.map Grid.ofRows
private theorem box11175_13_gram18_right_eq : splitChild? row11175Orientation.signs box11175_13_gram18_run0 0 0 3 4 (47036072955622) true = box11175_13_gram18_right := by decide +kernel

private def box11175_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_13_gram18_left.bind (run row11175Orientation.signs 1 0x4031))).map Grid.toRows)
private def box11175_13_gram19_run0 : Option (Grid 12) := box11175_13_gram19_run0Rows.map Grid.ofRows
private theorem box11175_13_gram19_run0_eq : (box11175_13_gram18_left.bind (run row11175Orientation.signs 1 0x4031)) = box11175_13_gram19_run0 := by decide +kernel

private theorem box11175_13_gram19_run : box11175_13_gram18_left.bind (run row11175Orientation.signs 1 0x4031) = box11175_13_gram19_run0 :=
  box11175_13_gram19_run0_eq

private def box11175_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_13_gram19_run0 0 0 3 6 (80036237967893) false).map Grid.toRows)
private def box11175_13_gram19_left : Option (Grid 12) := box11175_13_gram19_leftRows.map Grid.ofRows
private theorem box11175_13_gram19_left_eq : splitChild? row11175Orientation.signs box11175_13_gram19_run0 0 0 3 6 (80036237967893) false = box11175_13_gram19_left := by decide +kernel

private def box11175_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_13_gram19_run0 0 0 3 6 (80036237967893) true).map Grid.toRows)
private def box11175_13_gram19_right : Option (Grid 12) := box11175_13_gram19_rightRows.map Grid.ofRows
private theorem box11175_13_gram19_right_eq : splitChild? row11175Orientation.signs box11175_13_gram19_run0 0 0 3 6 (80036237967893) true = box11175_13_gram19_right := by decide +kernel

private def box11175_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_13_gram19_left.bind (run row11175Orientation.signs 12 0x82b5b2857263824332606031849393647063614360436031))).map Grid.toRows)
private def box11175_13_gram20_run0 : Option (Grid 12) := box11175_13_gram20_run0Rows.map Grid.ofRows
private theorem box11175_13_gram20_run0_eq : (box11175_13_gram19_left.bind (run row11175Orientation.signs 12 0x82b5b2857263824332606031849393647063614360436031)) = box11175_13_gram20_run0 := by decide +kernel

private theorem box11175_13_gram20_run : box11175_13_gram19_left.bind (run row11175Orientation.signs 12 0x82b5b2857263824332606031849393647063614360436031) = box11175_13_gram20_run0 :=
  box11175_13_gram20_run0_eq

private def box11175_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_13_gram20_run0 0 0 3 4 (37359182528975) false).map Grid.toRows)
private def box11175_13_gram20_left : Option (Grid 12) := box11175_13_gram20_leftRows.map Grid.ofRows
private theorem box11175_13_gram20_left_eq : splitChild? row11175Orientation.signs box11175_13_gram20_run0 0 0 3 4 (37359182528975) false = box11175_13_gram20_left := by decide +kernel

private def box11175_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_13_gram20_run0 0 0 3 4 (37359182528975) true).map Grid.toRows)
private def box11175_13_gram20_right : Option (Grid 12) := box11175_13_gram20_rightRows.map Grid.ofRows
private theorem box11175_13_gram20_right_eq : splitChild? row11175Orientation.signs box11175_13_gram20_run0 0 0 3 4 (37359182528975) true = box11175_13_gram20_right := by decide +kernel

private def box11175_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_13_gram20_left.bind (run row11175Orientation.signs 31 0xb721213072b9b7a9b285b1a43284a964a1648493b1837263426382433260b398a69782b5b285a67497649364849374637163824381436143604340317430))).map Grid.toRows)
private def box11175_13_gram21_run0 : Option (Grid 12) := box11175_13_gram21_run0Rows.map Grid.ofRows
private theorem box11175_13_gram21_run0_eq : (box11175_13_gram20_left.bind (run row11175Orientation.signs 31 0xb721213072b9b7a9b285b1a43284a964a1648493b1837263426382433260b398a69782b5b285a67497649364849374637163824381436143604340317430)) = box11175_13_gram21_run0 := by decide +kernel

private theorem box11175_13_gram21_run : box11175_13_gram20_left.bind (run row11175Orientation.signs 31 0xb721213072b9b7a9b285b1a43284a964a1648493b1837263426382433260b398a69782b5b285a67497649364849374637163824381436143604340317430) = box11175_13_gram21_run0 :=
  box11175_13_gram21_run0_eq

def box11175_13_gram21 : Tree 12 := .close 31 0xb721213072b9b7a9b285b1a43284a964a1648493b1837263426382433260b398a69782b5b285a67497649364849374637163824381436143604340317430
private theorem box11175_13_gram21_checked : box11175_13_gram21.checkToFrom row11175Orientation.signs (fun _ => false) box11175_13_gram20_left = true :=
  Tree.checkToFrom_close_eq box11175_13_gram21_run (by decide +kernel)

private def box11175_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_13_gram20_right.bind (run row11175Orientation.signs 16 0xb285b274b473726342638243b4723240b7a9b398b28597649364746340317430))).map Grid.toRows)
private def box11175_13_gram22_run0 : Option (Grid 12) := box11175_13_gram22_run0Rows.map Grid.ofRows
private theorem box11175_13_gram22_run0_eq : (box11175_13_gram20_right.bind (run row11175Orientation.signs 16 0xb285b274b473726342638243b4723240b7a9b398b28597649364746340317430)) = box11175_13_gram22_run0 := by decide +kernel

private theorem box11175_13_gram22_run : box11175_13_gram20_right.bind (run row11175Orientation.signs 16 0xb285b274b473726342638243b4723240b7a9b398b28597649364746340317430) = box11175_13_gram22_run0 :=
  box11175_13_gram22_run0_eq

def box11175_13_gram22 : Tree 12 := .close 16 0xb285b274b473726342638243b4723240b7a9b398b28597649364746340317430
private theorem box11175_13_gram22_checked : box11175_13_gram22.checkToFrom row11175Orientation.signs (fun _ => false) box11175_13_gram20_right = true :=
  Tree.checkToFrom_close_eq box11175_13_gram22_run (by decide +kernel)

def box11175_13_gram20 : Tree 12 := .split 12 0x82b5b2857263824332606031849393647063614360436031 3 4 (37359182528975) box11175_13_gram21 box11175_13_gram22
private theorem box11175_13_gram20_checked : box11175_13_gram20.checkToFrom row11175Orientation.signs (fun _ => false) box11175_13_gram19_left = true :=
  Tree.checkToFrom_split_eq box11175_13_gram20_run box11175_13_gram20_left_eq box11175_13_gram20_right_eq box11175_13_gram21_checked box11175_13_gram22_checked

private def box11175_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_13_gram19_right.bind (run row11175Orientation.signs 3 0x93647163a643))).map Grid.toRows)
private def box11175_13_gram23_run0 : Option (Grid 12) := box11175_13_gram23_run0Rows.map Grid.ofRows
private theorem box11175_13_gram23_run0_eq : (box11175_13_gram19_right.bind (run row11175Orientation.signs 3 0x93647163a643)) = box11175_13_gram23_run0 := by decide +kernel

private theorem box11175_13_gram23_run : box11175_13_gram19_right.bind (run row11175Orientation.signs 3 0x93647163a643) = box11175_13_gram23_run0 :=
  box11175_13_gram23_run0_eq

private def box11175_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_13_gram23_run0 0 0 3 4 (37359182528975) false).map Grid.toRows)
private def box11175_13_gram23_left : Option (Grid 12) := box11175_13_gram23_leftRows.map Grid.ofRows
private theorem box11175_13_gram23_left_eq : splitChild? row11175Orientation.signs box11175_13_gram23_run0 0 0 3 4 (37359182528975) false = box11175_13_gram23_left := by decide +kernel

private def box11175_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_13_gram23_run0 0 0 3 4 (37359182528975) true).map Grid.toRows)
private def box11175_13_gram23_right : Option (Grid 12) := box11175_13_gram23_rightRows.map Grid.ofRows
private theorem box11175_13_gram23_right_eq : splitChild? row11175Orientation.signs box11175_13_gram23_run0 0 0 3 4 (37359182528975) true = box11175_13_gram23_right := by decide +kernel

private def box11175_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_13_gram23_left.bind (run row11175Orientation.signs 32 0x97bab7a4b482b7212170b285b1a4b483b18372637163706382437261326082b5b285a964a16484938243603132402140b398a67493648493746381436143604374314031))).map Grid.toRows)
private def box11175_13_gram24_run0 : Option (Grid 12) := box11175_13_gram24_run0Rows.map Grid.ofRows
private theorem box11175_13_gram24_run0_eq : (box11175_13_gram23_left.bind (run row11175Orientation.signs 32 0x97bab7a4b482b7212170b285b1a4b483b18372637163706382437261326082b5b285a964a16484938243603132402140b398a67493648493746381436143604374314031)) = box11175_13_gram24_run0 := by decide +kernel

private def box11175_13_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_13_gram24_run0.bind (run row11175Orientation.signs 2 0x97bab7a4))).map Grid.toRows)
private def box11175_13_gram24_run32 : Option (Grid 12) := box11175_13_gram24_run32Rows.map Grid.ofRows
private theorem box11175_13_gram24_run32_eq : (box11175_13_gram24_run0.bind (run row11175Orientation.signs 2 0x97bab7a4)) = box11175_13_gram24_run32 := by decide +kernel

private theorem box11175_13_gram24_run : box11175_13_gram23_left.bind (run row11175Orientation.signs 34 0x97bab7a4b482b7212170b285b1a4b483b18372637163706382437261326082b5b285a964a16484938243603132402140b398a67493648493746381436143604374314031) = box11175_13_gram24_run32 :=
  run_from_eq row11175Orientation.signs 32 2 0x97bab7a4b482b7212170b285b1a4b483b18372637163706382437261326082b5b285a964a16484938243603132402140b398a67493648493746381436143604374314031 box11175_13_gram24_run0_eq (box11175_13_gram24_run32_eq)

def box11175_13_gram24 : Tree 12 := .close 34 0x97bab7a4b482b7212170b285b1a4b483b18372637163706382437261326082b5b285a964a16484938243603132402140b398a67493648493746381436143604374314031
private theorem box11175_13_gram24_checked : box11175_13_gram24.checkToFrom row11175Orientation.signs (fun _ => false) box11175_13_gram23_left = true :=
  Tree.checkToFrom_close_eq box11175_13_gram24_run (by decide +kernel)

private def box11175_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_13_gram23_right.bind (run row11175Orientation.signs 13 0x72b9b7a9b2859764746372638240324074308493706360434031))).map Grid.toRows)
private def box11175_13_gram25_run0 : Option (Grid 12) := box11175_13_gram25_run0Rows.map Grid.ofRows
private theorem box11175_13_gram25_run0_eq : (box11175_13_gram23_right.bind (run row11175Orientation.signs 13 0x72b9b7a9b2859764746372638240324074308493706360434031)) = box11175_13_gram25_run0 := by decide +kernel

private theorem box11175_13_gram25_run : box11175_13_gram23_right.bind (run row11175Orientation.signs 13 0x72b9b7a9b2859764746372638240324074308493706360434031) = box11175_13_gram25_run0 :=
  box11175_13_gram25_run0_eq

def box11175_13_gram25 : Tree 12 := .close 13 0x72b9b7a9b2859764746372638240324074308493706360434031
private theorem box11175_13_gram25_checked : box11175_13_gram25.checkToFrom row11175Orientation.signs (fun _ => false) box11175_13_gram23_right = true :=
  Tree.checkToFrom_close_eq box11175_13_gram25_run (by decide +kernel)

def box11175_13_gram23 : Tree 12 := .split 3 0x93647163a643 3 4 (37359182528975) box11175_13_gram24 box11175_13_gram25
private theorem box11175_13_gram23_checked : box11175_13_gram23.checkToFrom row11175Orientation.signs (fun _ => false) box11175_13_gram19_right = true :=
  Tree.checkToFrom_split_eq box11175_13_gram23_run box11175_13_gram23_left_eq box11175_13_gram23_right_eq box11175_13_gram24_checked box11175_13_gram25_checked

def box11175_13_gram19 : Tree 12 := .split 1 0x4031 3 6 (80036237967893) box11175_13_gram20 box11175_13_gram23
private theorem box11175_13_gram19_checked : box11175_13_gram19.checkToFrom row11175Orientation.signs (fun _ => false) box11175_13_gram18_left = true :=
  Tree.checkToFrom_split_eq box11175_13_gram19_run box11175_13_gram19_left_eq box11175_13_gram19_right_eq box11175_13_gram20_checked box11175_13_gram23_checked

private def box11175_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_13_gram18_right.bind (run row11175Orientation.signs 19 0x42baa2b9b2858243b452a297a27682b5b2858254726342638453543232405420a64350434031))).map Grid.toRows)
private def box11175_13_gram26_run0 : Option (Grid 12) := box11175_13_gram26_run0Rows.map Grid.ofRows
private theorem box11175_13_gram26_run0_eq : (box11175_13_gram18_right.bind (run row11175Orientation.signs 19 0x42baa2b9b2858243b452a297a27682b5b2858254726342638453543232405420a64350434031)) = box11175_13_gram26_run0 := by decide +kernel

private theorem box11175_13_gram26_run : box11175_13_gram18_right.bind (run row11175Orientation.signs 19 0x42baa2b9b2858243b452a297a27682b5b2858254726342638453543232405420a64350434031) = box11175_13_gram26_run0 :=
  box11175_13_gram26_run0_eq

def box11175_13_gram26 : Tree 12 := .close 19 0x42baa2b9b2858243b452a297a27682b5b2858254726342638453543232405420a64350434031
private theorem box11175_13_gram26_checked : box11175_13_gram26.checkToFrom row11175Orientation.signs (fun _ => false) box11175_13_gram18_right = true :=
  Tree.checkToFrom_close_eq box11175_13_gram26_run (by decide +kernel)

def box11175_13_gram18 : Tree 12 := .split 1 0x5463 3 4 (47036072955622) box11175_13_gram19 box11175_13_gram26
private theorem box11175_13_gram18_checked : box11175_13_gram18.checkToFrom row11175Orientation.signs (fun _ => false) box11175_13_gram17_left = true :=
  Tree.checkToFrom_split_eq box11175_13_gram18_run box11175_13_gram18_left_eq box11175_13_gram18_right_eq box11175_13_gram19_checked box11175_13_gram26_checked

private def box11175_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_13_gram17_right.bind (run row11175Orientation.signs 2 0x5463a643))).map Grid.toRows)
private def box11175_13_gram27_run0 : Option (Grid 12) := box11175_13_gram27_run0Rows.map Grid.ofRows
private theorem box11175_13_gram27_run0_eq : (box11175_13_gram17_right.bind (run row11175Orientation.signs 2 0x5463a643)) = box11175_13_gram27_run0 := by decide +kernel

private theorem box11175_13_gram27_run : box11175_13_gram17_right.bind (run row11175Orientation.signs 2 0x5463a643) = box11175_13_gram27_run0 :=
  box11175_13_gram27_run0_eq

private def box11175_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_13_gram27_run0 0 0 3 4 (47036072955622) false).map Grid.toRows)
private def box11175_13_gram27_left : Option (Grid 12) := box11175_13_gram27_leftRows.map Grid.ofRows
private theorem box11175_13_gram27_left_eq : splitChild? row11175Orientation.signs box11175_13_gram27_run0 0 0 3 4 (47036072955622) false = box11175_13_gram27_left := by decide +kernel

private def box11175_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_13_gram27_run0 0 0 3 4 (47036072955622) true).map Grid.toRows)
private def box11175_13_gram27_right : Option (Grid 12) := box11175_13_gram27_rightRows.map Grid.ofRows
private theorem box11175_13_gram27_right_eq : splitChild? row11175Orientation.signs box11175_13_gram27_run0 0 0 3 4 (47036072955622) true = box11175_13_gram27_right := by decide +kernel

private def box11175_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_13_gram27_left.bind (run row11175Orientation.signs 3 0xa04190414031))).map Grid.toRows)
private def box11175_13_gram28_run0 : Option (Grid 12) := box11175_13_gram28_run0Rows.map Grid.ofRows
private theorem box11175_13_gram28_run0_eq : (box11175_13_gram27_left.bind (run row11175Orientation.signs 3 0xa04190414031)) = box11175_13_gram28_run0 := by decide +kernel

private theorem box11175_13_gram28_run : box11175_13_gram27_left.bind (run row11175Orientation.signs 3 0xa04190414031) = box11175_13_gram28_run0 :=
  box11175_13_gram28_run0_eq

private def box11175_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_13_gram28_run0 0 0 3 6 (100977816314119) false).map Grid.toRows)
private def box11175_13_gram28_left : Option (Grid 12) := box11175_13_gram28_leftRows.map Grid.ofRows
private theorem box11175_13_gram28_left_eq : splitChild? row11175Orientation.signs box11175_13_gram28_run0 0 0 3 6 (100977816314119) false = box11175_13_gram28_left := by decide +kernel

private def box11175_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_13_gram28_run0 0 0 3 6 (100977816314119) true).map Grid.toRows)
private def box11175_13_gram28_right : Option (Grid 12) := box11175_13_gram28_rightRows.map Grid.ofRows
private theorem box11175_13_gram28_right_eq : splitChild? row11175Orientation.signs box11175_13_gram28_run0 0 0 3 6 (100977816314119) true = box11175_13_gram28_right := by decide +kernel

private def box11175_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_13_gram28_left.bind (run row11175Orientation.signs 5 0xa0979043936470636043))).map Grid.toRows)
private def box11175_13_gram29_run0 : Option (Grid 12) := box11175_13_gram29_run0Rows.map Grid.ofRows
private theorem box11175_13_gram29_run0_eq : (box11175_13_gram28_left.bind (run row11175Orientation.signs 5 0xa0979043936470636043)) = box11175_13_gram29_run0 := by decide +kernel

private theorem box11175_13_gram29_run : box11175_13_gram28_left.bind (run row11175Orientation.signs 5 0xa0979043936470636043) = box11175_13_gram29_run0 :=
  box11175_13_gram29_run0_eq

private def box11175_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_13_gram29_run0 0 0 3 4 (37359182528975) false).map Grid.toRows)
private def box11175_13_gram29_left : Option (Grid 12) := box11175_13_gram29_leftRows.map Grid.ofRows
private theorem box11175_13_gram29_left_eq : splitChild? row11175Orientation.signs box11175_13_gram29_run0 0 0 3 4 (37359182528975) false = box11175_13_gram29_left := by decide +kernel

private def box11175_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_13_gram29_run0 0 0 3 4 (37359182528975) true).map Grid.toRows)
private def box11175_13_gram29_right : Option (Grid 12) := box11175_13_gram29_rightRows.map Grid.ofRows
private theorem box11175_13_gram29_right_eq : splitChild? row11175Orientation.signs box11175_13_gram29_run0 0 0 3 4 (37359182528975) true = box11175_13_gram29_right := by decide +kernel

private def box11175_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_13_gram29_left.bind (run row11175Orientation.signs 21 0xa170a0b970b9b7a9b0a4a964b493b093b3a9b398a397a097a376a6749764936474637063904360434031))).map Grid.toRows)
private def box11175_13_gram30_run0 : Option (Grid 12) := box11175_13_gram30_run0Rows.map Grid.ofRows
private theorem box11175_13_gram30_run0_eq : (box11175_13_gram29_left.bind (run row11175Orientation.signs 21 0xa170a0b970b9b7a9b0a4a964b493b093b3a9b398a397a097a376a6749764936474637063904360434031)) = box11175_13_gram30_run0 := by decide +kernel

private theorem box11175_13_gram30_run : box11175_13_gram29_left.bind (run row11175Orientation.signs 21 0xa170a0b970b9b7a9b0a4a964b493b093b3a9b398a397a097a376a6749764936474637063904360434031) = box11175_13_gram30_run0 :=
  box11175_13_gram30_run0_eq

def box11175_13_gram30 : Tree 12 := .close 21 0xa170a0b970b9b7a9b0a4a964b493b093b3a9b398a397a097a376a6749764936474637063904360434031
private theorem box11175_13_gram30_checked : box11175_13_gram30.checkToFrom row11175Orientation.signs (fun _ => false) box11175_13_gram29_left = true :=
  Tree.checkToFrom_close_eq box11175_13_gram30_run (by decide +kernel)

private def box11175_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_13_gram29_right.bind (run row11175Orientation.signs 20 0x40b550b4b0a45432b4a0b49032405420a0b9b098b097a097b0a49764746370639043604350434031))).map Grid.toRows)
private def box11175_13_gram31_run0 : Option (Grid 12) := box11175_13_gram31_run0Rows.map Grid.ofRows
private theorem box11175_13_gram31_run0_eq : (box11175_13_gram29_right.bind (run row11175Orientation.signs 20 0x40b550b4b0a45432b4a0b49032405420a0b9b098b097a097b0a49764746370639043604350434031)) = box11175_13_gram31_run0 := by decide +kernel

private theorem box11175_13_gram31_run : box11175_13_gram29_right.bind (run row11175Orientation.signs 20 0x40b550b4b0a45432b4a0b49032405420a0b9b098b097a097b0a49764746370639043604350434031) = box11175_13_gram31_run0 :=
  box11175_13_gram31_run0_eq

def box11175_13_gram31 : Tree 12 := .close 20 0x40b550b4b0a45432b4a0b49032405420a0b9b098b097a097b0a49764746370639043604350434031
private theorem box11175_13_gram31_checked : box11175_13_gram31.checkToFrom row11175Orientation.signs (fun _ => false) box11175_13_gram29_right = true :=
  Tree.checkToFrom_close_eq box11175_13_gram31_run (by decide +kernel)

def box11175_13_gram29 : Tree 12 := .split 5 0xa0979043936470636043 3 4 (37359182528975) box11175_13_gram30 box11175_13_gram31
private theorem box11175_13_gram29_checked : box11175_13_gram29.checkToFrom row11175Orientation.signs (fun _ => false) box11175_13_gram28_left = true :=
  Tree.checkToFrom_split_eq box11175_13_gram29_run box11175_13_gram29_left_eq box11175_13_gram29_right_eq box11175_13_gram30_checked box11175_13_gram31_checked

private def box11175_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_13_gram28_right.bind (run row11175Orientation.signs 9 0xa0979043b3a9b398a397a376936470636043))).map Grid.toRows)
private def box11175_13_gram32_run0 : Option (Grid 12) := box11175_13_gram32_run0Rows.map Grid.ofRows
private theorem box11175_13_gram32_run0_eq : (box11175_13_gram28_right.bind (run row11175Orientation.signs 9 0xa0979043b3a9b398a397a376936470636043)) = box11175_13_gram32_run0 := by decide +kernel

private theorem box11175_13_gram32_run : box11175_13_gram28_right.bind (run row11175Orientation.signs 9 0xa0979043b3a9b398a397a376936470636043) = box11175_13_gram32_run0 :=
  box11175_13_gram32_run0_eq

private def box11175_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_13_gram32_run0 0 0 3 4 (37359182528975) false).map Grid.toRows)
private def box11175_13_gram32_left : Option (Grid 12) := box11175_13_gram32_leftRows.map Grid.ofRows
private theorem box11175_13_gram32_left_eq : splitChild? row11175Orientation.signs box11175_13_gram32_run0 0 0 3 4 (37359182528975) false = box11175_13_gram32_left := by decide +kernel

private def box11175_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_13_gram32_run0 0 0 3 4 (37359182528975) true).map Grid.toRows)
private def box11175_13_gram32_right : Option (Grid 12) := box11175_13_gram32_rightRows.map Grid.ofRows
private theorem box11175_13_gram32_right_eq : splitChild? row11175Orientation.signs box11175_13_gram32_run0 0 0 3 4 (37359182528975) true = box11175_13_gram32_right := by decide +kernel

private def box11175_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_13_gram32_left.bind (run row11175Orientation.signs 10 0xb7a9a964b7a3a643a3b9b3a9a397976493647463))).map Grid.toRows)
private def box11175_13_gram33_run0 : Option (Grid 12) := box11175_13_gram33_run0Rows.map Grid.ofRows
private theorem box11175_13_gram33_run0_eq : (box11175_13_gram32_left.bind (run row11175Orientation.signs 10 0xb7a9a964b7a3a643a3b9b3a9a397976493647463)) = box11175_13_gram33_run0 := by decide +kernel

private theorem box11175_13_gram33_run : box11175_13_gram32_left.bind (run row11175Orientation.signs 10 0xb7a9a964b7a3a643a3b9b3a9a397976493647463) = box11175_13_gram33_run0 :=
  box11175_13_gram33_run0_eq

def box11175_13_gram33 : Tree 12 := .close 10 0xb7a9a964b7a3a643a3b9b3a9a397976493647463
private theorem box11175_13_gram33_checked : box11175_13_gram33.checkToFrom row11175Orientation.signs (fun _ => false) box11175_13_gram32_left = true :=
  Tree.checkToFrom_close_eq box11175_13_gram33_run (by decide +kernel)

private def box11175_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_13_gram32_right.bind (run row11175Orientation.signs 27 0xb0a4b05454a3a54350435432b4a0b49032405420a3b9a0b9a397b097a097b0a4976493643264746354637063b0439043604350434031))).map Grid.toRows)
private def box11175_13_gram34_run0 : Option (Grid 12) := box11175_13_gram34_run0Rows.map Grid.ofRows
private theorem box11175_13_gram34_run0_eq : (box11175_13_gram32_right.bind (run row11175Orientation.signs 27 0xb0a4b05454a3a54350435432b4a0b49032405420a3b9a0b9a397b097a097b0a4976493643264746354637063b0439043604350434031)) = box11175_13_gram34_run0 := by decide +kernel

private theorem box11175_13_gram34_run : box11175_13_gram32_right.bind (run row11175Orientation.signs 27 0xb0a4b05454a3a54350435432b4a0b49032405420a3b9a0b9a397b097a097b0a4976493643264746354637063b0439043604350434031) = box11175_13_gram34_run0 :=
  box11175_13_gram34_run0_eq

def box11175_13_gram34 : Tree 12 := .close 27 0xb0a4b05454a3a54350435432b4a0b49032405420a3b9a0b9a397b097a097b0a4976493643264746354637063b0439043604350434031
private theorem box11175_13_gram34_checked : box11175_13_gram34.checkToFrom row11175Orientation.signs (fun _ => false) box11175_13_gram32_right = true :=
  Tree.checkToFrom_close_eq box11175_13_gram34_run (by decide +kernel)

def box11175_13_gram32 : Tree 12 := .split 9 0xa0979043b3a9b398a397a376936470636043 3 4 (37359182528975) box11175_13_gram33 box11175_13_gram34
private theorem box11175_13_gram32_checked : box11175_13_gram32.checkToFrom row11175Orientation.signs (fun _ => false) box11175_13_gram28_right = true :=
  Tree.checkToFrom_split_eq box11175_13_gram32_run box11175_13_gram32_left_eq box11175_13_gram32_right_eq box11175_13_gram33_checked box11175_13_gram34_checked

def box11175_13_gram28 : Tree 12 := .split 3 0xa04190414031 3 6 (100977816314119) box11175_13_gram29 box11175_13_gram32
private theorem box11175_13_gram28_checked : box11175_13_gram28.checkToFrom row11175Orientation.signs (fun _ => false) box11175_13_gram27_left = true :=
  Tree.checkToFrom_split_eq box11175_13_gram28_run box11175_13_gram28_left_eq box11175_13_gram28_right_eq box11175_13_gram29_checked box11175_13_gram32_checked

private def box11175_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_13_gram27_right.bind (run row11175Orientation.signs 15 0xa7b9b7a9b792b28592648254726342639243543232405420936450434031))).map Grid.toRows)
private def box11175_13_gram35_run0 : Option (Grid 12) := box11175_13_gram35_run0Rows.map Grid.ofRows
private theorem box11175_13_gram35_run0_eq : (box11175_13_gram27_right.bind (run row11175Orientation.signs 15 0xa7b9b7a9b792b28592648254726342639243543232405420936450434031)) = box11175_13_gram35_run0 := by decide +kernel

private theorem box11175_13_gram35_run : box11175_13_gram27_right.bind (run row11175Orientation.signs 15 0xa7b9b7a9b792b28592648254726342639243543232405420936450434031) = box11175_13_gram35_run0 :=
  box11175_13_gram35_run0_eq

def box11175_13_gram35 : Tree 12 := .close 15 0xa7b9b7a9b792b28592648254726342639243543232405420936450434031
private theorem box11175_13_gram35_checked : box11175_13_gram35.checkToFrom row11175Orientation.signs (fun _ => false) box11175_13_gram27_right = true :=
  Tree.checkToFrom_close_eq box11175_13_gram35_run (by decide +kernel)

def box11175_13_gram27 : Tree 12 := .split 2 0x5463a643 3 4 (47036072955622) box11175_13_gram28 box11175_13_gram35
private theorem box11175_13_gram27_checked : box11175_13_gram27.checkToFrom row11175Orientation.signs (fun _ => false) box11175_13_gram17_right = true :=
  Tree.checkToFrom_split_eq box11175_13_gram27_run box11175_13_gram27_left_eq box11175_13_gram27_right_eq box11175_13_gram28_checked box11175_13_gram35_checked

def box11175_13_gram17 : Tree 12 := .split 0 0x0 3 6 (90507027141006) box11175_13_gram18 box11175_13_gram27
private theorem box11175_13_gram17_checked : box11175_13_gram17.checkToFrom row11175Orientation.signs (fun _ => false) box11175_13_gram16_left = true :=
  Tree.checkToFrom_split_eq box11175_13_gram17_run box11175_13_gram17_left_eq box11175_13_gram17_right_eq box11175_13_gram18_checked box11175_13_gram27_checked

private def box11175_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_13_gram16_right.bind (run row11175Orientation.signs 32 0x849682b5b28586528240849682b5b28586528240849682b5b28586528240849682b5b285865282b5b285824084968652653282b5b2856543543232405420a27682b5b28572634263924350438240324093645463a6434031))).map Grid.toRows)
private def box11175_13_gram36_run0 : Option (Grid 12) := box11175_13_gram36_run0Rows.map Grid.ofRows
private theorem box11175_13_gram36_run0_eq : (box11175_13_gram16_right.bind (run row11175Orientation.signs 32 0x849682b5b28586528240849682b5b28586528240849682b5b28586528240849682b5b285865282b5b285824084968652653282b5b2856543543232405420a27682b5b28572634263924350438240324093645463a6434031)) = box11175_13_gram36_run0 := by decide +kernel

private def box11175_13_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_13_gram36_run0.bind (run row11175Orientation.signs 12 0x849682b5b28586528240849682b5b28586528240849682b5))).map Grid.toRows)
private def box11175_13_gram36_run32 : Option (Grid 12) := box11175_13_gram36_run32Rows.map Grid.ofRows
private theorem box11175_13_gram36_run32_eq : (box11175_13_gram36_run0.bind (run row11175Orientation.signs 12 0x849682b5b28586528240849682b5b28586528240849682b5)) = box11175_13_gram36_run32 := by decide +kernel

private theorem box11175_13_gram36_run : box11175_13_gram16_right.bind (run row11175Orientation.signs 44 0x849682b5b28586528240849682b5b28586528240849682b5b28586528240849682b5b285865282b5b285824084968652653282b5b2856543543232405420a27682b5b28572634263924350438240324093645463a6434031) = box11175_13_gram36_run32 :=
  run_from_eq row11175Orientation.signs 32 12 0x849682b5b28586528240849682b5b28586528240849682b5b28586528240849682b5b285865282b5b285824084968652653282b5b2856543543232405420a27682b5b28572634263924350438240324093645463a6434031 box11175_13_gram36_run0_eq (box11175_13_gram36_run32_eq)

private def box11175_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_13_gram36_run32 0 0 3 6 (90507027141006) false).map Grid.toRows)
private def box11175_13_gram36_left : Option (Grid 12) := box11175_13_gram36_leftRows.map Grid.ofRows
private theorem box11175_13_gram36_left_eq : splitChild? row11175Orientation.signs box11175_13_gram36_run32 0 0 3 6 (90507027141006) false = box11175_13_gram36_left := by decide +kernel

private def box11175_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_13_gram36_run32 0 0 3 6 (90507027141006) true).map Grid.toRows)
private def box11175_13_gram36_right : Option (Grid 12) := box11175_13_gram36_rightRows.map Grid.ofRows
private theorem box11175_13_gram36_right_eq : splitChild? row11175Orientation.signs box11175_13_gram36_run32 0 0 3 6 (90507027141006) true = box11175_13_gram36_right := by decide +kernel

private def box11175_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_13_gram36_left.bind (run row11175Orientation.signs 16 0x432042baa2b932b8a297b38682b5b685b2858265926442638652863265328240))).map Grid.toRows)
private def box11175_13_gram37_run0 : Option (Grid 12) := box11175_13_gram37_run0Rows.map Grid.ofRows
private theorem box11175_13_gram37_run0_eq : (box11175_13_gram36_left.bind (run row11175Orientation.signs 16 0x432042baa2b932b8a297b38682b5b685b2858265926442638652863265328240)) = box11175_13_gram37_run0 := by decide +kernel

private theorem box11175_13_gram37_run : box11175_13_gram36_left.bind (run row11175Orientation.signs 16 0x432042baa2b932b8a297b38682b5b685b2858265926442638652863265328240) = box11175_13_gram37_run0 :=
  box11175_13_gram37_run0_eq

def box11175_13_gram37 : Tree 12 := .close 16 0x432042baa2b932b8a297b38682b5b685b2858265926442638652863265328240
private theorem box11175_13_gram37_checked : box11175_13_gram37.checkToFrom row11175Orientation.signs (fun _ => false) box11175_13_gram36_left = true :=
  Tree.checkToFrom_close_eq box11175_13_gram37_run (by decide +kernel)

private def box11175_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_13_gram36_right.bind (run row11175Orientation.signs 4 0x4283846342634362))).map Grid.toRows)
private def box11175_13_gram38_run0 : Option (Grid 12) := box11175_13_gram38_run0Rows.map Grid.ofRows
private theorem box11175_13_gram38_run0_eq : (box11175_13_gram36_right.bind (run row11175Orientation.signs 4 0x4283846342634362)) = box11175_13_gram38_run0 := by decide +kernel

private theorem box11175_13_gram38_run : box11175_13_gram36_right.bind (run row11175Orientation.signs 4 0x4283846342634362) = box11175_13_gram38_run0 :=
  box11175_13_gram38_run0_eq

def box11175_13_gram38 : Tree 12 := .close 4 0x4283846342634362
private theorem box11175_13_gram38_checked : box11175_13_gram38.checkToFrom row11175Orientation.signs (fun _ => false) box11175_13_gram36_right = true :=
  Tree.checkToFrom_close_eq box11175_13_gram38_run (by decide +kernel)

def box11175_13_gram36 : Tree 12 := .split 44 0x849682b5b28586528240849682b5b28586528240849682b5b28586528240849682b5b285865282b5b285824084968652653282b5b2856543543232405420a27682b5b28572634263924350438240324093645463a6434031 3 6 (90507027141006) box11175_13_gram37 box11175_13_gram38
private theorem box11175_13_gram36_checked : box11175_13_gram36.checkToFrom row11175Orientation.signs (fun _ => false) box11175_13_gram16_right = true :=
  Tree.checkToFrom_split_eq box11175_13_gram36_run box11175_13_gram36_left_eq box11175_13_gram36_right_eq box11175_13_gram37_checked box11175_13_gram38_checked

def box11175_13_gram16 : Tree 12 := .split 0 0x0 3 4 (66389853808917) box11175_13_gram17 box11175_13_gram36
private theorem box11175_13_gram16_checked : box11175_13_gram16.checkToFrom row11175Orientation.signs (fun _ => false) box11175_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box11175_13_gram16_run box11175_13_gram16_left_eq box11175_13_gram16_right_eq box11175_13_gram17_checked box11175_13_gram36_checked

def box11175_13_gram2 : Tree 12 := .split 1 0x3210 3 6 (69565448794780) box11175_13_gram3 box11175_13_gram16
private theorem box11175_13_gram2_checked : box11175_13_gram2.checkToFrom row11175Orientation.signs (fun _ => false) box11175_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box11175_13_gram2_run box11175_13_gram2_left_eq box11175_13_gram2_right_eq box11175_13_gram3_checked box11175_13_gram16_checked

private def box11175_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_13_gram1_right.bind (run row11175Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11175_13_gram39_run0 : Option (Grid 12) := box11175_13_gram39_run0Rows.map Grid.ofRows
private theorem box11175_13_gram39_run0_eq : (box11175_13_gram1_right.bind (run row11175Orientation.signs 1 0x3041)) = box11175_13_gram39_run0 := by decide +kernel

private theorem box11175_13_gram39_run : box11175_13_gram1_right.bind (run row11175Orientation.signs 1 0x3041) = box11175_13_gram39_run0 :=
  box11175_13_gram39_run0_eq

def box11175_13_gram39 : Tree 12 := .close 1 0x3041
private theorem box11175_13_gram39_checked : box11175_13_gram39.checkToFrom row11175Orientation.signs (fun _ => false) box11175_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box11175_13_gram39_run (by decide +kernel)

def box11175_13_gram1 : Tree 12 := .split 0 0x0 3 4 (105097415515507) box11175_13_gram2 box11175_13_gram39
private theorem box11175_13_gram1_checked : box11175_13_gram1.checkToFrom row11175Orientation.signs (fun _ => false) box11175_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box11175_13_gram1_run box11175_13_gram1_left_eq box11175_13_gram1_right_eq box11175_13_gram2_checked box11175_13_gram39_checked

private def box11175_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_13_gram0_right.bind (run row11175Orientation.signs 4 0x84966083a6438631))).map Grid.toRows)
private def box11175_13_gram40_run0 : Option (Grid 12) := box11175_13_gram40_run0Rows.map Grid.ofRows
private theorem box11175_13_gram40_run0_eq : (box11175_13_gram0_right.bind (run row11175Orientation.signs 4 0x84966083a6438631)) = box11175_13_gram40_run0 := by decide +kernel

private theorem box11175_13_gram40_run : box11175_13_gram0_right.bind (run row11175Orientation.signs 4 0x84966083a6438631) = box11175_13_gram40_run0 :=
  box11175_13_gram40_run0_eq

private def box11175_13_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_13_gram40_run0 0 0 3 4 (75503331484799) false).map Grid.toRows)
private def box11175_13_gram40_left : Option (Grid 12) := box11175_13_gram40_leftRows.map Grid.ofRows
private theorem box11175_13_gram40_left_eq : splitChild? row11175Orientation.signs box11175_13_gram40_run0 0 0 3 4 (75503331484799) false = box11175_13_gram40_left := by decide +kernel

private def box11175_13_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_13_gram40_run0 0 0 3 4 (75503331484799) true).map Grid.toRows)
private def box11175_13_gram40_right : Option (Grid 12) := box11175_13_gram40_rightRows.map Grid.ofRows
private theorem box11175_13_gram40_right_eq : splitChild? row11175Orientation.signs box11175_13_gram40_run0 0 0 3 4 (75503331484799) true = box11175_13_gram40_right := by decide +kernel

private def box11175_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_13_gram40_left.bind (run row11175Orientation.signs 7 0x3210213032109083639493643264))).map Grid.toRows)
private def box11175_13_gram41_run0 : Option (Grid 12) := box11175_13_gram41_run0Rows.map Grid.ofRows
private theorem box11175_13_gram41_run0_eq : (box11175_13_gram40_left.bind (run row11175Orientation.signs 7 0x3210213032109083639493643264)) = box11175_13_gram41_run0 := by decide +kernel

private theorem box11175_13_gram41_run : box11175_13_gram40_left.bind (run row11175Orientation.signs 7 0x3210213032109083639493643264) = box11175_13_gram41_run0 :=
  box11175_13_gram41_run0_eq

private def box11175_13_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_13_gram41_run0 0 0 3 6 (136235739937265) false).map Grid.toRows)
private def box11175_13_gram41_left : Option (Grid 12) := box11175_13_gram41_leftRows.map Grid.ofRows
private theorem box11175_13_gram41_left_eq : splitChild? row11175Orientation.signs box11175_13_gram41_run0 0 0 3 6 (136235739937265) false = box11175_13_gram41_left := by decide +kernel

private def box11175_13_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_13_gram41_run0 0 0 3 6 (136235739937265) true).map Grid.toRows)
private def box11175_13_gram41_right : Option (Grid 12) := box11175_13_gram41_rightRows.map Grid.ofRows
private theorem box11175_13_gram41_right_eq : splitChild? row11175Orientation.signs box11175_13_gram41_run0 0 0 3 6 (136235739937265) true = box11175_13_gram41_right := by decide +kernel

private def box11175_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_13_gram41_left.bind (run row11175Orientation.signs 2 0xa3767063))).map Grid.toRows)
private def box11175_13_gram42_run0 : Option (Grid 12) := box11175_13_gram42_run0Rows.map Grid.ofRows
private theorem box11175_13_gram42_run0_eq : (box11175_13_gram41_left.bind (run row11175Orientation.signs 2 0xa3767063)) = box11175_13_gram42_run0 := by decide +kernel

private theorem box11175_13_gram42_run : box11175_13_gram41_left.bind (run row11175Orientation.signs 2 0xa3767063) = box11175_13_gram42_run0 :=
  box11175_13_gram42_run0_eq

private def box11175_13_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_13_gram42_run0 0 0 3 4 (51592811793563) false).map Grid.toRows)
private def box11175_13_gram42_left : Option (Grid 12) := box11175_13_gram42_leftRows.map Grid.ofRows
private theorem box11175_13_gram42_left_eq : splitChild? row11175Orientation.signs box11175_13_gram42_run0 0 0 3 4 (51592811793563) false = box11175_13_gram42_left := by decide +kernel

private def box11175_13_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_13_gram42_run0 0 0 3 4 (51592811793563) true).map Grid.toRows)
private def box11175_13_gram42_right : Option (Grid 12) := box11175_13_gram42_rightRows.map Grid.ofRows
private theorem box11175_13_gram42_right_eq : splitChild? row11175Orientation.signs box11175_13_gram42_run0 0 0 3 4 (51592811793563) true = box11175_13_gram42_right := by decide +kernel

private def box11175_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_13_gram42_left.bind (run row11175Orientation.signs 10 0x3210924321303210a07390432130936432644031))).map Grid.toRows)
private def box11175_13_gram43_run0 : Option (Grid 12) := box11175_13_gram43_run0Rows.map Grid.ofRows
private theorem box11175_13_gram43_run0_eq : (box11175_13_gram42_left.bind (run row11175Orientation.signs 10 0x3210924321303210a07390432130936432644031)) = box11175_13_gram43_run0 := by decide +kernel

private theorem box11175_13_gram43_run : box11175_13_gram42_left.bind (run row11175Orientation.signs 10 0x3210924321303210a07390432130936432644031) = box11175_13_gram43_run0 :=
  box11175_13_gram43_run0_eq

private def box11175_13_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_13_gram43_run0 0 0 3 6 (123842172712249) false).map Grid.toRows)
private def box11175_13_gram43_left : Option (Grid 12) := box11175_13_gram43_leftRows.map Grid.ofRows
private theorem box11175_13_gram43_left_eq : splitChild? row11175Orientation.signs box11175_13_gram43_run0 0 0 3 6 (123842172712249) false = box11175_13_gram43_left := by decide +kernel

private def box11175_13_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_13_gram43_run0 0 0 3 6 (123842172712249) true).map Grid.toRows)
private def box11175_13_gram43_right : Option (Grid 12) := box11175_13_gram43_rightRows.map Grid.ofRows
private theorem box11175_13_gram43_right_eq : splitChild? row11175Orientation.signs box11175_13_gram43_run0 0 0 3 6 (123842172712249) true = box11175_13_gram43_right := by decide +kernel

private def box11175_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_13_gram43_left.bind (run row11175Orientation.signs 5 0xa0979072726370636031))).map Grid.toRows)
private def box11175_13_gram44_run0 : Option (Grid 12) := box11175_13_gram44_run0Rows.map Grid.ofRows
private theorem box11175_13_gram44_run0_eq : (box11175_13_gram43_left.bind (run row11175Orientation.signs 5 0xa0979072726370636031)) = box11175_13_gram44_run0 := by decide +kernel

private theorem box11175_13_gram44_run : box11175_13_gram43_left.bind (run row11175Orientation.signs 5 0xa0979072726370636031) = box11175_13_gram44_run0 :=
  box11175_13_gram44_run0_eq

private def box11175_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_13_gram44_run0 0 0 3 4 (39637551947945) false).map Grid.toRows)
private def box11175_13_gram44_left : Option (Grid 12) := box11175_13_gram44_leftRows.map Grid.ofRows
private theorem box11175_13_gram44_left_eq : splitChild? row11175Orientation.signs box11175_13_gram44_run0 0 0 3 4 (39637551947945) false = box11175_13_gram44_left := by decide +kernel

private def box11175_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_13_gram44_run0 0 0 3 4 (39637551947945) true).map Grid.toRows)
private def box11175_13_gram44_right : Option (Grid 12) := box11175_13_gram44_rightRows.map Grid.ofRows
private theorem box11175_13_gram44_right_eq : splitChild? row11175Orientation.signs box11175_13_gram44_run0 0 0 3 4 (39637551947945) true = box11175_13_gram44_right := by decide +kernel

private def box11175_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_13_gram44_left.bind (run row11175Orientation.signs 11 0xb7a9a964b7a3a643a3b9b3a9a3979764936474637432))).map Grid.toRows)
private def box11175_13_gram45_run0 : Option (Grid 12) := box11175_13_gram45_run0Rows.map Grid.ofRows
private theorem box11175_13_gram45_run0_eq : (box11175_13_gram44_left.bind (run row11175Orientation.signs 11 0xb7a9a964b7a3a643a3b9b3a9a3979764936474637432)) = box11175_13_gram45_run0 := by decide +kernel

private theorem box11175_13_gram45_run : box11175_13_gram44_left.bind (run row11175Orientation.signs 11 0xb7a9a964b7a3a643a3b9b3a9a3979764936474637432) = box11175_13_gram45_run0 :=
  box11175_13_gram45_run0_eq

def box11175_13_gram45 : Tree 12 := .close 11 0xb7a9a964b7a3a643a3b9b3a9a3979764936474637432
private theorem box11175_13_gram45_checked : box11175_13_gram45.checkToFrom row11175Orientation.signs (fun _ => false) box11175_13_gram44_left = true :=
  Tree.checkToFrom_close_eq box11175_13_gram45_run (by decide +kernel)

private def box11175_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_13_gram44_right.bind (run row11175Orientation.signs 32 0xb0a4b05454a3b493a543a0435043436293425042543240324031b4a0324042304320a3b9a0b9b3a9b098a397b097b0a49364326454637063a043904360434031))).map Grid.toRows)
private def box11175_13_gram46_run0 : Option (Grid 12) := box11175_13_gram46_run0Rows.map Grid.ofRows
private theorem box11175_13_gram46_run0_eq : (box11175_13_gram44_right.bind (run row11175Orientation.signs 32 0xb0a4b05454a3b493a543a0435043436293425042543240324031b4a0324042304320a3b9a0b9b3a9b098a397b097b0a49364326454637063a043904360434031)) = box11175_13_gram46_run0 := by decide +kernel

private theorem box11175_13_gram46_run : box11175_13_gram44_right.bind (run row11175Orientation.signs 32 0xb0a4b05454a3b493a543a0435043436293425042543240324031b4a0324042304320a3b9a0b9b3a9b098a397b097b0a49364326454637063a043904360434031) = box11175_13_gram46_run0 :=
  box11175_13_gram46_run0_eq

def box11175_13_gram46 : Tree 12 := .close 32 0xb0a4b05454a3b493a543a0435043436293425042543240324031b4a0324042304320a3b9a0b9b3a9b098a397b097b0a49364326454637063a043904360434031
private theorem box11175_13_gram46_checked : box11175_13_gram46.checkToFrom row11175Orientation.signs (fun _ => false) box11175_13_gram44_right = true :=
  Tree.checkToFrom_close_eq box11175_13_gram46_run (by decide +kernel)

def box11175_13_gram44 : Tree 12 := .split 5 0xa0979072726370636031 3 4 (39637551947945) box11175_13_gram45 box11175_13_gram46
private theorem box11175_13_gram44_checked : box11175_13_gram44.checkToFrom row11175Orientation.signs (fun _ => false) box11175_13_gram43_left = true :=
  Tree.checkToFrom_split_eq box11175_13_gram44_run box11175_13_gram44_left_eq box11175_13_gram44_right_eq box11175_13_gram45_checked box11175_13_gram46_checked

private def box11175_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_13_gram43_right.bind (run row11175Orientation.signs 14 0xa7b9b7a9b790b0a4b08390439062b3a9a397a0979364608370636031))).map Grid.toRows)
private def box11175_13_gram47_run0 : Option (Grid 12) := box11175_13_gram47_run0Rows.map Grid.ofRows
private theorem box11175_13_gram47_run0_eq : (box11175_13_gram43_right.bind (run row11175Orientation.signs 14 0xa7b9b7a9b790b0a4b08390439062b3a9a397a0979364608370636031)) = box11175_13_gram47_run0 := by decide +kernel

private theorem box11175_13_gram47_run : box11175_13_gram43_right.bind (run row11175Orientation.signs 14 0xa7b9b7a9b790b0a4b08390439062b3a9a397a0979364608370636031) = box11175_13_gram47_run0 :=
  box11175_13_gram47_run0_eq

def box11175_13_gram47 : Tree 12 := .close 14 0xa7b9b7a9b790b0a4b08390439062b3a9a397a0979364608370636031
private theorem box11175_13_gram47_checked : box11175_13_gram47.checkToFrom row11175Orientation.signs (fun _ => false) box11175_13_gram43_right = true :=
  Tree.checkToFrom_close_eq box11175_13_gram47_run (by decide +kernel)

def box11175_13_gram43 : Tree 12 := .split 10 0x3210924321303210a07390432130936432644031 3 6 (123842172712249) box11175_13_gram44 box11175_13_gram47
private theorem box11175_13_gram43_checked : box11175_13_gram43.checkToFrom row11175Orientation.signs (fun _ => false) box11175_13_gram42_left = true :=
  Tree.checkToFrom_split_eq box11175_13_gram43_run box11175_13_gram43_left_eq box11175_13_gram43_right_eq box11175_13_gram44_checked box11175_13_gram47_checked

private def box11175_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_13_gram42_right.bind (run row11175Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11175_13_gram48_run0 : Option (Grid 12) := box11175_13_gram48_run0Rows.map Grid.ofRows
private theorem box11175_13_gram48_run0_eq : (box11175_13_gram42_right.bind (run row11175Orientation.signs 3 0x432032644031)) = box11175_13_gram48_run0 := by decide +kernel

private theorem box11175_13_gram48_run : box11175_13_gram42_right.bind (run row11175Orientation.signs 3 0x432032644031) = box11175_13_gram48_run0 :=
  box11175_13_gram48_run0_eq

def box11175_13_gram48 : Tree 12 := .close 3 0x432032644031
private theorem box11175_13_gram48_checked : box11175_13_gram48.checkToFrom row11175Orientation.signs (fun _ => false) box11175_13_gram42_right = true :=
  Tree.checkToFrom_close_eq box11175_13_gram48_run (by decide +kernel)

def box11175_13_gram42 : Tree 12 := .split 2 0xa3767063 3 4 (51592811793563) box11175_13_gram43 box11175_13_gram48
private theorem box11175_13_gram42_checked : box11175_13_gram42.checkToFrom row11175Orientation.signs (fun _ => false) box11175_13_gram41_left = true :=
  Tree.checkToFrom_split_eq box11175_13_gram42_run box11175_13_gram42_left_eq box11175_13_gram42_right_eq box11175_13_gram43_checked box11175_13_gram48_checked

private def box11175_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_13_gram41_right.bind (run row11175Orientation.signs 24 0xb852b2718241b7212130321082b5b2853264b183726382418231432121303210b3a9a397a37693643264846381632163))).map Grid.toRows)
private def box11175_13_gram49_run0 : Option (Grid 12) := box11175_13_gram49_run0Rows.map Grid.ofRows
private theorem box11175_13_gram49_run0_eq : (box11175_13_gram41_right.bind (run row11175Orientation.signs 24 0xb852b2718241b7212130321082b5b2853264b183726382418231432121303210b3a9a397a37693643264846381632163)) = box11175_13_gram49_run0 := by decide +kernel

private theorem box11175_13_gram49_run : box11175_13_gram41_right.bind (run row11175Orientation.signs 24 0xb852b2718241b7212130321082b5b2853264b183726382418231432121303210b3a9a397a37693643264846381632163) = box11175_13_gram49_run0 :=
  box11175_13_gram49_run0_eq

def box11175_13_gram49 : Tree 12 := .close 24 0xb852b2718241b7212130321082b5b2853264b183726382418231432121303210b3a9a397a37693643264846381632163
private theorem box11175_13_gram49_checked : box11175_13_gram49.checkToFrom row11175Orientation.signs (fun _ => false) box11175_13_gram41_right = true :=
  Tree.checkToFrom_close_eq box11175_13_gram49_run (by decide +kernel)

def box11175_13_gram41 : Tree 12 := .split 7 0x3210213032109083639493643264 3 6 (136235739937265) box11175_13_gram42 box11175_13_gram49
private theorem box11175_13_gram41_checked : box11175_13_gram41.checkToFrom row11175Orientation.signs (fun _ => false) box11175_13_gram40_left = true :=
  Tree.checkToFrom_split_eq box11175_13_gram41_run box11175_13_gram41_left_eq box11175_13_gram41_right_eq box11175_13_gram42_checked box11175_13_gram49_checked

private def box11175_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_13_gram40_right.bind (run row11175Orientation.signs 4 0x6498849686948463))).map Grid.toRows)
private def box11175_13_gram50_run0 : Option (Grid 12) := box11175_13_gram50_run0Rows.map Grid.ofRows
private theorem box11175_13_gram50_run0_eq : (box11175_13_gram40_right.bind (run row11175Orientation.signs 4 0x6498849686948463)) = box11175_13_gram50_run0 := by decide +kernel

private theorem box11175_13_gram50_run : box11175_13_gram40_right.bind (run row11175Orientation.signs 4 0x6498849686948463) = box11175_13_gram50_run0 :=
  box11175_13_gram50_run0_eq

def box11175_13_gram50 : Tree 12 := .close 4 0x6498849686948463
private theorem box11175_13_gram50_checked : box11175_13_gram50.checkToFrom row11175Orientation.signs (fun _ => false) box11175_13_gram40_right = true :=
  Tree.checkToFrom_close_eq box11175_13_gram50_run (by decide +kernel)

def box11175_13_gram40 : Tree 12 := .split 4 0x84966083a6438631 3 4 (75503331484799) box11175_13_gram41 box11175_13_gram50
private theorem box11175_13_gram40_checked : box11175_13_gram40.checkToFrom row11175Orientation.signs (fun _ => false) box11175_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box11175_13_gram40_run box11175_13_gram40_left_eq box11175_13_gram40_right_eq box11175_13_gram41_checked box11175_13_gram50_checked

def box11175_13_gram0 : Tree 12 := .split 7 0x82b5b28554ba74a982b5b2857261 3 6 (111448605487233) box11175_13_gram1 box11175_13_gram40
private theorem box11175_13_gram0_checked : box11175_13_gram0.checkToFrom row11175Orientation.signs (fun _ => false) box11175_13_start = true :=
  Tree.checkToFrom_split_eq box11175_13_gram0_run box11175_13_gram0_left_eq box11175_13_gram0_right_eq box11175_13_gram1_checked box11175_13_gram40_checked

def box11175_13 : CoherenceTree 12 := .box box11175_13_gram0

theorem box11175_13_checked : box11175_13.withAngles row11175Pattern row11175Orientation.signs row11175Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11175Pattern) (s := row11175Orientation.signs) (cuts := row11175Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box11175_13_gram0)
    box11175_13_start_eq box11175_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
