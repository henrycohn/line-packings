module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26831Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26831Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26831 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26831_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26831Pattern row26831Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box26831_11_start : Option (Grid 12) := box26831_11_startRows.map Grid.ofRows
private theorem box26831_11_start_eq : (some (angleStart row26831Pattern row26831Cuts (207851678114774, 208221114021707))) = box26831_11_start := by decide +kernel

private def box26831_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_11_start.bind (run row26831Orientation.signs 14 0x504182302130321054a1a08121303210a184b1838043804121303210))).map Grid.toRows)
private def box26831_11_gram0_run0 : Option (Grid 12) := box26831_11_gram0_run0Rows.map Grid.ofRows
private theorem box26831_11_gram0_run0_eq : (box26831_11_start.bind (run row26831Orientation.signs 14 0x504182302130321054a1a08121303210a184b1838043804121303210)) = box26831_11_gram0_run0 := by decide +kernel

private theorem box26831_11_gram0_run : box26831_11_start.bind (run row26831Orientation.signs 14 0x504182302130321054a1a08121303210a184b1838043804121303210) = box26831_11_gram0_run0 :=
  box26831_11_gram0_run0_eq

private def box26831_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_11_gram0_run0 0 0 1 6 (116858542213402) false).map Grid.toRows)
private def box26831_11_gram0_left : Option (Grid 12) := box26831_11_gram0_leftRows.map Grid.ofRows
private theorem box26831_11_gram0_left_eq : splitChild? row26831Orientation.signs box26831_11_gram0_run0 0 0 1 6 (116858542213402) false = box26831_11_gram0_left := by decide +kernel

private def box26831_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_11_gram0_run0 0 0 1 6 (116858542213402) true).map Grid.toRows)
private def box26831_11_gram0_right : Option (Grid 12) := box26831_11_gram0_rightRows.map Grid.ofRows
private theorem box26831_11_gram0_right_eq : splitChild? row26831Orientation.signs box26831_11_gram0_run0 0 0 1 6 (116858542213402) true = box26831_11_gram0_right := by decide +kernel

private theorem box26831_11_gram1_run : box26831_11_gram0_left.bind (run row26831Orientation.signs 0 0x0) = box26831_11_gram0_left :=
  run_from_zero row26831Orientation.signs 0 box26831_11_gram0_left

private def box26831_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_11_gram0_left 0 0 6 8 (-116858542213403) false).map Grid.toRows)
private def box26831_11_gram1_left : Option (Grid 12) := box26831_11_gram1_leftRows.map Grid.ofRows
private theorem box26831_11_gram1_left_eq : splitChild? row26831Orientation.signs box26831_11_gram0_left 0 0 6 8 (-116858542213403) false = box26831_11_gram1_left := by decide +kernel

private def box26831_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_11_gram0_left 0 0 6 8 (-116858542213403) true).map Grid.toRows)
private def box26831_11_gram1_right : Option (Grid 12) := box26831_11_gram1_rightRows.map Grid.ofRows
private theorem box26831_11_gram1_right_eq : splitChild? row26831Orientation.signs box26831_11_gram0_left 0 0 6 8 (-116858542213403) true = box26831_11_gram1_right := by decide +kernel

private theorem box26831_11_gram2_run : box26831_11_gram1_left.bind (run row26831Orientation.signs 0 0x0) = box26831_11_gram1_left :=
  run_from_zero row26831Orientation.signs 0 box26831_11_gram1_left

private def box26831_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_11_gram1_left 0 0 1 6 (71177256309250) false).map Grid.toRows)
private def box26831_11_gram2_left : Option (Grid 12) := box26831_11_gram2_leftRows.map Grid.ofRows
private theorem box26831_11_gram2_left_eq : splitChild? row26831Orientation.signs box26831_11_gram1_left 0 0 1 6 (71177256309250) false = box26831_11_gram2_left := by decide +kernel

private def box26831_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_11_gram1_left 0 0 1 6 (71177256309250) true).map Grid.toRows)
private def box26831_11_gram2_right : Option (Grid 12) := box26831_11_gram2_rightRows.map Grid.ofRows
private theorem box26831_11_gram2_right_eq : splitChild? row26831Orientation.signs box26831_11_gram1_left 0 0 1 6 (71177256309250) true = box26831_11_gram2_right := by decide +kernel

private def box26831_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_11_gram2_left.bind (run row26831Orientation.signs 9 0x81b6b18686b161b8b165b586851050616081))).map Grid.toRows)
private def box26831_11_gram3_run0 : Option (Grid 12) := box26831_11_gram3_run0Rows.map Grid.ofRows
private theorem box26831_11_gram3_run0_eq : (box26831_11_gram2_left.bind (run row26831Orientation.signs 9 0x81b6b18686b161b8b165b586851050616081)) = box26831_11_gram3_run0 := by decide +kernel

private theorem box26831_11_gram3_run : box26831_11_gram2_left.bind (run row26831Orientation.signs 9 0x81b6b18686b161b8b165b586851050616081) = box26831_11_gram3_run0 :=
  box26831_11_gram3_run0_eq

def box26831_11_gram3 : Tree 12 := .close 9 0x81b6b18686b161b8b165b586851050616081
private theorem box26831_11_gram3_checked : box26831_11_gram3.checkToFrom row26831Orientation.signs (fun _ => false) box26831_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box26831_11_gram3_run (by decide +kernel)

private theorem box26831_11_gram4_run : box26831_11_gram2_right.bind (run row26831Orientation.signs 0 0x0) = box26831_11_gram2_right :=
  run_from_zero row26831Orientation.signs 0 box26831_11_gram2_right

private def box26831_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_11_gram2_right 0 0 6 8 (-162539828117555) false).map Grid.toRows)
private def box26831_11_gram4_left : Option (Grid 12) := box26831_11_gram4_leftRows.map Grid.ofRows
private theorem box26831_11_gram4_left_eq : splitChild? row26831Orientation.signs box26831_11_gram2_right 0 0 6 8 (-162539828117555) false = box26831_11_gram4_left := by decide +kernel

private def box26831_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_11_gram2_right 0 0 6 8 (-162539828117555) true).map Grid.toRows)
private def box26831_11_gram4_right : Option (Grid 12) := box26831_11_gram4_rightRows.map Grid.ofRows
private theorem box26831_11_gram4_right_eq : splitChild? row26831Orientation.signs box26831_11_gram2_right 0 0 6 8 (-162539828117555) true = box26831_11_gram4_right := by decide +kernel

private def box26831_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_11_gram4_left.bind (run row26831Orientation.signs 6 0xb5868510504154a1a165a6b8))).map Grid.toRows)
private def box26831_11_gram5_run0 : Option (Grid 12) := box26831_11_gram5_run0Rows.map Grid.ofRows
private theorem box26831_11_gram5_run0_eq : (box26831_11_gram4_left.bind (run row26831Orientation.signs 6 0xb5868510504154a1a165a6b8)) = box26831_11_gram5_run0 := by decide +kernel

private theorem box26831_11_gram5_run : box26831_11_gram4_left.bind (run row26831Orientation.signs 6 0xb5868510504154a1a165a6b8) = box26831_11_gram5_run0 :=
  box26831_11_gram5_run0_eq

private def box26831_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_11_gram5_run0 0 0 1 6 (94017899261326) false).map Grid.toRows)
private def box26831_11_gram5_left : Option (Grid 12) := box26831_11_gram5_leftRows.map Grid.ofRows
private theorem box26831_11_gram5_left_eq : splitChild? row26831Orientation.signs box26831_11_gram5_run0 0 0 1 6 (94017899261326) false = box26831_11_gram5_left := by decide +kernel

private def box26831_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_11_gram5_run0 0 0 1 6 (94017899261326) true).map Grid.toRows)
private def box26831_11_gram5_right : Option (Grid 12) := box26831_11_gram5_rightRows.map Grid.ofRows
private theorem box26831_11_gram5_right_eq : splitChild? row26831Orientation.signs box26831_11_gram5_run0 0 0 1 6 (94017899261326) true = box26831_11_gram5_right := by decide +kernel

private def box26831_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_11_gram5_left.bind (run row26831Orientation.signs 9 0xb281b2618261218061b882b6b165b2535261))).map Grid.toRows)
private def box26831_11_gram6_run0 : Option (Grid 12) := box26831_11_gram6_run0Rows.map Grid.ofRows
private theorem box26831_11_gram6_run0_eq : (box26831_11_gram5_left.bind (run row26831Orientation.signs 9 0xb281b2618261218061b882b6b165b2535261)) = box26831_11_gram6_run0 := by decide +kernel

private theorem box26831_11_gram6_run : box26831_11_gram5_left.bind (run row26831Orientation.signs 9 0xb281b2618261218061b882b6b165b2535261) = box26831_11_gram6_run0 :=
  box26831_11_gram6_run0_eq

def box26831_11_gram6 : Tree 12 := .close 9 0xb281b2618261218061b882b6b165b2535261
private theorem box26831_11_gram6_checked : box26831_11_gram6.checkToFrom row26831Orientation.signs (fun _ => false) box26831_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box26831_11_gram6_run (by decide +kernel)

private def box26831_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_11_gram5_right.bind (run row26831Orientation.signs 7 0x21b6b2535261218082b6b2535261))).map Grid.toRows)
private def box26831_11_gram7_run0 : Option (Grid 12) := box26831_11_gram7_run0Rows.map Grid.ofRows
private theorem box26831_11_gram7_run0_eq : (box26831_11_gram5_right.bind (run row26831Orientation.signs 7 0x21b6b2535261218082b6b2535261)) = box26831_11_gram7_run0 := by decide +kernel

private theorem box26831_11_gram7_run : box26831_11_gram5_right.bind (run row26831Orientation.signs 7 0x21b6b2535261218082b6b2535261) = box26831_11_gram7_run0 :=
  box26831_11_gram7_run0_eq

def box26831_11_gram7 : Tree 12 := .close 7 0x21b6b2535261218082b6b2535261
private theorem box26831_11_gram7_checked : box26831_11_gram7.checkToFrom row26831Orientation.signs (fun _ => false) box26831_11_gram5_right = true :=
  Tree.checkToFrom_close_eq box26831_11_gram7_run (by decide +kernel)

def box26831_11_gram5 : Tree 12 := .split 6 0xb5868510504154a1a165a6b8 1 6 (94017899261326) box26831_11_gram6 box26831_11_gram7
private theorem box26831_11_gram5_checked : box26831_11_gram5.checkToFrom row26831Orientation.signs (fun _ => false) box26831_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box26831_11_gram5_run box26831_11_gram5_left_eq box26831_11_gram5_right_eq box26831_11_gram6_checked box26831_11_gram7_checked

private def box26831_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_11_gram4_right.bind (run row26831Orientation.signs 7 0x81b6b186b165b5636310b5866081))).map Grid.toRows)
private def box26831_11_gram8_run0 : Option (Grid 12) := box26831_11_gram8_run0Rows.map Grid.ofRows
private theorem box26831_11_gram8_run0_eq : (box26831_11_gram4_right.bind (run row26831Orientation.signs 7 0x81b6b186b165b5636310b5866081)) = box26831_11_gram8_run0 := by decide +kernel

private theorem box26831_11_gram8_run : box26831_11_gram4_right.bind (run row26831Orientation.signs 7 0x81b6b186b165b5636310b5866081) = box26831_11_gram8_run0 :=
  box26831_11_gram8_run0_eq

def box26831_11_gram8 : Tree 12 := .close 7 0x81b6b186b165b5636310b5866081
private theorem box26831_11_gram8_checked : box26831_11_gram8.checkToFrom row26831Orientation.signs (fun _ => false) box26831_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box26831_11_gram8_run (by decide +kernel)

def box26831_11_gram4 : Tree 12 := .split 0 0x0 6 8 (-162539828117555) box26831_11_gram5 box26831_11_gram8
private theorem box26831_11_gram4_checked : box26831_11_gram4.checkToFrom row26831Orientation.signs (fun _ => false) box26831_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box26831_11_gram4_run box26831_11_gram4_left_eq box26831_11_gram4_right_eq box26831_11_gram5_checked box26831_11_gram8_checked

def box26831_11_gram2 : Tree 12 := .split 0 0x0 1 6 (71177256309250) box26831_11_gram3 box26831_11_gram4
private theorem box26831_11_gram2_checked : box26831_11_gram2.checkToFrom row26831Orientation.signs (fun _ => false) box26831_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box26831_11_gram2_run box26831_11_gram2_left_eq box26831_11_gram2_right_eq box26831_11_gram3_checked box26831_11_gram4_checked

private def box26831_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_11_gram1_right.bind (run row26831Orientation.signs 5 0x63816351638061806081))).map Grid.toRows)
private def box26831_11_gram9_run0 : Option (Grid 12) := box26831_11_gram9_run0Rows.map Grid.ofRows
private theorem box26831_11_gram9_run0_eq : (box26831_11_gram1_right.bind (run row26831Orientation.signs 5 0x63816351638061806081)) = box26831_11_gram9_run0 := by decide +kernel

private theorem box26831_11_gram9_run : box26831_11_gram1_right.bind (run row26831Orientation.signs 5 0x63816351638061806081) = box26831_11_gram9_run0 :=
  box26831_11_gram9_run0_eq

def box26831_11_gram9 : Tree 12 := .close 5 0x63816351638061806081
private theorem box26831_11_gram9_checked : box26831_11_gram9.checkToFrom row26831Orientation.signs (fun _ => false) box26831_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box26831_11_gram9_run (by decide +kernel)

def box26831_11_gram1 : Tree 12 := .split 0 0x0 6 8 (-116858542213403) box26831_11_gram2 box26831_11_gram9
private theorem box26831_11_gram1_checked : box26831_11_gram1.checkToFrom row26831Orientation.signs (fun _ => false) box26831_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box26831_11_gram1_run box26831_11_gram1_left_eq box26831_11_gram1_right_eq box26831_11_gram2_checked box26831_11_gram9_checked

private theorem box26831_11_gram10_run : box26831_11_gram0_right.bind (run row26831Orientation.signs 0 0x0) = box26831_11_gram0_right :=
  run_from_zero row26831Orientation.signs 0 box26831_11_gram0_right

private def box26831_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_11_gram0_right 0 0 6 8 (-116858542213403) false).map Grid.toRows)
private def box26831_11_gram10_left : Option (Grid 12) := box26831_11_gram10_leftRows.map Grid.ofRows
private theorem box26831_11_gram10_left_eq : splitChild? row26831Orientation.signs box26831_11_gram0_right 0 0 6 8 (-116858542213403) false = box26831_11_gram10_left := by decide +kernel

private def box26831_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_11_gram0_right 0 0 6 8 (-116858542213403) true).map Grid.toRows)
private def box26831_11_gram10_right : Option (Grid 12) := box26831_11_gram10_rightRows.map Grid.ofRows
private theorem box26831_11_gram10_right_eq : splitChild? row26831Orientation.signs box26831_11_gram0_right 0 0 6 8 (-116858542213403) true = box26831_11_gram10_right := by decide +kernel

private theorem box26831_11_gram11_run : box26831_11_gram10_left.bind (run row26831Orientation.signs 0 0x0) = box26831_11_gram10_left :=
  run_from_zero row26831Orientation.signs 0 box26831_11_gram10_left

private def box26831_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_11_gram10_left 0 0 1 6 (162539828117554) false).map Grid.toRows)
private def box26831_11_gram11_left : Option (Grid 12) := box26831_11_gram11_leftRows.map Grid.ofRows
private theorem box26831_11_gram11_left_eq : splitChild? row26831Orientation.signs box26831_11_gram10_left 0 0 1 6 (162539828117554) false = box26831_11_gram11_left := by decide +kernel

private def box26831_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_11_gram10_left 0 0 1 6 (162539828117554) true).map Grid.toRows)
private def box26831_11_gram11_right : Option (Grid 12) := box26831_11_gram11_rightRows.map Grid.ofRows
private theorem box26831_11_gram11_right_eq : splitChild? row26831Orientation.signs box26831_11_gram10_left 0 0 1 6 (162539828117554) true = box26831_11_gram11_right := by decide +kernel

private def box26831_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_11_gram11_left.bind (run row26831Orientation.signs 4 0x8510526150616051))).map Grid.toRows)
private def box26831_11_gram12_run0 : Option (Grid 12) := box26831_11_gram12_run0Rows.map Grid.ofRows
private theorem box26831_11_gram12_run0_eq : (box26831_11_gram11_left.bind (run row26831Orientation.signs 4 0x8510526150616051)) = box26831_11_gram12_run0 := by decide +kernel

private theorem box26831_11_gram12_run : box26831_11_gram11_left.bind (run row26831Orientation.signs 4 0x8510526150616051) = box26831_11_gram12_run0 :=
  box26831_11_gram12_run0_eq

private def box26831_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_11_gram12_run0 0 0 6 8 (-162539828117555) false).map Grid.toRows)
private def box26831_11_gram12_left : Option (Grid 12) := box26831_11_gram12_leftRows.map Grid.ofRows
private theorem box26831_11_gram12_left_eq : splitChild? row26831Orientation.signs box26831_11_gram12_run0 0 0 6 8 (-162539828117555) false = box26831_11_gram12_left := by decide +kernel

private def box26831_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_11_gram12_run0 0 0 6 8 (-162539828117555) true).map Grid.toRows)
private def box26831_11_gram12_right : Option (Grid 12) := box26831_11_gram12_rightRows.map Grid.ofRows
private theorem box26831_11_gram12_right_eq : splitChild? row26831Orientation.signs box26831_11_gram12_run0 0 0 6 8 (-162539828117555) true = box26831_11_gram12_right := by decide +kernel

private def box26831_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_11_gram12_left.bind (run row26831Orientation.signs 23 0x40b8b453b0625481b281826185216021218082b6b165b563b2538261526163213280218082b6b253b58663818261))).map Grid.toRows)
private def box26831_11_gram13_run0 : Option (Grid 12) := box26831_11_gram13_run0Rows.map Grid.ofRows
private theorem box26831_11_gram13_run0_eq : (box26831_11_gram12_left.bind (run row26831Orientation.signs 23 0x40b8b453b0625481b281826185216021218082b6b165b563b2538261526163213280218082b6b253b58663818261)) = box26831_11_gram13_run0 := by decide +kernel

private theorem box26831_11_gram13_run : box26831_11_gram12_left.bind (run row26831Orientation.signs 23 0x40b8b453b0625481b281826185216021218082b6b165b563b2538261526163213280218082b6b253b58663818261) = box26831_11_gram13_run0 :=
  box26831_11_gram13_run0_eq

def box26831_11_gram13 : Tree 12 := .close 23 0x40b8b453b0625481b281826185216021218082b6b165b563b2538261526163213280218082b6b253b58663818261
private theorem box26831_11_gram13_checked : box26831_11_gram13.checkToFrom row26831Orientation.signs (fun _ => false) box26831_11_gram12_left = true :=
  Tree.checkToFrom_close_eq box26831_11_gram13_run (by decide +kernel)

private def box26831_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_11_gram12_right.bind (run row26831Orientation.signs 17 0x31b0b180b084b453b062b251218082b6b165b563b2535261638021606310b5866081))).map Grid.toRows)
private def box26831_11_gram14_run0 : Option (Grid 12) := box26831_11_gram14_run0Rows.map Grid.ofRows
private theorem box26831_11_gram14_run0_eq : (box26831_11_gram12_right.bind (run row26831Orientation.signs 17 0x31b0b180b084b453b062b251218082b6b165b563b2535261638021606310b5866081)) = box26831_11_gram14_run0 := by decide +kernel

private theorem box26831_11_gram14_run : box26831_11_gram12_right.bind (run row26831Orientation.signs 17 0x31b0b180b084b453b062b251218082b6b165b563b2535261638021606310b5866081) = box26831_11_gram14_run0 :=
  box26831_11_gram14_run0_eq

def box26831_11_gram14 : Tree 12 := .close 17 0x31b0b180b084b453b062b251218082b6b165b563b2535261638021606310b5866081
private theorem box26831_11_gram14_checked : box26831_11_gram14.checkToFrom row26831Orientation.signs (fun _ => false) box26831_11_gram12_right = true :=
  Tree.checkToFrom_close_eq box26831_11_gram14_run (by decide +kernel)

def box26831_11_gram12 : Tree 12 := .split 4 0x8510526150616051 6 8 (-162539828117555) box26831_11_gram13 box26831_11_gram14
private theorem box26831_11_gram12_checked : box26831_11_gram12.checkToFrom row26831Orientation.signs (fun _ => false) box26831_11_gram11_left = true :=
  Tree.checkToFrom_split_eq box26831_11_gram12_run box26831_11_gram12_left_eq box26831_11_gram12_right_eq box26831_11_gram13_checked box26831_11_gram14_checked

private def box26831_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_11_gram11_right.bind (run row26831Orientation.signs 32 0xb084b453b062548185215280218082b6b563b253632121808250325052636321328021803250823082b652a4b2534231218032508230321052a442312180823042103210b586638021808610851054106051504182a054a1a051a165a68150616051))).map Grid.toRows)
private def box26831_11_gram15_run0 : Option (Grid 12) := box26831_11_gram15_run0Rows.map Grid.ofRows
private theorem box26831_11_gram15_run0_eq : (box26831_11_gram11_right.bind (run row26831Orientation.signs 32 0xb084b453b062548185215280218082b6b563b253632121808250325052636321328021803250823082b652a4b2534231218032508230321052a442312180823042103210b586638021808610851054106051504182a054a1a051a165a68150616051)) = box26831_11_gram15_run0 := by decide +kernel

private def box26831_11_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_11_gram15_run0.bind (run row26831Orientation.signs 17 0xb084b453b062548185215280218082b6b563b2536321218082503250526363213280))).map Grid.toRows)
private def box26831_11_gram15_run32 : Option (Grid 12) := box26831_11_gram15_run32Rows.map Grid.ofRows
private theorem box26831_11_gram15_run32_eq : (box26831_11_gram15_run0.bind (run row26831Orientation.signs 17 0xb084b453b062548185215280218082b6b563b2536321218082503250526363213280)) = box26831_11_gram15_run32 := by decide +kernel

private theorem box26831_11_gram15_run : box26831_11_gram11_right.bind (run row26831Orientation.signs 49 0xb084b453b062548185215280218082b6b563b253632121808250325052636321328021803250823082b652a4b2534231218032508230321052a442312180823042103210b586638021808610851054106051504182a054a1a051a165a68150616051) = box26831_11_gram15_run32 :=
  run_from_eq row26831Orientation.signs 32 17 0xb084b453b062548185215280218082b6b563b253632121808250325052636321328021803250823082b652a4b2534231218032508230321052a442312180823042103210b586638021808610851054106051504182a054a1a051a165a68150616051 box26831_11_gram15_run0_eq (box26831_11_gram15_run32_eq)

def box26831_11_gram15 : Tree 12 := .close 49 0xb084b453b062548185215280218082b6b563b253632121808250325052636321328021803250823082b652a4b2534231218032508230321052a442312180823042103210b586638021808610851054106051504182a054a1a051a165a68150616051
private theorem box26831_11_gram15_checked : box26831_11_gram15.checkToFrom row26831Orientation.signs (fun _ => false) box26831_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box26831_11_gram15_run (by decide +kernel)

def box26831_11_gram11 : Tree 12 := .split 0 0x0 1 6 (162539828117554) box26831_11_gram12 box26831_11_gram15
private theorem box26831_11_gram11_checked : box26831_11_gram11.checkToFrom row26831Orientation.signs (fun _ => false) box26831_11_gram10_left = true :=
  Tree.checkToFrom_split_eq box26831_11_gram11_run box26831_11_gram11_left_eq box26831_11_gram11_right_eq box26831_11_gram12_checked box26831_11_gram15_checked

private theorem box26831_11_gram16_run : box26831_11_gram10_right.bind (run row26831Orientation.signs 0 0x0) = box26831_11_gram10_right :=
  run_from_zero row26831Orientation.signs 0 box26831_11_gram10_right

private def box26831_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_11_gram10_right 0 0 1 6 (162539828117554) false).map Grid.toRows)
private def box26831_11_gram16_left : Option (Grid 12) := box26831_11_gram16_leftRows.map Grid.ofRows
private theorem box26831_11_gram16_left_eq : splitChild? row26831Orientation.signs box26831_11_gram10_right 0 0 1 6 (162539828117554) false = box26831_11_gram16_left := by decide +kernel

private def box26831_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_11_gram10_right 0 0 1 6 (162539828117554) true).map Grid.toRows)
private def box26831_11_gram16_right : Option (Grid 12) := box26831_11_gram16_rightRows.map Grid.ofRows
private theorem box26831_11_gram16_right_eq : splitChild? row26831Orientation.signs box26831_11_gram10_right 0 0 1 6 (162539828117554) true = box26831_11_gram16_right := by decide +kernel

private def box26831_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_11_gram16_left.bind (run row26831Orientation.signs 3 0x861060816051))).map Grid.toRows)
private def box26831_11_gram17_run0 : Option (Grid 12) := box26831_11_gram17_run0Rows.map Grid.ofRows
private theorem box26831_11_gram17_run0_eq : (box26831_11_gram16_left.bind (run row26831Orientation.signs 3 0x861060816051)) = box26831_11_gram17_run0 := by decide +kernel

private theorem box26831_11_gram17_run : box26831_11_gram16_left.bind (run row26831Orientation.signs 3 0x861060816051) = box26831_11_gram17_run0 :=
  box26831_11_gram17_run0_eq

def box26831_11_gram17 : Tree 12 := .close 3 0x861060816051
private theorem box26831_11_gram17_checked : box26831_11_gram17.checkToFrom row26831Orientation.signs (fun _ => false) box26831_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box26831_11_gram17_run (by decide +kernel)

private def box26831_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_11_gram16_right.bind (run row26831Orientation.signs 28 0xb263b253b5326381534132806180826052608250634082308610851054106310321060815061648061805260216086106410608150616051))).map Grid.toRows)
private def box26831_11_gram18_run0 : Option (Grid 12) := box26831_11_gram18_run0Rows.map Grid.ofRows
private theorem box26831_11_gram18_run0_eq : (box26831_11_gram16_right.bind (run row26831Orientation.signs 28 0xb263b253b5326381534132806180826052608250634082308610851054106310321060815061648061805260216086106410608150616051)) = box26831_11_gram18_run0 := by decide +kernel

private theorem box26831_11_gram18_run : box26831_11_gram16_right.bind (run row26831Orientation.signs 28 0xb263b253b5326381534132806180826052608250634082308610851054106310321060815061648061805260216086106410608150616051) = box26831_11_gram18_run0 :=
  box26831_11_gram18_run0_eq

def box26831_11_gram18 : Tree 12 := .close 28 0xb263b253b5326381534132806180826052608250634082308610851054106310321060815061648061805260216086106410608150616051
private theorem box26831_11_gram18_checked : box26831_11_gram18.checkToFrom row26831Orientation.signs (fun _ => false) box26831_11_gram16_right = true :=
  Tree.checkToFrom_close_eq box26831_11_gram18_run (by decide +kernel)

def box26831_11_gram16 : Tree 12 := .split 0 0x0 1 6 (162539828117554) box26831_11_gram17 box26831_11_gram18
private theorem box26831_11_gram16_checked : box26831_11_gram16.checkToFrom row26831Orientation.signs (fun _ => false) box26831_11_gram10_right = true :=
  Tree.checkToFrom_split_eq box26831_11_gram16_run box26831_11_gram16_left_eq box26831_11_gram16_right_eq box26831_11_gram17_checked box26831_11_gram18_checked

def box26831_11_gram10 : Tree 12 := .split 0 0x0 6 8 (-116858542213403) box26831_11_gram11 box26831_11_gram16
private theorem box26831_11_gram10_checked : box26831_11_gram10.checkToFrom row26831Orientation.signs (fun _ => false) box26831_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box26831_11_gram10_run box26831_11_gram10_left_eq box26831_11_gram10_right_eq box26831_11_gram11_checked box26831_11_gram16_checked

def box26831_11_gram0 : Tree 12 := .split 14 0x504182302130321054a1a08121303210a184b1838043804121303210 1 6 (116858542213402) box26831_11_gram1 box26831_11_gram10
private theorem box26831_11_gram0_checked : box26831_11_gram0.checkToFrom row26831Orientation.signs (fun _ => false) box26831_11_start = true :=
  Tree.checkToFrom_split_eq box26831_11_gram0_run box26831_11_gram0_left_eq box26831_11_gram0_right_eq box26831_11_gram1_checked box26831_11_gram10_checked

def box26831_11 : CoherenceTree 12 := .box box26831_11_gram0

theorem box26831_11_checked : box26831_11.withAngles row26831Pattern row26831Orientation.signs row26831Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26831Pattern) (s := row26831Orientation.signs) (cuts := row26831Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box26831_11_gram0)
    box26831_11_start_eq box26831_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
