module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26831Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26831Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26831 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26831_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26831Pattern row26831Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box26831_13_start : Option (Grid 12) := box26831_13_startRows.map Grid.ofRows
private theorem box26831_13_start_eq : (some (angleStart row26831Pattern row26831Cuts (208590549928640, 208959985835573))) = box26831_13_start := by decide +kernel

private def box26831_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_13_start.bind (run row26831Orientation.signs 14 0x8230213032102130321050412130321054a1a184b183804380412130))).map Grid.toRows)
private def box26831_13_gram0_run0 : Option (Grid 12) := box26831_13_gram0_run0Rows.map Grid.ofRows
private theorem box26831_13_gram0_run0_eq : (box26831_13_start.bind (run row26831Orientation.signs 14 0x8230213032102130321050412130321054a1a184b183804380412130)) = box26831_13_gram0_run0 := by decide +kernel

private theorem box26831_13_gram0_run : box26831_13_start.bind (run row26831Orientation.signs 14 0x8230213032102130321050412130321054a1a184b183804380412130) = box26831_13_gram0_run0 :=
  box26831_13_gram0_run0_eq

private def box26831_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_13_gram0_run0 0 0 1 6 (118321138968950) false).map Grid.toRows)
private def box26831_13_gram0_left : Option (Grid 12) := box26831_13_gram0_leftRows.map Grid.ofRows
private theorem box26831_13_gram0_left_eq : splitChild? row26831Orientation.signs box26831_13_gram0_run0 0 0 1 6 (118321138968950) false = box26831_13_gram0_left := by decide +kernel

private def box26831_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_13_gram0_run0 0 0 1 6 (118321138968950) true).map Grid.toRows)
private def box26831_13_gram0_right : Option (Grid 12) := box26831_13_gram0_rightRows.map Grid.ofRows
private theorem box26831_13_gram0_right_eq : splitChild? row26831Orientation.signs box26831_13_gram0_run0 0 0 1 6 (118321138968950) true = box26831_13_gram0_right := by decide +kernel

private theorem box26831_13_gram1_run : box26831_13_gram0_left.bind (run row26831Orientation.signs 0 0x0) = box26831_13_gram0_left :=
  run_from_zero row26831Orientation.signs 0 box26831_13_gram0_left

private def box26831_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_13_gram0_left 0 0 6 8 (-118321138968951) false).map Grid.toRows)
private def box26831_13_gram1_left : Option (Grid 12) := box26831_13_gram1_leftRows.map Grid.ofRows
private theorem box26831_13_gram1_left_eq : splitChild? row26831Orientation.signs box26831_13_gram0_left 0 0 6 8 (-118321138968951) false = box26831_13_gram1_left := by decide +kernel

private def box26831_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_13_gram0_left 0 0 6 8 (-118321138968951) true).map Grid.toRows)
private def box26831_13_gram1_right : Option (Grid 12) := box26831_13_gram1_rightRows.map Grid.ofRows
private theorem box26831_13_gram1_right_eq : splitChild? row26831Orientation.signs box26831_13_gram0_left 0 0 6 8 (-118321138968951) true = box26831_13_gram1_right := by decide +kernel

private theorem box26831_13_gram2_run : box26831_13_gram1_left.bind (run row26831Orientation.signs 0 0x0) = box26831_13_gram1_left :=
  run_from_zero row26831Orientation.signs 0 box26831_13_gram1_left

private def box26831_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_13_gram1_left 0 0 1 6 (73001715535639) false).map Grid.toRows)
private def box26831_13_gram2_left : Option (Grid 12) := box26831_13_gram2_leftRows.map Grid.ofRows
private theorem box26831_13_gram2_left_eq : splitChild? row26831Orientation.signs box26831_13_gram1_left 0 0 1 6 (73001715535639) false = box26831_13_gram2_left := by decide +kernel

private def box26831_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_13_gram1_left 0 0 1 6 (73001715535639) true).map Grid.toRows)
private def box26831_13_gram2_right : Option (Grid 12) := box26831_13_gram2_rightRows.map Grid.ofRows
private theorem box26831_13_gram2_right_eq : splitChild? row26831Orientation.signs box26831_13_gram1_left 0 0 1 6 (73001715535639) true = box26831_13_gram2_right := by decide +kernel

private def box26831_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_13_gram2_left.bind (run row26831Orientation.signs 15 0x81b6b18686b161b8b165b58685105061608161b8b165b586851050616081))).map Grid.toRows)
private def box26831_13_gram3_run0 : Option (Grid 12) := box26831_13_gram3_run0Rows.map Grid.ofRows
private theorem box26831_13_gram3_run0_eq : (box26831_13_gram2_left.bind (run row26831Orientation.signs 15 0x81b6b18686b161b8b165b58685105061608161b8b165b586851050616081)) = box26831_13_gram3_run0 := by decide +kernel

private theorem box26831_13_gram3_run : box26831_13_gram2_left.bind (run row26831Orientation.signs 15 0x81b6b18686b161b8b165b58685105061608161b8b165b586851050616081) = box26831_13_gram3_run0 :=
  box26831_13_gram3_run0_eq

def box26831_13_gram3 : Tree 12 := .close 15 0x81b6b18686b161b8b165b58685105061608161b8b165b586851050616081
private theorem box26831_13_gram3_checked : box26831_13_gram3.checkToFrom row26831Orientation.signs (fun _ => false) box26831_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box26831_13_gram3_run (by decide +kernel)

private theorem box26831_13_gram4_run : box26831_13_gram2_right.bind (run row26831Orientation.signs 0 0x0) = box26831_13_gram2_right :=
  run_from_zero row26831Orientation.signs 0 box26831_13_gram2_right

private def box26831_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_13_gram2_right 0 0 6 8 (-163640562402262) false).map Grid.toRows)
private def box26831_13_gram4_left : Option (Grid 12) := box26831_13_gram4_leftRows.map Grid.ofRows
private theorem box26831_13_gram4_left_eq : splitChild? row26831Orientation.signs box26831_13_gram2_right 0 0 6 8 (-163640562402262) false = box26831_13_gram4_left := by decide +kernel

private def box26831_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_13_gram2_right 0 0 6 8 (-163640562402262) true).map Grid.toRows)
private def box26831_13_gram4_right : Option (Grid 12) := box26831_13_gram4_rightRows.map Grid.ofRows
private theorem box26831_13_gram4_right_eq : splitChild? row26831Orientation.signs box26831_13_gram2_right 0 0 6 8 (-163640562402262) true = box26831_13_gram4_right := by decide +kernel

private def box26831_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_13_gram4_left.bind (run row26831Orientation.signs 7 0xb165b5868510504154a1a165a6b8))).map Grid.toRows)
private def box26831_13_gram5_run0 : Option (Grid 12) := box26831_13_gram5_run0Rows.map Grid.ofRows
private theorem box26831_13_gram5_run0_eq : (box26831_13_gram4_left.bind (run row26831Orientation.signs 7 0xb165b5868510504154a1a165a6b8)) = box26831_13_gram5_run0 := by decide +kernel

private theorem box26831_13_gram5_run : box26831_13_gram4_left.bind (run row26831Orientation.signs 7 0xb165b5868510504154a1a165a6b8) = box26831_13_gram5_run0 :=
  box26831_13_gram5_run0_eq

private def box26831_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_13_gram5_run0 0 0 1 6 (95661427252294) false).map Grid.toRows)
private def box26831_13_gram5_left : Option (Grid 12) := box26831_13_gram5_leftRows.map Grid.ofRows
private theorem box26831_13_gram5_left_eq : splitChild? row26831Orientation.signs box26831_13_gram5_run0 0 0 1 6 (95661427252294) false = box26831_13_gram5_left := by decide +kernel

private def box26831_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_13_gram5_run0 0 0 1 6 (95661427252294) true).map Grid.toRows)
private def box26831_13_gram5_right : Option (Grid 12) := box26831_13_gram5_rightRows.map Grid.ofRows
private theorem box26831_13_gram5_right_eq : splitChild? row26831Orientation.signs box26831_13_gram5_run0 0 0 1 6 (95661427252294) true = box26831_13_gram5_right := by decide +kernel

private def box26831_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_13_gram5_left.bind (run row26831Orientation.signs 8 0x21b6b2535261218082b6b25382615261))).map Grid.toRows)
private def box26831_13_gram6_run0 : Option (Grid 12) := box26831_13_gram6_run0Rows.map Grid.ofRows
private theorem box26831_13_gram6_run0_eq : (box26831_13_gram5_left.bind (run row26831Orientation.signs 8 0x21b6b2535261218082b6b25382615261)) = box26831_13_gram6_run0 := by decide +kernel

private theorem box26831_13_gram6_run : box26831_13_gram5_left.bind (run row26831Orientation.signs 8 0x21b6b2535261218082b6b25382615261) = box26831_13_gram6_run0 :=
  box26831_13_gram6_run0_eq

def box26831_13_gram6 : Tree 12 := .close 8 0x21b6b2535261218082b6b25382615261
private theorem box26831_13_gram6_checked : box26831_13_gram6.checkToFrom row26831Orientation.signs (fun _ => false) box26831_13_gram5_left = true :=
  Tree.checkToFrom_close_eq box26831_13_gram6_run (by decide +kernel)

private def box26831_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_13_gram5_right.bind (run row26831Orientation.signs 14 0xb261b231321021b6b253b162b28182615261218082b6b25382615261))).map Grid.toRows)
private def box26831_13_gram7_run0 : Option (Grid 12) := box26831_13_gram7_run0Rows.map Grid.ofRows
private theorem box26831_13_gram7_run0_eq : (box26831_13_gram5_right.bind (run row26831Orientation.signs 14 0xb261b231321021b6b253b162b28182615261218082b6b25382615261)) = box26831_13_gram7_run0 := by decide +kernel

private theorem box26831_13_gram7_run : box26831_13_gram5_right.bind (run row26831Orientation.signs 14 0xb261b231321021b6b253b162b28182615261218082b6b25382615261) = box26831_13_gram7_run0 :=
  box26831_13_gram7_run0_eq

def box26831_13_gram7 : Tree 12 := .close 14 0xb261b231321021b6b253b162b28182615261218082b6b25382615261
private theorem box26831_13_gram7_checked : box26831_13_gram7.checkToFrom row26831Orientation.signs (fun _ => false) box26831_13_gram5_right = true :=
  Tree.checkToFrom_close_eq box26831_13_gram7_run (by decide +kernel)

def box26831_13_gram5 : Tree 12 := .split 7 0xb165b5868510504154a1a165a6b8 1 6 (95661427252294) box26831_13_gram6 box26831_13_gram7
private theorem box26831_13_gram5_checked : box26831_13_gram5.checkToFrom row26831Orientation.signs (fun _ => false) box26831_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box26831_13_gram5_run box26831_13_gram5_left_eq box26831_13_gram5_right_eq box26831_13_gram6_checked box26831_13_gram7_checked

private def box26831_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_13_gram4_right.bind (run row26831Orientation.signs 9 0x81b6b186b165b563638163806310b5866081))).map Grid.toRows)
private def box26831_13_gram8_run0 : Option (Grid 12) := box26831_13_gram8_run0Rows.map Grid.ofRows
private theorem box26831_13_gram8_run0_eq : (box26831_13_gram4_right.bind (run row26831Orientation.signs 9 0x81b6b186b165b563638163806310b5866081)) = box26831_13_gram8_run0 := by decide +kernel

private theorem box26831_13_gram8_run : box26831_13_gram4_right.bind (run row26831Orientation.signs 9 0x81b6b186b165b563638163806310b5866081) = box26831_13_gram8_run0 :=
  box26831_13_gram8_run0_eq

def box26831_13_gram8 : Tree 12 := .close 9 0x81b6b186b165b563638163806310b5866081
private theorem box26831_13_gram8_checked : box26831_13_gram8.checkToFrom row26831Orientation.signs (fun _ => false) box26831_13_gram4_right = true :=
  Tree.checkToFrom_close_eq box26831_13_gram8_run (by decide +kernel)

def box26831_13_gram4 : Tree 12 := .split 0 0x0 6 8 (-163640562402262) box26831_13_gram5 box26831_13_gram8
private theorem box26831_13_gram4_checked : box26831_13_gram4.checkToFrom row26831Orientation.signs (fun _ => false) box26831_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box26831_13_gram4_run box26831_13_gram4_left_eq box26831_13_gram4_right_eq box26831_13_gram5_checked box26831_13_gram8_checked

def box26831_13_gram2 : Tree 12 := .split 0 0x0 1 6 (73001715535639) box26831_13_gram3 box26831_13_gram4
private theorem box26831_13_gram2_checked : box26831_13_gram2.checkToFrom row26831Orientation.signs (fun _ => false) box26831_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box26831_13_gram2_run box26831_13_gram2_left_eq box26831_13_gram2_right_eq box26831_13_gram3_checked box26831_13_gram4_checked

private def box26831_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_13_gram1_right.bind (run row26831Orientation.signs 6 0x816363816351638061806081))).map Grid.toRows)
private def box26831_13_gram9_run0 : Option (Grid 12) := box26831_13_gram9_run0Rows.map Grid.ofRows
private theorem box26831_13_gram9_run0_eq : (box26831_13_gram1_right.bind (run row26831Orientation.signs 6 0x816363816351638061806081)) = box26831_13_gram9_run0 := by decide +kernel

private theorem box26831_13_gram9_run : box26831_13_gram1_right.bind (run row26831Orientation.signs 6 0x816363816351638061806081) = box26831_13_gram9_run0 :=
  box26831_13_gram9_run0_eq

def box26831_13_gram9 : Tree 12 := .close 6 0x816363816351638061806081
private theorem box26831_13_gram9_checked : box26831_13_gram9.checkToFrom row26831Orientation.signs (fun _ => false) box26831_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box26831_13_gram9_run (by decide +kernel)

def box26831_13_gram1 : Tree 12 := .split 0 0x0 6 8 (-118321138968951) box26831_13_gram2 box26831_13_gram9
private theorem box26831_13_gram1_checked : box26831_13_gram1.checkToFrom row26831Orientation.signs (fun _ => false) box26831_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box26831_13_gram1_run box26831_13_gram1_left_eq box26831_13_gram1_right_eq box26831_13_gram2_checked box26831_13_gram9_checked

private def box26831_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_13_gram0_right.bind (run row26831Orientation.signs 1 0x6051))).map Grid.toRows)
private def box26831_13_gram10_run0 : Option (Grid 12) := box26831_13_gram10_run0Rows.map Grid.ofRows
private theorem box26831_13_gram10_run0_eq : (box26831_13_gram0_right.bind (run row26831Orientation.signs 1 0x6051)) = box26831_13_gram10_run0 := by decide +kernel

private theorem box26831_13_gram10_run : box26831_13_gram0_right.bind (run row26831Orientation.signs 1 0x6051) = box26831_13_gram10_run0 :=
  box26831_13_gram10_run0_eq

private def box26831_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_13_gram10_run0 0 0 6 8 (-118321138968951) false).map Grid.toRows)
private def box26831_13_gram10_left : Option (Grid 12) := box26831_13_gram10_leftRows.map Grid.ofRows
private theorem box26831_13_gram10_left_eq : splitChild? row26831Orientation.signs box26831_13_gram10_run0 0 0 6 8 (-118321138968951) false = box26831_13_gram10_left := by decide +kernel

private def box26831_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_13_gram10_run0 0 0 6 8 (-118321138968951) true).map Grid.toRows)
private def box26831_13_gram10_right : Option (Grid 12) := box26831_13_gram10_rightRows.map Grid.ofRows
private theorem box26831_13_gram10_right_eq : splitChild? row26831Orientation.signs box26831_13_gram10_run0 0 0 6 8 (-118321138968951) true = box26831_13_gram10_right := by decide +kernel

private theorem box26831_13_gram11_run : box26831_13_gram10_left.bind (run row26831Orientation.signs 0 0x0) = box26831_13_gram10_left :=
  run_from_zero row26831Orientation.signs 0 box26831_13_gram10_left

private def box26831_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_13_gram10_left 0 0 1 6 (163640562402261) false).map Grid.toRows)
private def box26831_13_gram11_left : Option (Grid 12) := box26831_13_gram11_leftRows.map Grid.ofRows
private theorem box26831_13_gram11_left_eq : splitChild? row26831Orientation.signs box26831_13_gram10_left 0 0 1 6 (163640562402261) false = box26831_13_gram11_left := by decide +kernel

private def box26831_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_13_gram10_left 0 0 1 6 (163640562402261) true).map Grid.toRows)
private def box26831_13_gram11_right : Option (Grid 12) := box26831_13_gram11_rightRows.map Grid.ofRows
private theorem box26831_13_gram11_right_eq : splitChild? row26831Orientation.signs box26831_13_gram10_left 0 0 1 6 (163640562402261) true = box26831_13_gram11_right := by decide +kernel

private def box26831_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_13_gram11_left.bind (run row26831Orientation.signs 3 0x851052615061))).map Grid.toRows)
private def box26831_13_gram12_run0 : Option (Grid 12) := box26831_13_gram12_run0Rows.map Grid.ofRows
private theorem box26831_13_gram12_run0_eq : (box26831_13_gram11_left.bind (run row26831Orientation.signs 3 0x851052615061)) = box26831_13_gram12_run0 := by decide +kernel

private theorem box26831_13_gram12_run : box26831_13_gram11_left.bind (run row26831Orientation.signs 3 0x851052615061) = box26831_13_gram12_run0 :=
  box26831_13_gram12_run0_eq

private def box26831_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_13_gram12_run0 0 0 6 8 (-163640562402262) false).map Grid.toRows)
private def box26831_13_gram12_left : Option (Grid 12) := box26831_13_gram12_leftRows.map Grid.ofRows
private theorem box26831_13_gram12_left_eq : splitChild? row26831Orientation.signs box26831_13_gram12_run0 0 0 6 8 (-163640562402262) false = box26831_13_gram12_left := by decide +kernel

private def box26831_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_13_gram12_run0 0 0 6 8 (-163640562402262) true).map Grid.toRows)
private def box26831_13_gram12_right : Option (Grid 12) := box26831_13_gram12_rightRows.map Grid.ofRows
private theorem box26831_13_gram12_right_eq : splitChild? row26831Orientation.signs box26831_13_gram12_run0 0 0 6 8 (-163640562402262) true = box26831_13_gram12_right := by decide +kernel

private def box26831_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_13_gram12_left.bind (run row26831Orientation.signs 31 0xb062b281b081b180b165b084b563b453b06254a1632160213280218082b6a165b563b2538261526163212180a6b882b6b253ba81b586a165a68163818261))).map Grid.toRows)
private def box26831_13_gram13_run0 : Option (Grid 12) := box26831_13_gram13_run0Rows.map Grid.ofRows
private theorem box26831_13_gram13_run0_eq : (box26831_13_gram12_left.bind (run row26831Orientation.signs 31 0xb062b281b081b180b165b084b563b453b06254a1632160213280218082b6a165b563b2538261526163212180a6b882b6b253ba81b586a165a68163818261)) = box26831_13_gram13_run0 := by decide +kernel

private theorem box26831_13_gram13_run : box26831_13_gram12_left.bind (run row26831Orientation.signs 31 0xb062b281b081b180b165b084b563b453b06254a1632160213280218082b6a165b563b2538261526163212180a6b882b6b253ba81b586a165a68163818261) = box26831_13_gram13_run0 :=
  box26831_13_gram13_run0_eq

def box26831_13_gram13 : Tree 12 := .close 31 0xb062b281b081b180b165b084b563b453b06254a1632160213280218082b6a165b563b2538261526163212180a6b882b6b253ba81b586a165a68163818261
private theorem box26831_13_gram13_checked : box26831_13_gram13.checkToFrom row26831Orientation.signs (fun _ => false) box26831_13_gram12_left = true :=
  Tree.checkToFrom_close_eq box26831_13_gram13_run (by decide +kernel)

private def box26831_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_13_gram12_right.bind (run row26831Orientation.signs 19 0xb180b084b453b162b0625481852121808230321082b6b253526160213280218082b6b253b586))).map Grid.toRows)
private def box26831_13_gram14_run0 : Option (Grid 12) := box26831_13_gram14_run0Rows.map Grid.ofRows
private theorem box26831_13_gram14_run0_eq : (box26831_13_gram12_right.bind (run row26831Orientation.signs 19 0xb180b084b453b162b0625481852121808230321082b6b253526160213280218082b6b253b586)) = box26831_13_gram14_run0 := by decide +kernel

private theorem box26831_13_gram14_run : box26831_13_gram12_right.bind (run row26831Orientation.signs 19 0xb180b084b453b162b0625481852121808230321082b6b253526160213280218082b6b253b586) = box26831_13_gram14_run0 :=
  box26831_13_gram14_run0_eq

def box26831_13_gram14 : Tree 12 := .close 19 0xb180b084b453b162b0625481852121808230321082b6b253526160213280218082b6b253b586
private theorem box26831_13_gram14_checked : box26831_13_gram14.checkToFrom row26831Orientation.signs (fun _ => false) box26831_13_gram12_right = true :=
  Tree.checkToFrom_close_eq box26831_13_gram14_run (by decide +kernel)

def box26831_13_gram12 : Tree 12 := .split 3 0x851052615061 6 8 (-163640562402262) box26831_13_gram13 box26831_13_gram14
private theorem box26831_13_gram12_checked : box26831_13_gram12.checkToFrom row26831Orientation.signs (fun _ => false) box26831_13_gram11_left = true :=
  Tree.checkToFrom_split_eq box26831_13_gram12_run box26831_13_gram12_left_eq box26831_13_gram12_right_eq box26831_13_gram13_checked box26831_13_gram14_checked

private def box26831_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_13_gram11_right.bind (run row26831Orientation.signs 32 0xb084b453b06254818521b58052802180825082b6b0845263b453b253b062b563b25363212180825032508230321082b652a4b253423121808230521042103210b586638021808610851054106051504182a0a48054a1a081a051a165a6815061))).map Grid.toRows)
private def box26831_13_gram15_run0 : Option (Grid 12) := box26831_13_gram15_run0Rows.map Grid.ofRows
private theorem box26831_13_gram15_run0_eq : (box26831_13_gram11_right.bind (run row26831Orientation.signs 32 0xb084b453b06254818521b58052802180825082b6b0845263b453b253b062b563b25363212180825032508230321082b652a4b253423121808230521042103210b586638021808610851054106051504182a0a48054a1a081a051a165a6815061)) = box26831_13_gram15_run0 := by decide +kernel

private def box26831_13_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_13_gram15_run0.bind (run row26831Orientation.signs 16 0xb084b453b06254818521b58052802180825082b6b0845263b453b253b062b563))).map Grid.toRows)
private def box26831_13_gram15_run32 : Option (Grid 12) := box26831_13_gram15_run32Rows.map Grid.ofRows
private theorem box26831_13_gram15_run32_eq : (box26831_13_gram15_run0.bind (run row26831Orientation.signs 16 0xb084b453b06254818521b58052802180825082b6b0845263b453b253b062b563)) = box26831_13_gram15_run32 := by decide +kernel

private theorem box26831_13_gram15_run : box26831_13_gram11_right.bind (run row26831Orientation.signs 48 0xb084b453b06254818521b58052802180825082b6b0845263b453b253b062b563b25363212180825032508230321082b652a4b253423121808230521042103210b586638021808610851054106051504182a0a48054a1a081a051a165a6815061) = box26831_13_gram15_run32 :=
  run_from_eq row26831Orientation.signs 32 16 0xb084b453b06254818521b58052802180825082b6b0845263b453b253b062b563b25363212180825032508230321082b652a4b253423121808230521042103210b586638021808610851054106051504182a0a48054a1a081a051a165a6815061 box26831_13_gram15_run0_eq (box26831_13_gram15_run32_eq)

def box26831_13_gram15 : Tree 12 := .close 48 0xb084b453b06254818521b58052802180825082b6b0845263b453b253b062b563b25363212180825032508230321082b652a4b253423121808230521042103210b586638021808610851054106051504182a0a48054a1a081a051a165a6815061
private theorem box26831_13_gram15_checked : box26831_13_gram15.checkToFrom row26831Orientation.signs (fun _ => false) box26831_13_gram11_right = true :=
  Tree.checkToFrom_close_eq box26831_13_gram15_run (by decide +kernel)

def box26831_13_gram11 : Tree 12 := .split 0 0x0 1 6 (163640562402261) box26831_13_gram12 box26831_13_gram15
private theorem box26831_13_gram11_checked : box26831_13_gram11.checkToFrom row26831Orientation.signs (fun _ => false) box26831_13_gram10_left = true :=
  Tree.checkToFrom_split_eq box26831_13_gram11_run box26831_13_gram11_left_eq box26831_13_gram11_right_eq box26831_13_gram12_checked box26831_13_gram15_checked

private theorem box26831_13_gram16_run : box26831_13_gram10_right.bind (run row26831Orientation.signs 0 0x0) = box26831_13_gram10_right :=
  run_from_zero row26831Orientation.signs 0 box26831_13_gram10_right

private def box26831_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_13_gram10_right 0 0 1 6 (163640562402261) false).map Grid.toRows)
private def box26831_13_gram16_left : Option (Grid 12) := box26831_13_gram16_leftRows.map Grid.ofRows
private theorem box26831_13_gram16_left_eq : splitChild? row26831Orientation.signs box26831_13_gram10_right 0 0 1 6 (163640562402261) false = box26831_13_gram16_left := by decide +kernel

private def box26831_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26831Orientation.signs box26831_13_gram10_right 0 0 1 6 (163640562402261) true).map Grid.toRows)
private def box26831_13_gram16_right : Option (Grid 12) := box26831_13_gram16_rightRows.map Grid.ofRows
private theorem box26831_13_gram16_right_eq : splitChild? row26831Orientation.signs box26831_13_gram10_right 0 0 1 6 (163640562402261) true = box26831_13_gram16_right := by decide +kernel

private def box26831_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_13_gram16_left.bind (run row26831Orientation.signs 2 0x86106081))).map Grid.toRows)
private def box26831_13_gram17_run0 : Option (Grid 12) := box26831_13_gram17_run0Rows.map Grid.ofRows
private theorem box26831_13_gram17_run0_eq : (box26831_13_gram16_left.bind (run row26831Orientation.signs 2 0x86106081)) = box26831_13_gram17_run0 := by decide +kernel

private theorem box26831_13_gram17_run : box26831_13_gram16_left.bind (run row26831Orientation.signs 2 0x86106081) = box26831_13_gram17_run0 :=
  box26831_13_gram17_run0_eq

def box26831_13_gram17 : Tree 12 := .close 2 0x86106081
private theorem box26831_13_gram17_checked : box26831_13_gram17.checkToFrom row26831Orientation.signs (fun _ => false) box26831_13_gram16_left = true :=
  Tree.checkToFrom_close_eq box26831_13_gram17_run (by decide +kernel)

private def box26831_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_13_gram16_right.bind (run row26831Orientation.signs 32 0x20b6b086b285b0858265b06552b3b5635263b5326081508153415480618085605260825032508610851063105310b5865086608161805260861085106081506160518610))).map Grid.toRows)
private def box26831_13_gram18_run0 : Option (Grid 12) := box26831_13_gram18_run0Rows.map Grid.ofRows
private theorem box26831_13_gram18_run0_eq : (box26831_13_gram16_right.bind (run row26831Orientation.signs 32 0x20b6b086b285b0858265b06552b3b5635263b5326081508153415480618085605260825032508610851063105310b5865086608161805260861085106081506160518610)) = box26831_13_gram18_run0 := by decide +kernel

private def box26831_13_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26831_13_gram18_run0.bind (run row26831Orientation.signs 2 0x20b6b086))).map Grid.toRows)
private def box26831_13_gram18_run32 : Option (Grid 12) := box26831_13_gram18_run32Rows.map Grid.ofRows
private theorem box26831_13_gram18_run32_eq : (box26831_13_gram18_run0.bind (run row26831Orientation.signs 2 0x20b6b086)) = box26831_13_gram18_run32 := by decide +kernel

private theorem box26831_13_gram18_run : box26831_13_gram16_right.bind (run row26831Orientation.signs 34 0x20b6b086b285b0858265b06552b3b5635263b5326081508153415480618085605260825032508610851063105310b5865086608161805260861085106081506160518610) = box26831_13_gram18_run32 :=
  run_from_eq row26831Orientation.signs 32 2 0x20b6b086b285b0858265b06552b3b5635263b5326081508153415480618085605260825032508610851063105310b5865086608161805260861085106081506160518610 box26831_13_gram18_run0_eq (box26831_13_gram18_run32_eq)

def box26831_13_gram18 : Tree 12 := .close 34 0x20b6b086b285b0858265b06552b3b5635263b5326081508153415480618085605260825032508610851063105310b5865086608161805260861085106081506160518610
private theorem box26831_13_gram18_checked : box26831_13_gram18.checkToFrom row26831Orientation.signs (fun _ => false) box26831_13_gram16_right = true :=
  Tree.checkToFrom_close_eq box26831_13_gram18_run (by decide +kernel)

def box26831_13_gram16 : Tree 12 := .split 0 0x0 1 6 (163640562402261) box26831_13_gram17 box26831_13_gram18
private theorem box26831_13_gram16_checked : box26831_13_gram16.checkToFrom row26831Orientation.signs (fun _ => false) box26831_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box26831_13_gram16_run box26831_13_gram16_left_eq box26831_13_gram16_right_eq box26831_13_gram17_checked box26831_13_gram18_checked

def box26831_13_gram10 : Tree 12 := .split 1 0x6051 6 8 (-118321138968951) box26831_13_gram11 box26831_13_gram16
private theorem box26831_13_gram10_checked : box26831_13_gram10.checkToFrom row26831Orientation.signs (fun _ => false) box26831_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box26831_13_gram10_run box26831_13_gram10_left_eq box26831_13_gram10_right_eq box26831_13_gram11_checked box26831_13_gram16_checked

def box26831_13_gram0 : Tree 12 := .split 14 0x8230213032102130321050412130321054a1a184b183804380412130 1 6 (118321138968950) box26831_13_gram1 box26831_13_gram10
private theorem box26831_13_gram0_checked : box26831_13_gram0.checkToFrom row26831Orientation.signs (fun _ => false) box26831_13_start = true :=
  Tree.checkToFrom_split_eq box26831_13_gram0_run box26831_13_gram0_left_eq box26831_13_gram0_right_eq box26831_13_gram1_checked box26831_13_gram10_checked

def box26831_13 : CoherenceTree 12 := .box box26831_13_gram0

theorem box26831_13_checked : box26831_13.withAngles row26831Pattern row26831Orientation.signs row26831Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26831Pattern) (s := row26831Orientation.signs) (cuts := row26831Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box26831_13_gram0)
    box26831_13_start_eq box26831_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
