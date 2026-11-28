module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26356Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26356Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26356 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26356_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26356Pattern row26356Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box26356_13_start : Option (Grid 12) := box26356_13_startRows.map Grid.ofRows
private theorem box26356_13_start_eq : (some (angleStart row26356Pattern row26356Cuts (208590549928640, 208959985835573))) = box26356_13_start := by decide +kernel

private def box26356_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_13_start.bind (run row26356Orientation.signs 8 0x549350938643b0439043546152618531))).map Grid.toRows)
private def box26356_13_gram0_run0 : Option (Grid 12) := box26356_13_gram0_run0Rows.map Grid.ofRows
private theorem box26356_13_gram0_run0_eq : (box26356_13_start.bind (run row26356Orientation.signs 8 0x549350938643b0439043546152618531)) = box26356_13_gram0_run0 := by decide +kernel

private theorem box26356_13_gram0_run : box26356_13_start.bind (run row26356Orientation.signs 8 0x549350938643b0439043546152618531) = box26356_13_gram0_run0 :=
  box26356_13_gram0_run0_eq

private def box26356_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_13_gram0_run0 0 0 0 7 (118321138968950) false).map Grid.toRows)
private def box26356_13_gram0_left : Option (Grid 12) := box26356_13_gram0_leftRows.map Grid.ofRows
private theorem box26356_13_gram0_left_eq : splitChild? row26356Orientation.signs box26356_13_gram0_run0 0 0 0 7 (118321138968950) false = box26356_13_gram0_left := by decide +kernel

private def box26356_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_13_gram0_run0 0 0 0 7 (118321138968950) true).map Grid.toRows)
private def box26356_13_gram0_right : Option (Grid 12) := box26356_13_gram0_rightRows.map Grid.ofRows
private theorem box26356_13_gram0_right_eq : splitChild? row26356Orientation.signs box26356_13_gram0_run0 0 0 0 7 (118321138968950) true = box26356_13_gram0_right := by decide +kernel

private def box26356_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_13_gram0_left.bind (run row26356Orientation.signs 1 0x7340))).map Grid.toRows)
private def box26356_13_gram1_run0 : Option (Grid 12) := box26356_13_gram1_run0Rows.map Grid.ofRows
private theorem box26356_13_gram1_run0_eq : (box26356_13_gram0_left.bind (run row26356Orientation.signs 1 0x7340)) = box26356_13_gram1_run0 := by decide +kernel

private theorem box26356_13_gram1_run : box26356_13_gram0_left.bind (run row26356Orientation.signs 1 0x7340) = box26356_13_gram1_run0 :=
  box26356_13_gram1_run0_eq

private def box26356_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_13_gram1_run0 0 0 4 7 (-120321873988821) false).map Grid.toRows)
private def box26356_13_gram1_left : Option (Grid 12) := box26356_13_gram1_leftRows.map Grid.ofRows
private theorem box26356_13_gram1_left_eq : splitChild? row26356Orientation.signs box26356_13_gram1_run0 0 0 4 7 (-120321873988821) false = box26356_13_gram1_left := by decide +kernel

private def box26356_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_13_gram1_run0 0 0 4 7 (-120321873988821) true).map Grid.toRows)
private def box26356_13_gram1_right : Option (Grid 12) := box26356_13_gram1_rightRows.map Grid.ofRows
private theorem box26356_13_gram1_right_eq : splitChild? row26356Orientation.signs box26356_13_gram1_run0 0 0 4 7 (-120321873988821) true = box26356_13_gram1_right := by decide +kernel

private def box26356_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_13_gram1_left.bind (run row26356Orientation.signs 32 0x74307410731070b880b7b097b08771947094b784b0549054507380438471534190417490549073407430713054107094915490545073504173407430541070949053543050737340))).map Grid.toRows)
private def box26356_13_gram2_run0 : Option (Grid 12) := box26356_13_gram2_run0Rows.map Grid.ofRows
private theorem box26356_13_gram2_run0_eq : (box26356_13_gram1_left.bind (run row26356Orientation.signs 32 0x74307410731070b880b7b097b08771947094b784b0549054507380438471534190417490549073407430713054107094915490545073504173407430541070949053543050737340)) = box26356_13_gram2_run0 := by decide +kernel

private def box26356_13_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_13_gram2_run0.bind (run row26356Orientation.signs 4 0x74307410731070b8))).map Grid.toRows)
private def box26356_13_gram2_run32 : Option (Grid 12) := box26356_13_gram2_run32Rows.map Grid.ofRows
private theorem box26356_13_gram2_run32_eq : (box26356_13_gram2_run0.bind (run row26356Orientation.signs 4 0x74307410731070b8)) = box26356_13_gram2_run32 := by decide +kernel

private theorem box26356_13_gram2_run : box26356_13_gram1_left.bind (run row26356Orientation.signs 36 0x74307410731070b880b7b097b08771947094b784b0549054507380438471534190417490549073407430713054107094915490545073504173407430541070949053543050737340) = box26356_13_gram2_run32 :=
  run_from_eq row26356Orientation.signs 32 4 0x74307410731070b880b7b097b08771947094b784b0549054507380438471534190417490549073407430713054107094915490545073504173407430541070949053543050737340 box26356_13_gram2_run0_eq (box26356_13_gram2_run32_eq)

def box26356_13_gram2 : Tree 12 := .close 36 0x74307410731070b880b7b097b08771947094b784b0549054507380438471534190417490549073407430713054107094915490545073504173407430541070949053543050737340
private theorem box26356_13_gram2_checked : box26356_13_gram2.checkToFrom row26356Orientation.signs (fun _ => false) box26356_13_gram1_left = true :=
  Tree.checkToFrom_close_eq box26356_13_gram2_run (by decide +kernel)

private def box26356_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_13_gram1_right.bind (run row26356Orientation.signs 1 0x5074))).map Grid.toRows)
private def box26356_13_gram3_run0 : Option (Grid 12) := box26356_13_gram3_run0Rows.map Grid.ofRows
private theorem box26356_13_gram3_run0_eq : (box26356_13_gram1_right.bind (run row26356Orientation.signs 1 0x5074)) = box26356_13_gram3_run0 := by decide +kernel

private theorem box26356_13_gram3_run : box26356_13_gram1_right.bind (run row26356Orientation.signs 1 0x5074) = box26356_13_gram3_run0 :=
  box26356_13_gram3_run0_eq

private def box26356_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_13_gram3_run0 0 0 0 7 (73001715535639) false).map Grid.toRows)
private def box26356_13_gram3_left : Option (Grid 12) := box26356_13_gram3_leftRows.map Grid.ofRows
private theorem box26356_13_gram3_left_eq : splitChild? row26356Orientation.signs box26356_13_gram3_run0 0 0 0 7 (73001715535639) false = box26356_13_gram3_left := by decide +kernel

private def box26356_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_13_gram3_run0 0 0 0 7 (73001715535639) true).map Grid.toRows)
private def box26356_13_gram3_right : Option (Grid 12) := box26356_13_gram3_rightRows.map Grid.ofRows
private theorem box26356_13_gram3_right_eq : splitChild? row26356Orientation.signs box26356_13_gram3_run0 0 0 0 7 (73001715535639) true = box26356_13_gram3_right := by decide +kernel

private def box26356_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_13_gram3_left.bind (run row26356Orientation.signs 2 0x50415470))).map Grid.toRows)
private def box26356_13_gram4_run0 : Option (Grid 12) := box26356_13_gram4_run0Rows.map Grid.ofRows
private theorem box26356_13_gram4_run0_eq : (box26356_13_gram3_left.bind (run row26356Orientation.signs 2 0x50415470)) = box26356_13_gram4_run0 := by decide +kernel

private theorem box26356_13_gram4_run : box26356_13_gram3_left.bind (run row26356Orientation.signs 2 0x50415470) = box26356_13_gram4_run0 :=
  box26356_13_gram4_run0_eq

def box26356_13_gram4 : Tree 12 := .close 2 0x50415470
private theorem box26356_13_gram4_checked : box26356_13_gram4.checkToFrom row26356Orientation.signs (fun _ => false) box26356_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box26356_13_gram4_run (by decide +kernel)

private def box26356_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_13_gram3_right.bind (run row26356Orientation.signs 1 0x7130))).map Grid.toRows)
private def box26356_13_gram5_run0 : Option (Grid 12) := box26356_13_gram5_run0Rows.map Grid.ofRows
private theorem box26356_13_gram5_run0_eq : (box26356_13_gram3_right.bind (run row26356Orientation.signs 1 0x7130)) = box26356_13_gram5_run0 := by decide +kernel

private theorem box26356_13_gram5_run : box26356_13_gram3_right.bind (run row26356Orientation.signs 1 0x7130) = box26356_13_gram5_run0 :=
  box26356_13_gram5_run0_eq

private def box26356_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_13_gram5_run0 0 0 4 7 (-76002818065445) false).map Grid.toRows)
private def box26356_13_gram5_left : Option (Grid 12) := box26356_13_gram5_leftRows.map Grid.ofRows
private theorem box26356_13_gram5_left_eq : splitChild? row26356Orientation.signs box26356_13_gram5_run0 0 0 4 7 (-76002818065445) false = box26356_13_gram5_left := by decide +kernel

private def box26356_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_13_gram5_run0 0 0 4 7 (-76002818065445) true).map Grid.toRows)
private def box26356_13_gram5_right : Option (Grid 12) := box26356_13_gram5_rightRows.map Grid.ofRows
private theorem box26356_13_gram5_right_eq : splitChild? row26356Orientation.signs box26356_13_gram5_run0 0 0 4 7 (-76002818065445) true = box26356_13_gram5_right := by decide +kernel

private def box26356_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_13_gram5_left.bind (run row26356Orientation.signs 5 0x70949074905454717140))).map Grid.toRows)
private def box26356_13_gram6_run0 : Option (Grid 12) := box26356_13_gram6_run0Rows.map Grid.ofRows
private theorem box26356_13_gram6_run0_eq : (box26356_13_gram5_left.bind (run row26356Orientation.signs 5 0x70949074905454717140)) = box26356_13_gram6_run0 := by decide +kernel

private theorem box26356_13_gram6_run : box26356_13_gram5_left.bind (run row26356Orientation.signs 5 0x70949074905454717140) = box26356_13_gram6_run0 :=
  box26356_13_gram6_run0_eq

def box26356_13_gram6 : Tree 12 := .close 5 0x70949074905454717140
private theorem box26356_13_gram6_checked : box26356_13_gram6.checkToFrom row26356Orientation.signs (fun _ => false) box26356_13_gram5_left = true :=
  Tree.checkToFrom_close_eq box26356_13_gram6_run (by decide +kernel)

private def box26356_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_13_gram5_right.bind (run row26356Orientation.signs 3 0x975454717140))).map Grid.toRows)
private def box26356_13_gram7_run0 : Option (Grid 12) := box26356_13_gram7_run0Rows.map Grid.ofRows
private theorem box26356_13_gram7_run0_eq : (box26356_13_gram5_right.bind (run row26356Orientation.signs 3 0x975454717140)) = box26356_13_gram7_run0 := by decide +kernel

private theorem box26356_13_gram7_run : box26356_13_gram5_right.bind (run row26356Orientation.signs 3 0x975454717140) = box26356_13_gram7_run0 :=
  box26356_13_gram7_run0_eq

def box26356_13_gram7 : Tree 12 := .close 3 0x975454717140
private theorem box26356_13_gram7_checked : box26356_13_gram7.checkToFrom row26356Orientation.signs (fun _ => false) box26356_13_gram5_right = true :=
  Tree.checkToFrom_close_eq box26356_13_gram7_run (by decide +kernel)

def box26356_13_gram5 : Tree 12 := .split 1 0x7130 4 7 (-76002818065445) box26356_13_gram6 box26356_13_gram7
private theorem box26356_13_gram5_checked : box26356_13_gram5.checkToFrom row26356Orientation.signs (fun _ => false) box26356_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box26356_13_gram5_run box26356_13_gram5_left_eq box26356_13_gram5_right_eq box26356_13_gram6_checked box26356_13_gram7_checked

def box26356_13_gram3 : Tree 12 := .split 1 0x5074 0 7 (73001715535639) box26356_13_gram4 box26356_13_gram5
private theorem box26356_13_gram3_checked : box26356_13_gram3.checkToFrom row26356Orientation.signs (fun _ => false) box26356_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box26356_13_gram3_run box26356_13_gram3_left_eq box26356_13_gram3_right_eq box26356_13_gram4_checked box26356_13_gram5_checked

def box26356_13_gram1 : Tree 12 := .split 1 0x7340 4 7 (-120321873988821) box26356_13_gram2 box26356_13_gram3
private theorem box26356_13_gram1_checked : box26356_13_gram1.checkToFrom row26356Orientation.signs (fun _ => false) box26356_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box26356_13_gram1_run box26356_13_gram1_left_eq box26356_13_gram1_right_eq box26356_13_gram2_checked box26356_13_gram3_checked

private theorem box26356_13_gram8_run : box26356_13_gram0_right.bind (run row26356Orientation.signs 0 0x0) = box26356_13_gram0_right :=
  run_from_zero row26356Orientation.signs 0 box26356_13_gram0_right

private def box26356_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_13_gram0_right 0 0 4 7 (-120321873988821) false).map Grid.toRows)
private def box26356_13_gram8_left : Option (Grid 12) := box26356_13_gram8_leftRows.map Grid.ofRows
private theorem box26356_13_gram8_left_eq : splitChild? row26356Orientation.signs box26356_13_gram0_right 0 0 4 7 (-120321873988821) false = box26356_13_gram8_left := by decide +kernel

private def box26356_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_13_gram0_right 0 0 4 7 (-120321873988821) true).map Grid.toRows)
private def box26356_13_gram8_right : Option (Grid 12) := box26356_13_gram8_rightRows.map Grid.ofRows
private theorem box26356_13_gram8_right_eq : splitChild? row26356Orientation.signs box26356_13_gram0_right 0 0 4 7 (-120321873988821) true = box26356_13_gram8_right := by decide +kernel

private def box26356_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_13_gram8_left.bind (run row26356Orientation.signs 1 0xb784))).map Grid.toRows)
private def box26356_13_gram9_run0 : Option (Grid 12) := box26356_13_gram9_run0Rows.map Grid.ofRows
private theorem box26356_13_gram9_run0_eq : (box26356_13_gram8_left.bind (run row26356Orientation.signs 1 0xb784)) = box26356_13_gram9_run0 := by decide +kernel

private theorem box26356_13_gram9_run : box26356_13_gram8_left.bind (run row26356Orientation.signs 1 0xb784) = box26356_13_gram9_run0 :=
  box26356_13_gram9_run0_eq

private def box26356_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_13_gram9_run0 0 0 0 7 (163640562402261) false).map Grid.toRows)
private def box26356_13_gram9_left : Option (Grid 12) := box26356_13_gram9_leftRows.map Grid.ofRows
private theorem box26356_13_gram9_left_eq : splitChild? row26356Orientation.signs box26356_13_gram9_run0 0 0 0 7 (163640562402261) false = box26356_13_gram9_left := by decide +kernel

private def box26356_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_13_gram9_run0 0 0 0 7 (163640562402261) true).map Grid.toRows)
private def box26356_13_gram9_right : Option (Grid 12) := box26356_13_gram9_rightRows.map Grid.ofRows
private theorem box26356_13_gram9_right_eq : splitChild? row26356Orientation.signs box26356_13_gram9_run0 0 0 0 7 (163640562402261) true = box26356_13_gram9_right := by decide +kernel

private def box26356_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_13_gram9_left.bind (run row26356Orientation.signs 1 0x7340))).map Grid.toRows)
private def box26356_13_gram10_run0 : Option (Grid 12) := box26356_13_gram10_run0Rows.map Grid.ofRows
private theorem box26356_13_gram10_run0_eq : (box26356_13_gram9_left.bind (run row26356Orientation.signs 1 0x7340)) = box26356_13_gram10_run0 := by decide +kernel

private theorem box26356_13_gram10_run : box26356_13_gram9_left.bind (run row26356Orientation.signs 1 0x7340) = box26356_13_gram10_run0 :=
  box26356_13_gram10_run0_eq

private def box26356_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_13_gram10_run0 0 0 4 7 (-164640929912197) false).map Grid.toRows)
private def box26356_13_gram10_left : Option (Grid 12) := box26356_13_gram10_leftRows.map Grid.ofRows
private theorem box26356_13_gram10_left_eq : splitChild? row26356Orientation.signs box26356_13_gram10_run0 0 0 4 7 (-164640929912197) false = box26356_13_gram10_left := by decide +kernel

private def box26356_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_13_gram10_run0 0 0 4 7 (-164640929912197) true).map Grid.toRows)
private def box26356_13_gram10_right : Option (Grid 12) := box26356_13_gram10_rightRows.map Grid.ofRows
private theorem box26356_13_gram10_right_eq : splitChild? row26356Orientation.signs box26356_13_gram10_run0 0 0 4 7 (-164640929912197) true = box26356_13_gram10_right := by decide +kernel

private def box26356_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_13_gram10_left.bind (run row26356Orientation.signs 1 0x8074))).map Grid.toRows)
private def box26356_13_gram11_run0 : Option (Grid 12) := box26356_13_gram11_run0Rows.map Grid.ofRows
private theorem box26356_13_gram11_run0_eq : (box26356_13_gram10_left.bind (run row26356Orientation.signs 1 0x8074)) = box26356_13_gram11_run0 := by decide +kernel

private theorem box26356_13_gram11_run : box26356_13_gram10_left.bind (run row26356Orientation.signs 1 0x8074) = box26356_13_gram11_run0 :=
  box26356_13_gram11_run0_eq

def box26356_13_gram11 : Tree 12 := .close 1 0x8074
private theorem box26356_13_gram11_checked : box26356_13_gram11.checkToFrom row26356Orientation.signs (fun _ => false) box26356_13_gram10_left = true :=
  Tree.checkToFrom_close_eq box26356_13_gram11_run (by decide +kernel)

private theorem box26356_13_gram12_run : box26356_13_gram10_right.bind (run row26356Orientation.signs 0 0x0) = box26356_13_gram10_right :=
  run_from_zero row26356Orientation.signs 0 box26356_13_gram10_right

private def box26356_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_13_gram10_right 0 0 0 7 (140980850685605) false).map Grid.toRows)
private def box26356_13_gram12_left : Option (Grid 12) := box26356_13_gram12_leftRows.map Grid.ofRows
private theorem box26356_13_gram12_left_eq : splitChild? row26356Orientation.signs box26356_13_gram10_right 0 0 0 7 (140980850685605) false = box26356_13_gram12_left := by decide +kernel

private def box26356_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_13_gram10_right 0 0 0 7 (140980850685605) true).map Grid.toRows)
private def box26356_13_gram12_right : Option (Grid 12) := box26356_13_gram12_rightRows.map Grid.ofRows
private theorem box26356_13_gram12_right_eq : splitChild? row26356Orientation.signs box26356_13_gram10_right 0 0 0 7 (140980850685605) true = box26356_13_gram12_right := by decide +kernel

private def box26356_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_13_gram12_left.bind (run row26356Orientation.signs 17 0x90747490907490419174915454717194913292739253213052733270734071407130))).map Grid.toRows)
private def box26356_13_gram13_run0 : Option (Grid 12) := box26356_13_gram13_run0Rows.map Grid.ofRows
private theorem box26356_13_gram13_run0_eq : (box26356_13_gram12_left.bind (run row26356Orientation.signs 17 0x90747490907490419174915454717194913292739253213052733270734071407130)) = box26356_13_gram13_run0 := by decide +kernel

private theorem box26356_13_gram13_run : box26356_13_gram12_left.bind (run row26356Orientation.signs 17 0x90747490907490419174915454717194913292739253213052733270734071407130) = box26356_13_gram13_run0 :=
  box26356_13_gram13_run0_eq

def box26356_13_gram13 : Tree 12 := .close 17 0x90747490907490419174915454717194913292739253213052733270734071407130
private theorem box26356_13_gram13_checked : box26356_13_gram13.checkToFrom row26356Orientation.signs (fun _ => false) box26356_13_gram12_left = true :=
  Tree.checkToFrom_close_eq box26356_13_gram13_run (by decide +kernel)

private def box26356_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_13_gram12_right.bind (run row26356Orientation.signs 5 0x92537130527332707340))).map Grid.toRows)
private def box26356_13_gram14_run0 : Option (Grid 12) := box26356_13_gram14_run0Rows.map Grid.ofRows
private theorem box26356_13_gram14_run0_eq : (box26356_13_gram12_right.bind (run row26356Orientation.signs 5 0x92537130527332707340)) = box26356_13_gram14_run0 := by decide +kernel

private theorem box26356_13_gram14_run : box26356_13_gram12_right.bind (run row26356Orientation.signs 5 0x92537130527332707340) = box26356_13_gram14_run0 :=
  box26356_13_gram14_run0_eq

private def box26356_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_13_gram14_run0 0 0 4 7 (-142481401950509) false).map Grid.toRows)
private def box26356_13_gram14_left : Option (Grid 12) := box26356_13_gram14_leftRows.map Grid.ofRows
private theorem box26356_13_gram14_left_eq : splitChild? row26356Orientation.signs box26356_13_gram14_run0 0 0 4 7 (-142481401950509) false = box26356_13_gram14_left := by decide +kernel

private def box26356_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_13_gram14_run0 0 0 4 7 (-142481401950509) true).map Grid.toRows)
private def box26356_13_gram14_right : Option (Grid 12) := box26356_13_gram14_rightRows.map Grid.ofRows
private theorem box26356_13_gram14_right_eq : splitChild? row26356Orientation.signs box26356_13_gram14_run0 0 0 4 7 (-142481401950509) true = box26356_13_gram14_right := by decide +kernel

private def box26356_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_13_gram14_left.bind (run row26356Orientation.signs 32 0xb083804384b1b341b041b195b571b781b195b571b195b571b195b587b184b57485738571847154715371b187b1957194917491322130b7849273807373407140))).map Grid.toRows)
private def box26356_13_gram15_run0 : Option (Grid 12) := box26356_13_gram15_run0Rows.map Grid.ofRows
private theorem box26356_13_gram15_run0_eq : (box26356_13_gram14_left.bind (run row26356Orientation.signs 32 0xb083804384b1b341b041b195b571b781b195b571b195b571b195b587b184b57485738571847154715371b187b1957194917491322130b7849273807373407140)) = box26356_13_gram15_run0 := by decide +kernel

private theorem box26356_13_gram15_run : box26356_13_gram14_left.bind (run row26356Orientation.signs 32 0xb083804384b1b341b041b195b571b781b195b571b195b571b195b587b184b57485738571847154715371b187b1957194917491322130b7849273807373407140) = box26356_13_gram15_run0 :=
  box26356_13_gram15_run0_eq

def box26356_13_gram15 : Tree 12 := .close 32 0xb083804384b1b341b041b195b571b781b195b571b195b571b195b587b184b57485738571847154715371b187b1957194917491322130b7849273807373407140
private theorem box26356_13_gram15_checked : box26356_13_gram15.checkToFrom row26356Orientation.signs (fun _ => false) box26356_13_gram14_left = true :=
  Tree.checkToFrom_close_eq box26356_13_gram15_run (by decide +kernel)

private def box26356_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_13_gram14_right.bind (run row26356Orientation.signs 24 0xb410b195b574b0745493b7815471b04193407140b187b1957094b574b75454717194b574907491549054504354717140))).map Grid.toRows)
private def box26356_13_gram16_run0 : Option (Grid 12) := box26356_13_gram16_run0Rows.map Grid.ofRows
private theorem box26356_13_gram16_run0_eq : (box26356_13_gram14_right.bind (run row26356Orientation.signs 24 0xb410b195b574b0745493b7815471b04193407140b187b1957094b574b75454717194b574907491549054504354717140)) = box26356_13_gram16_run0 := by decide +kernel

private theorem box26356_13_gram16_run : box26356_13_gram14_right.bind (run row26356Orientation.signs 24 0xb410b195b574b0745493b7815471b04193407140b187b1957094b574b75454717194b574907491549054504354717140) = box26356_13_gram16_run0 :=
  box26356_13_gram16_run0_eq

def box26356_13_gram16 : Tree 12 := .close 24 0xb410b195b574b0745493b7815471b04193407140b187b1957094b574b75454717194b574907491549054504354717140
private theorem box26356_13_gram16_checked : box26356_13_gram16.checkToFrom row26356Orientation.signs (fun _ => false) box26356_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box26356_13_gram16_run (by decide +kernel)

def box26356_13_gram14 : Tree 12 := .split 5 0x92537130527332707340 4 7 (-142481401950509) box26356_13_gram15 box26356_13_gram16
private theorem box26356_13_gram14_checked : box26356_13_gram14.checkToFrom row26356Orientation.signs (fun _ => false) box26356_13_gram12_right = true :=
  Tree.checkToFrom_split_eq box26356_13_gram14_run box26356_13_gram14_left_eq box26356_13_gram14_right_eq box26356_13_gram15_checked box26356_13_gram16_checked

def box26356_13_gram12 : Tree 12 := .split 0 0x0 0 7 (140980850685605) box26356_13_gram13 box26356_13_gram14
private theorem box26356_13_gram12_checked : box26356_13_gram12.checkToFrom row26356Orientation.signs (fun _ => false) box26356_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box26356_13_gram12_run box26356_13_gram12_left_eq box26356_13_gram12_right_eq box26356_13_gram13_checked box26356_13_gram14_checked

def box26356_13_gram10 : Tree 12 := .split 1 0x7340 4 7 (-164640929912197) box26356_13_gram11 box26356_13_gram12
private theorem box26356_13_gram10_checked : box26356_13_gram10.checkToFrom row26356Orientation.signs (fun _ => false) box26356_13_gram9_left = true :=
  Tree.checkToFrom_split_eq box26356_13_gram10_run box26356_13_gram10_left_eq box26356_13_gram10_right_eq box26356_13_gram11_checked box26356_13_gram12_checked

private def box26356_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_13_gram9_right.bind (run row26356Orientation.signs 3 0xb1a4a4b67320))).map Grid.toRows)
private def box26356_13_gram17_run0 : Option (Grid 12) := box26356_13_gram17_run0Rows.map Grid.ofRows
private theorem box26356_13_gram17_run0_eq : (box26356_13_gram9_right.bind (run row26356Orientation.signs 3 0xb1a4a4b67320)) = box26356_13_gram17_run0 := by decide +kernel

private theorem box26356_13_gram17_run : box26356_13_gram9_right.bind (run row26356Orientation.signs 3 0xb1a4a4b67320) = box26356_13_gram17_run0 :=
  box26356_13_gram17_run0_eq

private def box26356_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_13_gram17_run0 0 0 4 7 (-164573523303746) false).map Grid.toRows)
private def box26356_13_gram17_left : Option (Grid 12) := box26356_13_gram17_leftRows.map Grid.ofRows
private theorem box26356_13_gram17_left_eq : splitChild? row26356Orientation.signs box26356_13_gram17_run0 0 0 4 7 (-164573523303746) false = box26356_13_gram17_left := by decide +kernel

private def box26356_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_13_gram17_run0 0 0 4 7 (-164573523303746) true).map Grid.toRows)
private def box26356_13_gram17_right : Option (Grid 12) := box26356_13_gram17_rightRows.map Grid.ofRows
private theorem box26356_13_gram17_right_eq : splitChild? row26356Orientation.signs box26356_13_gram17_run0 0 0 4 7 (-164573523303746) true = box26356_13_gram17_right := by decide +kernel

private def box26356_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_13_gram17_left.bind (run row26356Orientation.signs 1 0x7043))).map Grid.toRows)
private def box26356_13_gram18_run0 : Option (Grid 12) := box26356_13_gram18_run0Rows.map Grid.ofRows
private theorem box26356_13_gram18_run0_eq : (box26356_13_gram17_left.bind (run row26356Orientation.signs 1 0x7043)) = box26356_13_gram18_run0 := by decide +kernel

private theorem box26356_13_gram18_run : box26356_13_gram17_left.bind (run row26356Orientation.signs 1 0x7043) = box26356_13_gram18_run0 :=
  box26356_13_gram18_run0_eq

def box26356_13_gram18 : Tree 12 := .close 1 0x7043
private theorem box26356_13_gram18_checked : box26356_13_gram18.checkToFrom row26356Orientation.signs (fun _ => false) box26356_13_gram17_left = true :=
  Tree.checkToFrom_close_eq box26356_13_gram18_run (by decide +kernel)

private theorem box26356_13_gram19_run : box26356_13_gram17_right.bind (run row26356Orientation.signs 0 0x0) = box26356_13_gram17_right :=
  run_from_zero row26356Orientation.signs 0 box26356_13_gram17_right

private def box26356_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_13_gram17_right 0 0 0 7 (186300274118917) false).map Grid.toRows)
private def box26356_13_gram19_left : Option (Grid 12) := box26356_13_gram19_leftRows.map Grid.ofRows
private theorem box26356_13_gram19_left_eq : splitChild? row26356Orientation.signs box26356_13_gram17_right 0 0 0 7 (186300274118917) false = box26356_13_gram19_left := by decide +kernel

private def box26356_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_13_gram17_right 0 0 0 7 (186300274118917) true).map Grid.toRows)
private def box26356_13_gram19_right : Option (Grid 12) := box26356_13_gram19_rightRows.map Grid.ofRows
private theorem box26356_13_gram19_right_eq : splitChild? row26356Orientation.signs box26356_13_gram17_right 0 0 0 7 (186300274118917) true = box26356_13_gram19_right := by decide +kernel

private def box26356_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_13_gram19_left.bind (run row26356Orientation.signs 5 0x9253b087527332707340))).map Grid.toRows)
private def box26356_13_gram20_run0 : Option (Grid 12) := box26356_13_gram20_run0Rows.map Grid.ofRows
private theorem box26356_13_gram20_run0_eq : (box26356_13_gram19_left.bind (run row26356Orientation.signs 5 0x9253b087527332707340)) = box26356_13_gram20_run0 := by decide +kernel

private theorem box26356_13_gram20_run : box26356_13_gram19_left.bind (run row26356Orientation.signs 5 0x9253b087527332707340) = box26356_13_gram20_run0 :=
  box26356_13_gram20_run0_eq

private def box26356_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_13_gram20_run0 0 0 4 7 (-142447698646284) false).map Grid.toRows)
private def box26356_13_gram20_left : Option (Grid 12) := box26356_13_gram20_leftRows.map Grid.ofRows
private theorem box26356_13_gram20_left_eq : splitChild? row26356Orientation.signs box26356_13_gram20_run0 0 0 4 7 (-142447698646284) false = box26356_13_gram20_left := by decide +kernel

private def box26356_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_13_gram20_run0 0 0 4 7 (-142447698646284) true).map Grid.toRows)
private def box26356_13_gram20_right : Option (Grid 12) := box26356_13_gram20_rightRows.map Grid.ofRows
private theorem box26356_13_gram20_right_eq : splitChild? row26356Orientation.signs box26356_13_gram20_run0 0 0 4 7 (-142447698646284) true = box26356_13_gram20_right := by decide +kernel

private def box26356_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_13_gram20_left.bind (run row26356Orientation.signs 32 0x86b5b6a585b486b165b1b5618561b651b5415460b64065ba85b9b195504354b1b681b5716571b0415041b64086406140b195917460728671b5715471546198417620b587b195b1847184b0849874b5736072913261408430813021307620b187b784b38471848074857392736072854184703270764073407140))).map Grid.toRows)
private def box26356_13_gram21_run0 : Option (Grid 12) := box26356_13_gram21_run0Rows.map Grid.ofRows
private theorem box26356_13_gram21_run0_eq : (box26356_13_gram20_left.bind (run row26356Orientation.signs 32 0x86b5b6a585b486b165b1b5618561b651b5415460b64065ba85b9b195504354b1b681b5716571b0415041b64086406140b195917460728671b5715471546198417620b587b195b1847184b0849874b5736072913261408430813021307620b187b784b38471848074857392736072854184703270764073407140)) = box26356_13_gram21_run0 := by decide +kernel

private def box26356_13_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_13_gram21_run0.bind (run row26356Orientation.signs 29 0x86b5b6a585b486b165b1b5618561b651b5415460b64065ba85b9b195504354b1b681b5716571b0415041b64086406140b195917460728671b571))).map Grid.toRows)
private def box26356_13_gram21_run32 : Option (Grid 12) := box26356_13_gram21_run32Rows.map Grid.ofRows
private theorem box26356_13_gram21_run32_eq : (box26356_13_gram21_run0.bind (run row26356Orientation.signs 29 0x86b5b6a585b486b165b1b5618561b651b5415460b64065ba85b9b195504354b1b681b5716571b0415041b64086406140b195917460728671b571)) = box26356_13_gram21_run32 := by decide +kernel

private theorem box26356_13_gram21_run : box26356_13_gram20_left.bind (run row26356Orientation.signs 61 0x86b5b6a585b486b165b1b5618561b651b5415460b64065ba85b9b195504354b1b681b5716571b0415041b64086406140b195917460728671b5715471546198417620b587b195b1847184b0849874b5736072913261408430813021307620b187b784b38471848074857392736072854184703270764073407140) = box26356_13_gram21_run32 :=
  run_from_eq row26356Orientation.signs 32 29 0x86b5b6a585b486b165b1b5618561b651b5415460b64065ba85b9b195504354b1b681b5716571b0415041b64086406140b195917460728671b5715471546198417620b587b195b1847184b0849874b5736072913261408430813021307620b187b784b38471848074857392736072854184703270764073407140 box26356_13_gram21_run0_eq (box26356_13_gram21_run32_eq)

def box26356_13_gram21 : Tree 12 := .close 61 0x86b5b6a585b486b165b1b5618561b651b5415460b64065ba85b9b195504354b1b681b5716571b0415041b64086406140b195917460728671b5715471546198417620b587b195b1847184b0849874b5736072913261408430813021307620b187b784b38471848074857392736072854184703270764073407140
private theorem box26356_13_gram21_checked : box26356_13_gram21.checkToFrom row26356Orientation.signs (fun _ => false) box26356_13_gram20_left = true :=
  Tree.checkToFrom_close_eq box26356_13_gram21_run (by decide +kernel)

private theorem box26356_13_gram22_run : box26356_13_gram20_right.bind (run row26356Orientation.signs 0 0x0) = box26356_13_gram20_right :=
  run_from_zero row26356Orientation.signs 0 box26356_13_gram20_right

private def box26356_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_13_gram20_right 0 0 0 7 (174970418260589) false).map Grid.toRows)
private def box26356_13_gram22_left : Option (Grid 12) := box26356_13_gram22_leftRows.map Grid.ofRows
private theorem box26356_13_gram22_left_eq : splitChild? row26356Orientation.signs box26356_13_gram20_right 0 0 0 7 (174970418260589) false = box26356_13_gram22_left := by decide +kernel

private def box26356_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_13_gram20_right 0 0 0 7 (174970418260589) true).map Grid.toRows)
private def box26356_13_gram22_right : Option (Grid 12) := box26356_13_gram22_rightRows.map Grid.ofRows
private theorem box26356_13_gram22_right_eq : splitChild? row26356Orientation.signs box26356_13_gram20_right 0 0 0 7 (174970418260589) true = box26356_13_gram22_right := by decide +kernel

private def box26356_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_13_gram22_left.bind (run row26356Orientation.signs 5 0xb1879154547171407130))).map Grid.toRows)
private def box26356_13_gram23_run0 : Option (Grid 12) := box26356_13_gram23_run0Rows.map Grid.ofRows
private theorem box26356_13_gram23_run0_eq : (box26356_13_gram22_left.bind (run row26356Orientation.signs 5 0xb1879154547171407130)) = box26356_13_gram23_run0 := by decide +kernel

private theorem box26356_13_gram23_run : box26356_13_gram22_left.bind (run row26356Orientation.signs 5 0xb1879154547171407130) = box26356_13_gram23_run0 :=
  box26356_13_gram23_run0_eq

private def box26356_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_13_gram23_run0 0 0 4 7 (-131384786317553) false).map Grid.toRows)
private def box26356_13_gram23_left : Option (Grid 12) := box26356_13_gram23_leftRows.map Grid.ofRows
private theorem box26356_13_gram23_left_eq : splitChild? row26356Orientation.signs box26356_13_gram23_run0 0 0 4 7 (-131384786317553) false = box26356_13_gram23_left := by decide +kernel

private def box26356_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_13_gram23_run0 0 0 4 7 (-131384786317553) true).map Grid.toRows)
private def box26356_13_gram23_right : Option (Grid 12) := box26356_13_gram23_rightRows.map Grid.ofRows
private theorem box26356_13_gram23_right_eq : splitChild? row26356Orientation.signs box26356_13_gram23_run0 0 0 4 7 (-131384786317553) true = box26356_13_gram23_right := by decide +kernel

private def box26356_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_13_gram23_left.bind (run row26356Orientation.signs 11 0xb481b471b195b574b781b195b184b574847154717140))).map Grid.toRows)
private def box26356_13_gram24_run0 : Option (Grid 12) := box26356_13_gram24_run0Rows.map Grid.ofRows
private theorem box26356_13_gram24_run0_eq : (box26356_13_gram23_left.bind (run row26356Orientation.signs 11 0xb481b471b195b574b781b195b184b574847154717140)) = box26356_13_gram24_run0 := by decide +kernel

private theorem box26356_13_gram24_run : box26356_13_gram23_left.bind (run row26356Orientation.signs 11 0xb481b471b195b574b781b195b184b574847154717140) = box26356_13_gram24_run0 :=
  box26356_13_gram24_run0_eq

def box26356_13_gram24 : Tree 12 := .close 11 0xb481b471b195b574b781b195b184b574847154717140
private theorem box26356_13_gram24_checked : box26356_13_gram24.checkToFrom row26356Orientation.signs (fun _ => false) box26356_13_gram23_left = true :=
  Tree.checkToFrom_close_eq box26356_13_gram24_run (by decide +kernel)

private def box26356_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_13_gram23_right.bind (run row26356Orientation.signs 9 0xb074b781b741b041b1957194b574b1745471))).map Grid.toRows)
private def box26356_13_gram25_run0 : Option (Grid 12) := box26356_13_gram25_run0Rows.map Grid.ofRows
private theorem box26356_13_gram25_run0_eq : (box26356_13_gram23_right.bind (run row26356Orientation.signs 9 0xb074b781b741b041b1957194b574b1745471)) = box26356_13_gram25_run0 := by decide +kernel

private theorem box26356_13_gram25_run : box26356_13_gram23_right.bind (run row26356Orientation.signs 9 0xb074b781b741b041b1957194b574b1745471) = box26356_13_gram25_run0 :=
  box26356_13_gram25_run0_eq

def box26356_13_gram25 : Tree 12 := .close 9 0xb074b781b741b041b1957194b574b1745471
private theorem box26356_13_gram25_checked : box26356_13_gram25.checkToFrom row26356Orientation.signs (fun _ => false) box26356_13_gram23_right = true :=
  Tree.checkToFrom_close_eq box26356_13_gram25_run (by decide +kernel)

def box26356_13_gram23 : Tree 12 := .split 5 0xb1879154547171407130 4 7 (-131384786317553) box26356_13_gram24 box26356_13_gram25
private theorem box26356_13_gram23_checked : box26356_13_gram23.checkToFrom row26356Orientation.signs (fun _ => false) box26356_13_gram22_left = true :=
  Tree.checkToFrom_split_eq box26356_13_gram23_run box26356_13_gram23_left_eq box26356_13_gram23_right_eq box26356_13_gram24_checked box26356_13_gram25_checked

private def box26356_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_13_gram22_right.bind (run row26356Orientation.signs 25 0xb1957620b5876072762085b960729832984190418270b187b574917491549273807385715471327076407340714071307320))).map Grid.toRows)
private def box26356_13_gram26_run0 : Option (Grid 12) := box26356_13_gram26_run0Rows.map Grid.ofRows
private theorem box26356_13_gram26_run0_eq : (box26356_13_gram22_right.bind (run row26356Orientation.signs 25 0xb1957620b5876072762085b960729832984190418270b187b574917491549273807385715471327076407340714071307320)) = box26356_13_gram26_run0 := by decide +kernel

private theorem box26356_13_gram26_run : box26356_13_gram22_right.bind (run row26356Orientation.signs 25 0xb1957620b5876072762085b960729832984190418270b187b574917491549273807385715471327076407340714071307320) = box26356_13_gram26_run0 :=
  box26356_13_gram26_run0_eq

private def box26356_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_13_gram26_run0 0 0 4 7 (-131384786317553) false).map Grid.toRows)
private def box26356_13_gram26_left : Option (Grid 12) := box26356_13_gram26_leftRows.map Grid.ofRows
private theorem box26356_13_gram26_left_eq : splitChild? row26356Orientation.signs box26356_13_gram26_run0 0 0 4 7 (-131384786317553) false = box26356_13_gram26_left := by decide +kernel

private def box26356_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_13_gram26_run0 0 0 4 7 (-131384786317553) true).map Grid.toRows)
private def box26356_13_gram26_right : Option (Grid 12) := box26356_13_gram26_rightRows.map Grid.ofRows
private theorem box26356_13_gram26_right_eq : splitChild? row26356Orientation.signs box26356_13_gram26_run0 0 0 4 7 (-131384786317553) true = box26356_13_gram26_right := by decide +kernel

private def box26356_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_13_gram26_left.bind (run row26356Orientation.signs 32 0x86b5b6a585b4b57486b1b781b68165718561b64086406140762065ba85b9b587b1956072b6818671b5716571b041b69096408640614098308430762085b9b784b184b0849874907480746072983286718571847154713270764073407140))).map Grid.toRows)
private def box26356_13_gram27_run0 : Option (Grid 12) := box26356_13_gram27_run0Rows.map Grid.ofRows
private theorem box26356_13_gram27_run0_eq : (box26356_13_gram26_left.bind (run row26356Orientation.signs 32 0x86b5b6a585b4b57486b1b781b68165718561b64086406140762065ba85b9b587b1956072b6818671b5716571b041b69096408640614098308430762085b9b784b184b0849874907480746072983286718571847154713270764073407140)) = box26356_13_gram27_run0 := by decide +kernel

private def box26356_13_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_13_gram27_run0.bind (run row26356Orientation.signs 15 0x86b5b6a585b4b57486b1b781b68165718561b64086406140762065ba85b9))).map Grid.toRows)
private def box26356_13_gram27_run32 : Option (Grid 12) := box26356_13_gram27_run32Rows.map Grid.ofRows
private theorem box26356_13_gram27_run32_eq : (box26356_13_gram27_run0.bind (run row26356Orientation.signs 15 0x86b5b6a585b4b57486b1b781b68165718561b64086406140762065ba85b9)) = box26356_13_gram27_run32 := by decide +kernel

private theorem box26356_13_gram27_run : box26356_13_gram26_left.bind (run row26356Orientation.signs 47 0x86b5b6a585b4b57486b1b781b68165718561b64086406140762065ba85b9b587b1956072b6818671b5716571b041b69096408640614098308430762085b9b784b184b0849874907480746072983286718571847154713270764073407140) = box26356_13_gram27_run32 :=
  run_from_eq row26356Orientation.signs 32 15 0x86b5b6a585b4b57486b1b781b68165718561b64086406140762065ba85b9b587b1956072b6818671b5716571b041b69096408640614098308430762085b9b784b184b0849874907480746072983286718571847154713270764073407140 box26356_13_gram27_run0_eq (box26356_13_gram27_run32_eq)

def box26356_13_gram27 : Tree 12 := .close 47 0x86b5b6a585b4b57486b1b781b68165718561b64086406140762065ba85b9b587b1956072b6818671b5716571b041b69096408640614098308430762085b9b784b184b0849874907480746072983286718571847154713270764073407140
private theorem box26356_13_gram27_checked : box26356_13_gram27.checkToFrom row26356Orientation.signs (fun _ => false) box26356_13_gram26_left = true :=
  Tree.checkToFrom_close_eq box26356_13_gram27_run (by decide +kernel)

private def box26356_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_13_gram26_right.bind (run row26356Orientation.signs 10 0xb17575b4b174b781b187b195b574b75454717140))).map Grid.toRows)
private def box26356_13_gram28_run0 : Option (Grid 12) := box26356_13_gram28_run0Rows.map Grid.ofRows
private theorem box26356_13_gram28_run0_eq : (box26356_13_gram26_right.bind (run row26356Orientation.signs 10 0xb17575b4b174b781b187b195b574b75454717140)) = box26356_13_gram28_run0 := by decide +kernel

private theorem box26356_13_gram28_run : box26356_13_gram26_right.bind (run row26356Orientation.signs 10 0xb17575b4b174b781b187b195b574b75454717140) = box26356_13_gram28_run0 :=
  box26356_13_gram28_run0_eq

def box26356_13_gram28 : Tree 12 := .close 10 0xb17575b4b174b781b187b195b574b75454717140
private theorem box26356_13_gram28_checked : box26356_13_gram28.checkToFrom row26356Orientation.signs (fun _ => false) box26356_13_gram26_right = true :=
  Tree.checkToFrom_close_eq box26356_13_gram28_run (by decide +kernel)

def box26356_13_gram26 : Tree 12 := .split 25 0xb1957620b5876072762085b960729832984190418270b187b574917491549273807385715471327076407340714071307320 4 7 (-131384786317553) box26356_13_gram27 box26356_13_gram28
private theorem box26356_13_gram26_checked : box26356_13_gram26.checkToFrom row26356Orientation.signs (fun _ => false) box26356_13_gram22_right = true :=
  Tree.checkToFrom_split_eq box26356_13_gram26_run box26356_13_gram26_left_eq box26356_13_gram26_right_eq box26356_13_gram27_checked box26356_13_gram28_checked

def box26356_13_gram22 : Tree 12 := .split 0 0x0 0 7 (174970418260589) box26356_13_gram23 box26356_13_gram26
private theorem box26356_13_gram22_checked : box26356_13_gram22.checkToFrom row26356Orientation.signs (fun _ => false) box26356_13_gram20_right = true :=
  Tree.checkToFrom_split_eq box26356_13_gram22_run box26356_13_gram22_left_eq box26356_13_gram22_right_eq box26356_13_gram23_checked box26356_13_gram26_checked

def box26356_13_gram20 : Tree 12 := .split 5 0x9253b087527332707340 4 7 (-142447698646284) box26356_13_gram21 box26356_13_gram22
private theorem box26356_13_gram20_checked : box26356_13_gram20.checkToFrom row26356Orientation.signs (fun _ => false) box26356_13_gram19_left = true :=
  Tree.checkToFrom_split_eq box26356_13_gram20_run box26356_13_gram20_left_eq box26356_13_gram20_right_eq box26356_13_gram21_checked box26356_13_gram22_checked

private def box26356_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_13_gram19_right.bind (run row26356Orientation.signs 32 0xb1957364927382732173607291327032b54163407130213076203210b19573642173607291327032b54163407130213076203210b19573649273217360727032634071302130762032107364217360727032b54163407130213076203210b19573645493217360727032634071302130762032102173607270325371736432706340713021307620736491646072634061407620b1849674b57360727620b187b3847184925360728430713076206310807452736072854184703270764073407320))).map Grid.toRows)
private def box26356_13_gram29_run0 : Option (Grid 12) := box26356_13_gram29_run0Rows.map Grid.ofRows
private theorem box26356_13_gram29_run0_eq : (box26356_13_gram19_right.bind (run row26356Orientation.signs 32 0xb1957364927382732173607291327032b54163407130213076203210b19573642173607291327032b54163407130213076203210b19573649273217360727032634071302130762032107364217360727032b54163407130213076203210b19573645493217360727032634071302130762032102173607270325371736432706340713021307620736491646072634061407620b1849674b57360727620b187b3847184925360728430713076206310807452736072854184703270764073407320)) = box26356_13_gram29_run0 := by decide +kernel

private def box26356_13_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_13_gram29_run0.bind (run row26356Orientation.signs 32 0xb1957364927382732173607291327032b54163407130213076203210b19573642173607291327032b54163407130213076203210b19573649273217360727032634071302130762032107364217360727032b54163407130213076203210b19573645493217360727032634071302130762032102173607270325371736432706340))).map Grid.toRows)
private def box26356_13_gram29_run32 : Option (Grid 12) := box26356_13_gram29_run32Rows.map Grid.ofRows
private theorem box26356_13_gram29_run32_eq : (box26356_13_gram29_run0.bind (run row26356Orientation.signs 32 0xb1957364927382732173607291327032b54163407130213076203210b19573642173607291327032b54163407130213076203210b19573649273217360727032634071302130762032107364217360727032b54163407130213076203210b19573645493217360727032634071302130762032102173607270325371736432706340)) = box26356_13_gram29_run32 := by decide +kernel

private def box26356_13_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_13_gram29_run32.bind (run row26356Orientation.signs 32 0xb1957364927382732173607291327032b54163407130213076203210b19573642173607291327032b54163407130213076203210b195736492732173607270326340))).map Grid.toRows)
private def box26356_13_gram29_run64 : Option (Grid 12) := box26356_13_gram29_run64Rows.map Grid.ofRows
private theorem box26356_13_gram29_run64_eq : (box26356_13_gram29_run32.bind (run row26356Orientation.signs 32 0xb1957364927382732173607291327032b54163407130213076203210b19573642173607291327032b54163407130213076203210b195736492732173607270326340)) = box26356_13_gram29_run64 := by decide +kernel

private def box26356_13_gram29_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_13_gram29_run64.bind (run row26356Orientation.signs 1 0xb195))).map Grid.toRows)
private def box26356_13_gram29_run96 : Option (Grid 12) := box26356_13_gram29_run96Rows.map Grid.ofRows
private theorem box26356_13_gram29_run96_eq : (box26356_13_gram29_run64.bind (run row26356Orientation.signs 1 0xb195)) = box26356_13_gram29_run96 := by decide +kernel

private theorem box26356_13_gram29_run : box26356_13_gram19_right.bind (run row26356Orientation.signs 97 0xb1957364927382732173607291327032b54163407130213076203210b19573642173607291327032b54163407130213076203210b19573649273217360727032634071302130762032107364217360727032b54163407130213076203210b19573645493217360727032634071302130762032102173607270325371736432706340713021307620736491646072634061407620b1849674b57360727620b187b3847184925360728430713076206310807452736072854184703270764073407320) = box26356_13_gram29_run96 :=
  run_from_eq row26356Orientation.signs 32 65 0xb1957364927382732173607291327032b54163407130213076203210b19573642173607291327032b54163407130213076203210b19573649273217360727032634071302130762032107364217360727032b54163407130213076203210b19573645493217360727032634071302130762032102173607270325371736432706340713021307620736491646072634061407620b1849674b57360727620b187b3847184925360728430713076206310807452736072854184703270764073407320 box26356_13_gram29_run0_eq (run_from_eq row26356Orientation.signs 32 33 0xb1957364927382732173607291327032b54163407130213076203210b19573642173607291327032b54163407130213076203210b19573649273217360727032634071302130762032107364217360727032b54163407130213076203210b19573645493217360727032634071302130762032102173607270325371736432706340 box26356_13_gram29_run32_eq (run_from_eq row26356Orientation.signs 32 1 0xb1957364927382732173607291327032b54163407130213076203210b19573642173607291327032b54163407130213076203210b195736492732173607270326340 box26356_13_gram29_run64_eq (box26356_13_gram29_run96_eq)))

private def box26356_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_13_gram29_run96 0 0 4 7 (-140402264840640) false).map Grid.toRows)
private def box26356_13_gram29_left : Option (Grid 12) := box26356_13_gram29_leftRows.map Grid.ofRows
private theorem box26356_13_gram29_left_eq : splitChild? row26356Orientation.signs box26356_13_gram29_run96 0 0 4 7 (-140402264840640) false = box26356_13_gram29_left := by decide +kernel

private def box26356_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_13_gram29_run96 0 0 4 7 (-140402264840640) true).map Grid.toRows)
private def box26356_13_gram29_right : Option (Grid 12) := box26356_13_gram29_rightRows.map Grid.ofRows
private theorem box26356_13_gram29_right_eq : splitChild? row26356Orientation.signs box26356_13_gram29_run96 0 0 4 7 (-140402264840640) true = box26356_13_gram29_right := by decide +kernel

private def box26356_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_13_gram29_left.bind (run row26356Orientation.signs 2 0x70627640))).map Grid.toRows)
private def box26356_13_gram30_run0 : Option (Grid 12) := box26356_13_gram30_run0Rows.map Grid.ofRows
private theorem box26356_13_gram30_run0_eq : (box26356_13_gram29_left.bind (run row26356Orientation.signs 2 0x70627640)) = box26356_13_gram30_run0 := by decide +kernel

private theorem box26356_13_gram30_run : box26356_13_gram29_left.bind (run row26356Orientation.signs 2 0x70627640) = box26356_13_gram30_run0 :=
  box26356_13_gram30_run0_eq

def box26356_13_gram30 : Tree 12 := .close 2 0x70627640
private theorem box26356_13_gram30_checked : box26356_13_gram30.checkToFrom row26356Orientation.signs (fun _ => false) box26356_13_gram29_left = true :=
  Tree.checkToFrom_close_eq box26356_13_gram30_run (by decide +kernel)

private def box26356_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_13_gram29_right.bind (run row26356Orientation.signs 32 0x754175b971b854b7b175b573b7815371714075b971b8b1957364b7837032b571b3417620321075b971b8b1957364b7832173b571b34163407140213075b971b8b1957364b78360727032b571b34171307620321075b9b1957364b783217360727032b571b3416340714071307620321075b9b1957364b783217360727032b3416340213076203210b587b1957364b7832173607270328571b34163407140713021307620321085b9b587b1957364b783217360729832703285718271b541b34163407140713021307620321085b9b19598749174736492738273217360729832703254718271b541634071407130213076203210))).map Grid.toRows)
private def box26356_13_gram31_run0 : Option (Grid 12) := box26356_13_gram31_run0Rows.map Grid.ofRows
private theorem box26356_13_gram31_run0_eq : (box26356_13_gram29_right.bind (run row26356Orientation.signs 32 0x754175b971b854b7b175b573b7815371714075b971b8b1957364b7837032b571b3417620321075b971b8b1957364b7832173b571b34163407140213075b971b8b1957364b78360727032b571b34171307620321075b9b1957364b783217360727032b571b3416340714071307620321075b9b1957364b783217360727032b3416340213076203210b587b1957364b7832173607270328571b34163407140713021307620321085b9b587b1957364b783217360729832703285718271b541b34163407140713021307620321085b9b19598749174736492738273217360729832703254718271b541634071407130213076203210)) = box26356_13_gram31_run0 := by decide +kernel

private def box26356_13_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_13_gram31_run0.bind (run row26356Orientation.signs 32 0x754175b971b854b7b175b573b7815371714075b971b8b1957364b7837032b571b3417620321075b971b8b1957364b7832173b571b34163407140213075b971b8b1957364b78360727032b571b34171307620321075b9b1957364b783217360727032b571b3416340714071307620321075b9b1957364b783217360727032b3416340213076203210b587b1957364b7832173607270328571b34163407140713021307620321085b9b587b1957364b78321736072))).map Grid.toRows)
private def box26356_13_gram31_run32 : Option (Grid 12) := box26356_13_gram31_run32Rows.map Grid.ofRows
private theorem box26356_13_gram31_run32_eq : (box26356_13_gram31_run0.bind (run row26356Orientation.signs 32 0x754175b971b854b7b175b573b7815371714075b971b8b1957364b7837032b571b3417620321075b971b8b1957364b7832173b571b34163407140213075b971b8b1957364b78360727032b571b34171307620321075b9b1957364b783217360727032b571b3416340714071307620321075b9b1957364b783217360727032b3416340213076203210b587b1957364b7832173607270328571b34163407140713021307620321085b9b587b1957364b78321736072)) = box26356_13_gram31_run32 := by decide +kernel

private def box26356_13_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_13_gram31_run32.bind (run row26356Orientation.signs 32 0x754175b971b854b7b175b573b7815371714075b971b8b1957364b7837032b571b3417620321075b971b8b1957364b7832173b571b34163407140213075b971b8b1957364b78360727032b571b34171307620321075b9b1957364b783217360727032b571b3416340714071307620321075b9b195))).map Grid.toRows)
private def box26356_13_gram31_run64 : Option (Grid 12) := box26356_13_gram31_run64Rows.map Grid.ofRows
private theorem box26356_13_gram31_run64_eq : (box26356_13_gram31_run32.bind (run row26356Orientation.signs 32 0x754175b971b854b7b175b573b7815371714075b971b8b1957364b7837032b571b3417620321075b971b8b1957364b7832173b571b34163407140213075b971b8b1957364b78360727032b571b34171307620321075b9b1957364b783217360727032b571b3416340714071307620321075b9b195)) = box26356_13_gram31_run64 := by decide +kernel

private def box26356_13_gram31_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_13_gram31_run64.bind (run row26356Orientation.signs 26 0x754175b971b854b7b175b573b7815371714075b971b8b1957364b7837032b571b3417620321075b971b8b1957364b7832173b571))).map Grid.toRows)
private def box26356_13_gram31_run96 : Option (Grid 12) := box26356_13_gram31_run96Rows.map Grid.ofRows
private theorem box26356_13_gram31_run96_eq : (box26356_13_gram31_run64.bind (run row26356Orientation.signs 26 0x754175b971b854b7b175b573b7815371714075b971b8b1957364b7837032b571b3417620321075b971b8b1957364b7832173b571)) = box26356_13_gram31_run96 := by decide +kernel

private theorem box26356_13_gram31_run : box26356_13_gram29_right.bind (run row26356Orientation.signs 122 0x754175b971b854b7b175b573b7815371714075b971b8b1957364b7837032b571b3417620321075b971b8b1957364b7832173b571b34163407140213075b971b8b1957364b78360727032b571b34171307620321075b9b1957364b783217360727032b571b3416340714071307620321075b9b1957364b783217360727032b3416340213076203210b587b1957364b7832173607270328571b34163407140713021307620321085b9b587b1957364b783217360729832703285718271b541b34163407140713021307620321085b9b19598749174736492738273217360729832703254718271b541634071407130213076203210) = box26356_13_gram31_run96 :=
  run_from_eq row26356Orientation.signs 32 90 0x754175b971b854b7b175b573b7815371714075b971b8b1957364b7837032b571b3417620321075b971b8b1957364b7832173b571b34163407140213075b971b8b1957364b78360727032b571b34171307620321075b9b1957364b783217360727032b571b3416340714071307620321075b9b1957364b783217360727032b3416340213076203210b587b1957364b7832173607270328571b34163407140713021307620321085b9b587b1957364b783217360729832703285718271b541b34163407140713021307620321085b9b19598749174736492738273217360729832703254718271b541634071407130213076203210 box26356_13_gram31_run0_eq (run_from_eq row26356Orientation.signs 32 58 0x754175b971b854b7b175b573b7815371714075b971b8b1957364b7837032b571b3417620321075b971b8b1957364b7832173b571b34163407140213075b971b8b1957364b78360727032b571b34171307620321075b9b1957364b783217360727032b571b3416340714071307620321075b9b1957364b783217360727032b3416340213076203210b587b1957364b7832173607270328571b34163407140713021307620321085b9b587b1957364b78321736072 box26356_13_gram31_run32_eq (run_from_eq row26356Orientation.signs 32 26 0x754175b971b854b7b175b573b7815371714075b971b8b1957364b7837032b571b3417620321075b971b8b1957364b7832173b571b34163407140213075b971b8b1957364b78360727032b571b34171307620321075b9b1957364b783217360727032b571b3416340714071307620321075b9b195 box26356_13_gram31_run64_eq (box26356_13_gram31_run96_eq)))

def box26356_13_gram31 : Tree 12 := .close 122 0x754175b971b854b7b175b573b7815371714075b971b8b1957364b7837032b571b3417620321075b971b8b1957364b7832173b571b34163407140213075b971b8b1957364b78360727032b571b34171307620321075b9b1957364b783217360727032b571b3416340714071307620321075b9b1957364b783217360727032b3416340213076203210b587b1957364b7832173607270328571b34163407140713021307620321085b9b587b1957364b783217360729832703285718271b541b34163407140713021307620321085b9b19598749174736492738273217360729832703254718271b541634071407130213076203210
private theorem box26356_13_gram31_checked : box26356_13_gram31.checkToFrom row26356Orientation.signs (fun _ => false) box26356_13_gram29_right = true :=
  Tree.checkToFrom_close_eq box26356_13_gram31_run (by decide +kernel)

def box26356_13_gram29 : Tree 12 := .split 97 0xb1957364927382732173607291327032b54163407130213076203210b19573642173607291327032b54163407130213076203210b19573649273217360727032634071302130762032107364217360727032b54163407130213076203210b19573645493217360727032634071302130762032102173607270325371736432706340713021307620736491646072634061407620b1849674b57360727620b187b3847184925360728430713076206310807452736072854184703270764073407320 4 7 (-140402264840640) box26356_13_gram30 box26356_13_gram31
private theorem box26356_13_gram29_checked : box26356_13_gram29.checkToFrom row26356Orientation.signs (fun _ => false) box26356_13_gram19_right = true :=
  Tree.checkToFrom_split_eq box26356_13_gram29_run box26356_13_gram29_left_eq box26356_13_gram29_right_eq box26356_13_gram30_checked box26356_13_gram31_checked

def box26356_13_gram19 : Tree 12 := .split 0 0x0 0 7 (186300274118917) box26356_13_gram20 box26356_13_gram29
private theorem box26356_13_gram19_checked : box26356_13_gram19.checkToFrom row26356Orientation.signs (fun _ => false) box26356_13_gram17_right = true :=
  Tree.checkToFrom_split_eq box26356_13_gram19_run box26356_13_gram19_left_eq box26356_13_gram19_right_eq box26356_13_gram20_checked box26356_13_gram29_checked

def box26356_13_gram17 : Tree 12 := .split 3 0xb1a4a4b67320 4 7 (-164573523303746) box26356_13_gram18 box26356_13_gram19
private theorem box26356_13_gram17_checked : box26356_13_gram17.checkToFrom row26356Orientation.signs (fun _ => false) box26356_13_gram9_right = true :=
  Tree.checkToFrom_split_eq box26356_13_gram17_run box26356_13_gram17_left_eq box26356_13_gram17_right_eq box26356_13_gram18_checked box26356_13_gram19_checked

def box26356_13_gram9 : Tree 12 := .split 1 0xb784 0 7 (163640562402261) box26356_13_gram10 box26356_13_gram17
private theorem box26356_13_gram9_checked : box26356_13_gram9.checkToFrom row26356Orientation.signs (fun _ => false) box26356_13_gram8_left = true :=
  Tree.checkToFrom_split_eq box26356_13_gram9_run box26356_13_gram9_left_eq box26356_13_gram9_right_eq box26356_13_gram10_checked box26356_13_gram17_checked

private theorem box26356_13_gram32_run : box26356_13_gram8_right.bind (run row26356Orientation.signs 0 0x0) = box26356_13_gram8_right :=
  run_from_zero row26356Orientation.signs 0 box26356_13_gram8_right

private def box26356_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_13_gram8_right 0 0 0 7 (163640562402261) false).map Grid.toRows)
private def box26356_13_gram32_left : Option (Grid 12) := box26356_13_gram32_leftRows.map Grid.ofRows
private theorem box26356_13_gram32_left_eq : splitChild? row26356Orientation.signs box26356_13_gram8_right 0 0 0 7 (163640562402261) false = box26356_13_gram32_left := by decide +kernel

private def box26356_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_13_gram8_right 0 0 0 7 (163640562402261) true).map Grid.toRows)
private def box26356_13_gram32_right : Option (Grid 12) := box26356_13_gram32_rightRows.map Grid.ofRows
private theorem box26356_13_gram32_right_eq : splitChild? row26356Orientation.signs box26356_13_gram8_right 0 0 0 7 (163640562402261) true = box26356_13_gram32_right := by decide +kernel

private def box26356_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_13_gram32_left.bind (run row26356Orientation.signs 2 0x71307340))).map Grid.toRows)
private def box26356_13_gram33_run0 : Option (Grid 12) := box26356_13_gram33_run0Rows.map Grid.ofRows
private theorem box26356_13_gram33_run0_eq : (box26356_13_gram32_left.bind (run row26356Orientation.signs 2 0x71307340)) = box26356_13_gram33_run0 := by decide +kernel

private theorem box26356_13_gram33_run : box26356_13_gram32_left.bind (run row26356Orientation.signs 2 0x71307340) = box26356_13_gram33_run0 :=
  box26356_13_gram33_run0_eq

private def box26356_13_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_13_gram33_run0 0 0 4 7 (-76002818065445) false).map Grid.toRows)
private def box26356_13_gram33_left : Option (Grid 12) := box26356_13_gram33_leftRows.map Grid.ofRows
private theorem box26356_13_gram33_left_eq : splitChild? row26356Orientation.signs box26356_13_gram33_run0 0 0 4 7 (-76002818065445) false = box26356_13_gram33_left := by decide +kernel

private def box26356_13_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_13_gram33_run0 0 0 4 7 (-76002818065445) true).map Grid.toRows)
private def box26356_13_gram33_right : Option (Grid 12) := box26356_13_gram33_rightRows.map Grid.ofRows
private theorem box26356_13_gram33_right_eq : splitChild? row26356Orientation.signs box26356_13_gram33_run0 0 0 4 7 (-76002818065445) true = box26356_13_gram33_right := by decide +kernel

private def box26356_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_13_gram33_left.bind (run row26356Orientation.signs 32 0xb781b741b14071b8b19571b4b574b074b08380735471b741b34173b871b8b395b19571b4b574b1745471b7415341b041b187b1957194b574b7549154b05454717140713054977340))).map Grid.toRows)
private def box26356_13_gram34_run0 : Option (Grid 12) := box26356_13_gram34_run0Rows.map Grid.ofRows
private theorem box26356_13_gram34_run0_eq : (box26356_13_gram33_left.bind (run row26356Orientation.signs 32 0xb781b741b14071b8b19571b4b574b074b08380735471b741b34173b871b8b395b19571b4b574b1745471b7415341b041b187b1957194b574b7549154b05454717140713054977340)) = box26356_13_gram34_run0 := by decide +kernel

private def box26356_13_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_13_gram34_run0.bind (run row26356Orientation.signs 4 0xb781b741b14071b8))).map Grid.toRows)
private def box26356_13_gram34_run32 : Option (Grid 12) := box26356_13_gram34_run32Rows.map Grid.ofRows
private theorem box26356_13_gram34_run32_eq : (box26356_13_gram34_run0.bind (run row26356Orientation.signs 4 0xb781b741b14071b8)) = box26356_13_gram34_run32 := by decide +kernel

private theorem box26356_13_gram34_run : box26356_13_gram33_left.bind (run row26356Orientation.signs 36 0xb781b741b14071b8b19571b4b574b074b08380735471b741b34173b871b8b395b19571b4b574b1745471b7415341b041b187b1957194b574b7549154b05454717140713054977340) = box26356_13_gram34_run32 :=
  run_from_eq row26356Orientation.signs 32 4 0xb781b741b14071b8b19571b4b574b074b08380735471b741b34173b871b8b395b19571b4b574b1745471b7415341b041b187b1957194b574b7549154b05454717140713054977340 box26356_13_gram34_run0_eq (box26356_13_gram34_run32_eq)

def box26356_13_gram34 : Tree 12 := .close 36 0xb781b741b14071b8b19571b4b574b074b08380735471b741b34173b871b8b395b19571b4b574b1745471b7415341b041b187b1957194b574b7549154b05454717140713054977340
private theorem box26356_13_gram34_checked : box26356_13_gram34.checkToFrom row26356Orientation.signs (fun _ => false) box26356_13_gram33_left = true :=
  Tree.checkToFrom_close_eq box26356_13_gram34_run (by decide +kernel)

private def box26356_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_13_gram33_right.bind (run row26356Orientation.signs 3 0x759454717140))).map Grid.toRows)
private def box26356_13_gram35_run0 : Option (Grid 12) := box26356_13_gram35_run0Rows.map Grid.ofRows
private theorem box26356_13_gram35_run0_eq : (box26356_13_gram33_right.bind (run row26356Orientation.signs 3 0x759454717140)) = box26356_13_gram35_run0 := by decide +kernel

private theorem box26356_13_gram35_run : box26356_13_gram33_right.bind (run row26356Orientation.signs 3 0x759454717140) = box26356_13_gram35_run0 :=
  box26356_13_gram35_run0_eq

def box26356_13_gram35 : Tree 12 := .close 3 0x759454717140
private theorem box26356_13_gram35_checked : box26356_13_gram35.checkToFrom row26356Orientation.signs (fun _ => false) box26356_13_gram33_right = true :=
  Tree.checkToFrom_close_eq box26356_13_gram35_run (by decide +kernel)

def box26356_13_gram33 : Tree 12 := .split 2 0x71307340 4 7 (-76002818065445) box26356_13_gram34 box26356_13_gram35
private theorem box26356_13_gram33_checked : box26356_13_gram33.checkToFrom row26356Orientation.signs (fun _ => false) box26356_13_gram32_left = true :=
  Tree.checkToFrom_split_eq box26356_13_gram33_run box26356_13_gram33_left_eq box26356_13_gram33_right_eq box26356_13_gram34_checked box26356_13_gram35_checked

private def box26356_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_13_gram32_right.bind (run row26356Orientation.signs 1 0x7320))).map Grid.toRows)
private def box26356_13_gram36_run0 : Option (Grid 12) := box26356_13_gram36_run0Rows.map Grid.ofRows
private theorem box26356_13_gram36_run0_eq : (box26356_13_gram32_right.bind (run row26356Orientation.signs 1 0x7320)) = box26356_13_gram36_run0 := by decide +kernel

private theorem box26356_13_gram36_run : box26356_13_gram32_right.bind (run row26356Orientation.signs 1 0x7320) = box26356_13_gram36_run0 :=
  box26356_13_gram36_run0_eq

private def box26356_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_13_gram36_run0 0 0 4 7 (-76002818065445) false).map Grid.toRows)
private def box26356_13_gram36_left : Option (Grid 12) := box26356_13_gram36_leftRows.map Grid.ofRows
private theorem box26356_13_gram36_left_eq : splitChild? row26356Orientation.signs box26356_13_gram36_run0 0 0 4 7 (-76002818065445) false = box26356_13_gram36_left := by decide +kernel

private def box26356_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_13_gram36_run0 0 0 4 7 (-76002818065445) true).map Grid.toRows)
private def box26356_13_gram36_right : Option (Grid 12) := box26356_13_gram36_rightRows.map Grid.ofRows
private theorem box26356_13_gram36_right_eq : splitChild? row26356Orientation.signs box26356_13_gram36_run0 0 0 4 7 (-76002818065445) true = box26356_13_gram36_right := by decide +kernel

private theorem box26356_13_gram37_run : box26356_13_gram36_left.bind (run row26356Orientation.signs 0 0x0) = box26356_13_gram36_left :=
  run_from_zero row26356Orientation.signs 0 box26356_13_gram36_left

private def box26356_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_13_gram36_left 0 0 0 7 (186300274118917) false).map Grid.toRows)
private def box26356_13_gram37_left : Option (Grid 12) := box26356_13_gram37_leftRows.map Grid.ofRows
private theorem box26356_13_gram37_left_eq : splitChild? row26356Orientation.signs box26356_13_gram36_left 0 0 0 7 (186300274118917) false = box26356_13_gram37_left := by decide +kernel

private def box26356_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_13_gram36_left 0 0 0 7 (186300274118917) true).map Grid.toRows)
private def box26356_13_gram37_right : Option (Grid 12) := box26356_13_gram37_rightRows.map Grid.ofRows
private theorem box26356_13_gram37_right_eq : splitChild? row26356Orientation.signs box26356_13_gram36_left 0 0 0 7 (186300274118917) true = box26356_13_gram37_right := by decide +kernel

private def box26356_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_13_gram37_left.bind (run row26356Orientation.signs 4 0xb574547171307340))).map Grid.toRows)
private def box26356_13_gram38_run0 : Option (Grid 12) := box26356_13_gram38_run0Rows.map Grid.ofRows
private theorem box26356_13_gram38_run0_eq : (box26356_13_gram37_left.bind (run row26356Orientation.signs 4 0xb574547171307340)) = box26356_13_gram38_run0 := by decide +kernel

private theorem box26356_13_gram38_run : box26356_13_gram37_left.bind (run row26356Orientation.signs 4 0xb574547171307340) = box26356_13_gram38_run0 :=
  box26356_13_gram38_run0_eq

private def box26356_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_13_gram38_run0 0 0 4 7 (-98162346027133) false).map Grid.toRows)
private def box26356_13_gram38_left : Option (Grid 12) := box26356_13_gram38_leftRows.map Grid.ofRows
private theorem box26356_13_gram38_left_eq : splitChild? row26356Orientation.signs box26356_13_gram38_run0 0 0 4 7 (-98162346027133) false = box26356_13_gram38_left := by decide +kernel

private def box26356_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_13_gram38_run0 0 0 4 7 (-98162346027133) true).map Grid.toRows)
private def box26356_13_gram38_right : Option (Grid 12) := box26356_13_gram38_rightRows.map Grid.ofRows
private theorem box26356_13_gram38_right_eq : splitChild? row26356Orientation.signs box26356_13_gram38_run0 0 0 4 7 (-98162346027133) true = box26356_13_gram38_right := by decide +kernel

private def box26356_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_13_gram38_left.bind (run row26356Orientation.signs 16 0xb781b74171b8b187b195b5745471b74171b8b187b195b574b754915454717140))).map Grid.toRows)
private def box26356_13_gram39_run0 : Option (Grid 12) := box26356_13_gram39_run0Rows.map Grid.ofRows
private theorem box26356_13_gram39_run0_eq : (box26356_13_gram38_left.bind (run row26356Orientation.signs 16 0xb781b74171b8b187b195b5745471b74171b8b187b195b574b754915454717140)) = box26356_13_gram39_run0 := by decide +kernel

private theorem box26356_13_gram39_run : box26356_13_gram38_left.bind (run row26356Orientation.signs 16 0xb781b74171b8b187b195b5745471b74171b8b187b195b574b754915454717140) = box26356_13_gram39_run0 :=
  box26356_13_gram39_run0_eq

def box26356_13_gram39 : Tree 12 := .close 16 0xb781b74171b8b187b195b5745471b74171b8b187b195b574b754915454717140
private theorem box26356_13_gram39_checked : box26356_13_gram39.checkToFrom row26356Orientation.signs (fun _ => false) box26356_13_gram38_left = true :=
  Tree.checkToFrom_close_eq box26356_13_gram39_run (by decide +kernel)

private def box26356_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_13_gram38_right.bind (run row26356Orientation.signs 9 0x71b8b795b1957594b574b754915454717140))).map Grid.toRows)
private def box26356_13_gram40_run0 : Option (Grid 12) := box26356_13_gram40_run0Rows.map Grid.ofRows
private theorem box26356_13_gram40_run0_eq : (box26356_13_gram38_right.bind (run row26356Orientation.signs 9 0x71b8b795b1957594b574b754915454717140)) = box26356_13_gram40_run0 := by decide +kernel

private theorem box26356_13_gram40_run : box26356_13_gram38_right.bind (run row26356Orientation.signs 9 0x71b8b795b1957594b574b754915454717140) = box26356_13_gram40_run0 :=
  box26356_13_gram40_run0_eq

def box26356_13_gram40 : Tree 12 := .close 9 0x71b8b795b1957594b574b754915454717140
private theorem box26356_13_gram40_checked : box26356_13_gram40.checkToFrom row26356Orientation.signs (fun _ => false) box26356_13_gram38_right = true :=
  Tree.checkToFrom_close_eq box26356_13_gram40_run (by decide +kernel)

def box26356_13_gram38 : Tree 12 := .split 4 0xb574547171307340 4 7 (-98162346027133) box26356_13_gram39 box26356_13_gram40
private theorem box26356_13_gram38_checked : box26356_13_gram38.checkToFrom row26356Orientation.signs (fun _ => false) box26356_13_gram37_left = true :=
  Tree.checkToFrom_split_eq box26356_13_gram38_run box26356_13_gram38_left_eq box26356_13_gram38_right_eq box26356_13_gram39_checked box26356_13_gram40_checked

private def box26356_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_13_gram37_right.bind (run row26356Orientation.signs 3 0x713073407320))).map Grid.toRows)
private def box26356_13_gram41_run0 : Option (Grid 12) := box26356_13_gram41_run0Rows.map Grid.ofRows
private theorem box26356_13_gram41_run0_eq : (box26356_13_gram37_right.bind (run row26356Orientation.signs 3 0x713073407320)) = box26356_13_gram41_run0 := by decide +kernel

private theorem box26356_13_gram41_run : box26356_13_gram37_right.bind (run row26356Orientation.signs 3 0x713073407320) = box26356_13_gram41_run0 :=
  box26356_13_gram41_run0_eq

private def box26356_13_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_13_gram41_run0 0 0 4 7 (-98162346027133) false).map Grid.toRows)
private def box26356_13_gram41_left : Option (Grid 12) := box26356_13_gram41_leftRows.map Grid.ofRows
private theorem box26356_13_gram41_left_eq : splitChild? row26356Orientation.signs box26356_13_gram41_run0 0 0 4 7 (-98162346027133) false = box26356_13_gram41_left := by decide +kernel

private def box26356_13_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_13_gram41_run0 0 0 4 7 (-98162346027133) true).map Grid.toRows)
private def box26356_13_gram41_right : Option (Grid 12) := box26356_13_gram41_rightRows.map Grid.ofRows
private theorem box26356_13_gram41_right_eq : splitChild? row26356Orientation.signs box26356_13_gram41_run0 0 0 4 7 (-98162346027133) true = box26356_13_gram41_right := by decide +kernel

private def box26356_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_13_gram41_left.bind (run row26356Orientation.signs 4 0x85415497b7848471))).map Grid.toRows)
private def box26356_13_gram42_run0 : Option (Grid 12) := box26356_13_gram42_run0Rows.map Grid.ofRows
private theorem box26356_13_gram42_run0_eq : (box26356_13_gram41_left.bind (run row26356Orientation.signs 4 0x85415497b7848471)) = box26356_13_gram42_run0 := by decide +kernel

private theorem box26356_13_gram42_run : box26356_13_gram41_left.bind (run row26356Orientation.signs 4 0x85415497b7848471) = box26356_13_gram42_run0 :=
  box26356_13_gram42_run0_eq

private def box26356_13_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_13_gram42_run0 0 0 0 7 (197630129977245) false).map Grid.toRows)
private def box26356_13_gram42_left : Option (Grid 12) := box26356_13_gram42_leftRows.map Grid.ofRows
private theorem box26356_13_gram42_left_eq : splitChild? row26356Orientation.signs box26356_13_gram42_run0 0 0 0 7 (197630129977245) false = box26356_13_gram42_left := by decide +kernel

private def box26356_13_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_13_gram42_run0 0 0 0 7 (197630129977245) true).map Grid.toRows)
private def box26356_13_gram42_right : Option (Grid 12) := box26356_13_gram42_rightRows.map Grid.ofRows
private theorem box26356_13_gram42_right_eq : splitChild? row26356Orientation.signs box26356_13_gram42_run0 0 0 0 7 (197630129977245) true = box26356_13_gram42_right := by decide +kernel

private def box26356_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_13_gram42_left.bind (run row26356Orientation.signs 32 0x721071b8b195b574b754b7835471b34173b871b8b187b195b7545471b34171b8b587b7548571547171b8b187b195b754547171b8b587b19585b9b587987585b998759841914085b9987590749841904185b99875b5749174b754915485715471734071407130))).map Grid.toRows)
private def box26356_13_gram43_run0 : Option (Grid 12) := box26356_13_gram43_run0Rows.map Grid.ofRows
private theorem box26356_13_gram43_run0_eq : (box26356_13_gram42_left.bind (run row26356Orientation.signs 32 0x721071b8b195b574b754b7835471b34173b871b8b187b195b7545471b34171b8b587b7548571547171b8b187b195b754547171b8b587b19585b9b587987585b998759841914085b9987590749841904185b99875b5749174b754915485715471734071407130)) = box26356_13_gram43_run0 := by decide +kernel

private def box26356_13_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_13_gram43_run0.bind (run row26356Orientation.signs 19 0x721071b8b195b574b754b7835471b34173b871b8b187b195b7545471b34171b8b587b7548571))).map Grid.toRows)
private def box26356_13_gram43_run32 : Option (Grid 12) := box26356_13_gram43_run32Rows.map Grid.ofRows
private theorem box26356_13_gram43_run32_eq : (box26356_13_gram43_run0.bind (run row26356Orientation.signs 19 0x721071b8b195b574b754b7835471b34173b871b8b187b195b7545471b34171b8b587b7548571)) = box26356_13_gram43_run32 := by decide +kernel

private theorem box26356_13_gram43_run : box26356_13_gram42_left.bind (run row26356Orientation.signs 51 0x721071b8b195b574b754b7835471b34173b871b8b187b195b7545471b34171b8b587b7548571547171b8b187b195b754547171b8b587b19585b9b587987585b998759841914085b9987590749841904185b99875b5749174b754915485715471734071407130) = box26356_13_gram43_run32 :=
  run_from_eq row26356Orientation.signs 32 19 0x721071b8b195b574b754b7835471b34173b871b8b187b195b7545471b34171b8b587b7548571547171b8b187b195b754547171b8b587b19585b9b587987585b998759841914085b9987590749841904185b99875b5749174b754915485715471734071407130 box26356_13_gram43_run0_eq (box26356_13_gram43_run32_eq)

def box26356_13_gram43 : Tree 12 := .close 51 0x721071b8b195b574b754b7835471b34173b871b8b187b195b7545471b34171b8b587b7548571547171b8b187b195b754547171b8b587b19585b9b587987585b998759841914085b9987590749841904185b99875b5749174b754915485715471734071407130
private theorem box26356_13_gram43_checked : box26356_13_gram43.checkToFrom row26356Orientation.signs (fun _ => false) box26356_13_gram42_left = true :=
  Tree.checkToFrom_close_eq box26356_13_gram43_run (by decide +kernel)

private def box26356_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_13_gram42_right.bind (run row26356Orientation.signs 27 0xb587b187b19585b9b587987585b99875916485b998759674762085b998759874b5746072857184715471713076206072764073407320))).map Grid.toRows)
private def box26356_13_gram44_run0 : Option (Grid 12) := box26356_13_gram44_run0Rows.map Grid.ofRows
private theorem box26356_13_gram44_run0_eq : (box26356_13_gram42_right.bind (run row26356Orientation.signs 27 0xb587b187b19585b9b587987585b99875916485b998759674762085b998759874b5746072857184715471713076206072764073407320)) = box26356_13_gram44_run0 := by decide +kernel

private theorem box26356_13_gram44_run : box26356_13_gram42_right.bind (run row26356Orientation.signs 27 0xb587b187b19585b9b587987585b99875916485b998759674762085b998759874b5746072857184715471713076206072764073407320) = box26356_13_gram44_run0 :=
  box26356_13_gram44_run0_eq

private def box26356_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_13_gram44_run0 0 0 4 7 (-109242110007977) false).map Grid.toRows)
private def box26356_13_gram44_left : Option (Grid 12) := box26356_13_gram44_leftRows.map Grid.ofRows
private theorem box26356_13_gram44_left_eq : splitChild? row26356Orientation.signs box26356_13_gram44_run0 0 0 4 7 (-109242110007977) false = box26356_13_gram44_left := by decide +kernel

private def box26356_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_13_gram44_run0 0 0 4 7 (-109242110007977) true).map Grid.toRows)
private def box26356_13_gram44_right : Option (Grid 12) := box26356_13_gram44_rightRows.map Grid.ofRows
private theorem box26356_13_gram44_right_eq : splitChild? row26356Orientation.signs box26356_13_gram44_run0 0 0 4 7 (-109242110007977) true = box26356_13_gram44_right := by decide +kernel

private def box26356_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_13_gram44_left.bind (run row26356Orientation.signs 9 0xb781b74171b8b195b784b184917484717140))).map Grid.toRows)
private def box26356_13_gram45_run0 : Option (Grid 12) := box26356_13_gram45_run0Rows.map Grid.ofRows
private theorem box26356_13_gram45_run0_eq : (box26356_13_gram44_left.bind (run row26356Orientation.signs 9 0xb781b74171b8b195b784b184917484717140)) = box26356_13_gram45_run0 := by decide +kernel

private theorem box26356_13_gram45_run : box26356_13_gram44_left.bind (run row26356Orientation.signs 9 0xb781b74171b8b195b784b184917484717140) = box26356_13_gram45_run0 :=
  box26356_13_gram45_run0_eq

def box26356_13_gram45 : Tree 12 := .close 9 0xb781b74171b8b195b784b184917484717140
private theorem box26356_13_gram45_checked : box26356_13_gram45.checkToFrom row26356Orientation.signs (fun _ => false) box26356_13_gram44_left = true :=
  Tree.checkToFrom_close_eq box26356_13_gram45_run (by decide +kernel)

private def box26356_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_13_gram44_right.bind (run row26356Orientation.signs 7 0x71b8b195b5749174b75454717140))).map Grid.toRows)
private def box26356_13_gram46_run0 : Option (Grid 12) := box26356_13_gram46_run0Rows.map Grid.ofRows
private theorem box26356_13_gram46_run0_eq : (box26356_13_gram44_right.bind (run row26356Orientation.signs 7 0x71b8b195b5749174b75454717140)) = box26356_13_gram46_run0 := by decide +kernel

private theorem box26356_13_gram46_run : box26356_13_gram44_right.bind (run row26356Orientation.signs 7 0x71b8b195b5749174b75454717140) = box26356_13_gram46_run0 :=
  box26356_13_gram46_run0_eq

def box26356_13_gram46 : Tree 12 := .close 7 0x71b8b195b5749174b75454717140
private theorem box26356_13_gram46_checked : box26356_13_gram46.checkToFrom row26356Orientation.signs (fun _ => false) box26356_13_gram44_right = true :=
  Tree.checkToFrom_close_eq box26356_13_gram46_run (by decide +kernel)

def box26356_13_gram44 : Tree 12 := .split 27 0xb587b187b19585b9b587987585b99875916485b998759674762085b998759874b5746072857184715471713076206072764073407320 4 7 (-109242110007977) box26356_13_gram45 box26356_13_gram46
private theorem box26356_13_gram44_checked : box26356_13_gram44.checkToFrom row26356Orientation.signs (fun _ => false) box26356_13_gram42_right = true :=
  Tree.checkToFrom_split_eq box26356_13_gram44_run box26356_13_gram44_left_eq box26356_13_gram44_right_eq box26356_13_gram45_checked box26356_13_gram46_checked

def box26356_13_gram42 : Tree 12 := .split 4 0x85415497b7848471 0 7 (197630129977245) box26356_13_gram43 box26356_13_gram44
private theorem box26356_13_gram42_checked : box26356_13_gram42.checkToFrom row26356Orientation.signs (fun _ => false) box26356_13_gram41_left = true :=
  Tree.checkToFrom_split_eq box26356_13_gram42_run box26356_13_gram42_left_eq box26356_13_gram42_right_eq box26356_13_gram43_checked box26356_13_gram44_checked

private def box26356_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_13_gram41_right.bind (run row26356Orientation.signs 19 0x73b8b395b574b754b783b341534173b85497b387b187b395b195b574b7549154547173407140))).map Grid.toRows)
private def box26356_13_gram47_run0 : Option (Grid 12) := box26356_13_gram47_run0Rows.map Grid.ofRows
private theorem box26356_13_gram47_run0_eq : (box26356_13_gram41_right.bind (run row26356Orientation.signs 19 0x73b8b395b574b754b783b341534173b85497b387b187b395b195b574b7549154547173407140)) = box26356_13_gram47_run0 := by decide +kernel

private theorem box26356_13_gram47_run : box26356_13_gram41_right.bind (run row26356Orientation.signs 19 0x73b8b395b574b754b783b341534173b85497b387b187b395b195b574b7549154547173407140) = box26356_13_gram47_run0 :=
  box26356_13_gram47_run0_eq

def box26356_13_gram47 : Tree 12 := .close 19 0x73b8b395b574b754b783b341534173b85497b387b187b395b195b574b7549154547173407140
private theorem box26356_13_gram47_checked : box26356_13_gram47.checkToFrom row26356Orientation.signs (fun _ => false) box26356_13_gram41_right = true :=
  Tree.checkToFrom_close_eq box26356_13_gram47_run (by decide +kernel)

def box26356_13_gram41 : Tree 12 := .split 3 0x713073407320 4 7 (-98162346027133) box26356_13_gram42 box26356_13_gram47
private theorem box26356_13_gram41_checked : box26356_13_gram41.checkToFrom row26356Orientation.signs (fun _ => false) box26356_13_gram37_right = true :=
  Tree.checkToFrom_split_eq box26356_13_gram41_run box26356_13_gram41_left_eq box26356_13_gram41_right_eq box26356_13_gram42_checked box26356_13_gram47_checked

def box26356_13_gram37 : Tree 12 := .split 0 0x0 0 7 (186300274118917) box26356_13_gram38 box26356_13_gram41
private theorem box26356_13_gram37_checked : box26356_13_gram37.checkToFrom row26356Orientation.signs (fun _ => false) box26356_13_gram36_left = true :=
  Tree.checkToFrom_split_eq box26356_13_gram37_run box26356_13_gram37_left_eq box26356_13_gram37_right_eq box26356_13_gram38_checked box26356_13_gram41_checked

private def box26356_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_13_gram36_right.bind (run row26356Orientation.signs 9 0x507450415470745075405410507450415497))).map Grid.toRows)
private def box26356_13_gram48_run0 : Option (Grid 12) := box26356_13_gram48_run0Rows.map Grid.ofRows
private theorem box26356_13_gram48_run0_eq : (box26356_13_gram36_right.bind (run row26356Orientation.signs 9 0x507450415470745075405410507450415497)) = box26356_13_gram48_run0 := by decide +kernel

private theorem box26356_13_gram48_run : box26356_13_gram36_right.bind (run row26356Orientation.signs 9 0x507450415470745075405410507450415497) = box26356_13_gram48_run0 :=
  box26356_13_gram48_run0_eq

def box26356_13_gram48 : Tree 12 := .close 9 0x507450415470745075405410507450415497
private theorem box26356_13_gram48_checked : box26356_13_gram48.checkToFrom row26356Orientation.signs (fun _ => false) box26356_13_gram36_right = true :=
  Tree.checkToFrom_close_eq box26356_13_gram48_run (by decide +kernel)

def box26356_13_gram36 : Tree 12 := .split 1 0x7320 4 7 (-76002818065445) box26356_13_gram37 box26356_13_gram48
private theorem box26356_13_gram36_checked : box26356_13_gram36.checkToFrom row26356Orientation.signs (fun _ => false) box26356_13_gram32_right = true :=
  Tree.checkToFrom_split_eq box26356_13_gram36_run box26356_13_gram36_left_eq box26356_13_gram36_right_eq box26356_13_gram37_checked box26356_13_gram48_checked

def box26356_13_gram32 : Tree 12 := .split 0 0x0 0 7 (163640562402261) box26356_13_gram33 box26356_13_gram36
private theorem box26356_13_gram32_checked : box26356_13_gram32.checkToFrom row26356Orientation.signs (fun _ => false) box26356_13_gram8_right = true :=
  Tree.checkToFrom_split_eq box26356_13_gram32_run box26356_13_gram32_left_eq box26356_13_gram32_right_eq box26356_13_gram33_checked box26356_13_gram36_checked

def box26356_13_gram8 : Tree 12 := .split 0 0x0 4 7 (-120321873988821) box26356_13_gram9 box26356_13_gram32
private theorem box26356_13_gram8_checked : box26356_13_gram8.checkToFrom row26356Orientation.signs (fun _ => false) box26356_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box26356_13_gram8_run box26356_13_gram8_left_eq box26356_13_gram8_right_eq box26356_13_gram9_checked box26356_13_gram32_checked

def box26356_13_gram0 : Tree 12 := .split 8 0x549350938643b0439043546152618531 0 7 (118321138968950) box26356_13_gram1 box26356_13_gram8
private theorem box26356_13_gram0_checked : box26356_13_gram0.checkToFrom row26356Orientation.signs (fun _ => false) box26356_13_start = true :=
  Tree.checkToFrom_split_eq box26356_13_gram0_run box26356_13_gram0_left_eq box26356_13_gram0_right_eq box26356_13_gram1_checked box26356_13_gram8_checked

def box26356_13 : CoherenceTree 12 := .box box26356_13_gram0

theorem box26356_13_checked : box26356_13.withAngles row26356Pattern row26356Orientation.signs row26356Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26356Pattern) (s := row26356Orientation.signs) (cuts := row26356Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box26356_13_gram0)
    box26356_13_start_eq box26356_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
