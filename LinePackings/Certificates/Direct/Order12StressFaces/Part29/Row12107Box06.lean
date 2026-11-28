module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12107Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12107Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12107 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12107_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12107Pattern row12107Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box12107_6_start : Option (Grid 12) := box12107_6_startRows.map Grid.ofRows
private theorem box12107_6_start_eq : (some (angleStart row12107Pattern row12107Cuts (206004498580110, 206373934487043))) = box12107_6_start := by decide +kernel

private def box12107_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_6_start.bind (run row12107Orientation.signs 24 0xb29621303210b3a721303210a3b7b3a792b6b29621303210a3b7b3a792b6b2964391213092b6b29682b561949174b083))).map Grid.toRows)
private def box12107_6_gram0_run0 : Option (Grid 12) := box12107_6_gram0_run0Rows.map Grid.ofRows
private theorem box12107_6_gram0_run0_eq : (box12107_6_start.bind (run row12107Orientation.signs 24 0xb29621303210b3a721303210a3b7b3a792b6b29621303210a3b7b3a792b6b2964391213092b6b29682b561949174b083)) = box12107_6_gram0_run0 := by decide +kernel

private theorem box12107_6_gram0_run : box12107_6_start.bind (run row12107Orientation.signs 24 0xb29621303210b3a721303210a3b7b3a792b6b29621303210a3b7b3a792b6b2964391213092b6b29682b561949174b083) = box12107_6_gram0_run0 :=
  box12107_6_gram0_run0_eq

private def box12107_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_6_gram0_run0 0 0 4 8 (118978862126697) false).map Grid.toRows)
private def box12107_6_gram0_left : Option (Grid 12) := box12107_6_gram0_leftRows.map Grid.ofRows
private theorem box12107_6_gram0_left_eq : splitChild? row12107Orientation.signs box12107_6_gram0_run0 0 0 4 8 (118978862126697) false = box12107_6_gram0_left := by decide +kernel

private def box12107_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_6_gram0_run0 0 0 4 8 (118978862126697) true).map Grid.toRows)
private def box12107_6_gram0_right : Option (Grid 12) := box12107_6_gram0_rightRows.map Grid.ofRows
private theorem box12107_6_gram0_right_eq : splitChild? row12107Orientation.signs box12107_6_gram0_run0 0 0 4 8 (118978862126697) true = box12107_6_gram0_right := by decide +kernel

private def box12107_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_6_gram0_left.bind (run row12107Orientation.signs 15 0x4031b480431040314310b084403172304310849170814031431081944031))).map Grid.toRows)
private def box12107_6_gram1_run0 : Option (Grid 12) := box12107_6_gram1_run0Rows.map Grid.ofRows
private theorem box12107_6_gram1_run0_eq : (box12107_6_gram0_left.bind (run row12107Orientation.signs 15 0x4031b480431040314310b084403172304310849170814031431081944031)) = box12107_6_gram1_run0 := by decide +kernel

private theorem box12107_6_gram1_run : box12107_6_gram0_left.bind (run row12107Orientation.signs 15 0x4031b480431040314310b084403172304310849170814031431081944031) = box12107_6_gram1_run0 :=
  box12107_6_gram1_run0_eq

private def box12107_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_6_gram1_run0 0 0 4 11 (-133997783746506) false).map Grid.toRows)
private def box12107_6_gram1_left : Option (Grid 12) := box12107_6_gram1_leftRows.map Grid.ofRows
private theorem box12107_6_gram1_left_eq : splitChild? row12107Orientation.signs box12107_6_gram1_run0 0 0 4 11 (-133997783746506) false = box12107_6_gram1_left := by decide +kernel

private def box12107_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_6_gram1_run0 0 0 4 11 (-133997783746506) true).map Grid.toRows)
private def box12107_6_gram1_right : Option (Grid 12) := box12107_6_gram1_rightRows.map Grid.ofRows
private theorem box12107_6_gram1_right_eq : splitChild? row12107Orientation.signs box12107_6_gram1_run0 0 0 4 11 (-133997783746506) true = box12107_6_gram1_right := by decide +kernel

private def box12107_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_6_gram1_left.bind (run row12107Orientation.signs 4 0x84918194917474ba))).map Grid.toRows)
private def box12107_6_gram2_run0 : Option (Grid 12) := box12107_6_gram2_run0Rows.map Grid.ofRows
private theorem box12107_6_gram2_run0_eq : (box12107_6_gram1_left.bind (run row12107Orientation.signs 4 0x84918194917474ba)) = box12107_6_gram2_run0 := by decide +kernel

private theorem box12107_6_gram2_run : box12107_6_gram1_left.bind (run row12107Orientation.signs 4 0x84918194917474ba) = box12107_6_gram2_run0 :=
  box12107_6_gram2_run0_eq

private def box12107_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_6_gram2_run0 0 0 4 8 (77862621548615) false).map Grid.toRows)
private def box12107_6_gram2_left : Option (Grid 12) := box12107_6_gram2_leftRows.map Grid.ofRows
private theorem box12107_6_gram2_left_eq : splitChild? row12107Orientation.signs box12107_6_gram2_run0 0 0 4 8 (77862621548615) false = box12107_6_gram2_left := by decide +kernel

private def box12107_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_6_gram2_run0 0 0 4 8 (77862621548615) true).map Grid.toRows)
private def box12107_6_gram2_right : Option (Grid 12) := box12107_6_gram2_rightRows.map Grid.ofRows
private theorem box12107_6_gram2_right_eq : splitChild? row12107Orientation.signs box12107_6_gram2_run0 0 0 4 8 (77862621548615) true = box12107_6_gram2_right := by decide +kernel

private def box12107_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_6_gram2_left.bind (run row12107Orientation.signs 24 0xb196b18491849174748387918491439193818741b1806120431021b861988694b19481947194b1849184608440818640))).map Grid.toRows)
private def box12107_6_gram3_run0 : Option (Grid 12) := box12107_6_gram3_run0Rows.map Grid.ofRows
private theorem box12107_6_gram3_run0_eq : (box12107_6_gram2_left.bind (run row12107Orientation.signs 24 0xb196b18491849174748387918491439193818741b1806120431021b861988694b19481947194b1849184608440818640)) = box12107_6_gram3_run0 := by decide +kernel

private theorem box12107_6_gram3_run : box12107_6_gram2_left.bind (run row12107Orientation.signs 24 0xb196b18491849174748387918491439193818741b1806120431021b861988694b19481947194b1849184608440818640) = box12107_6_gram3_run0 :=
  box12107_6_gram3_run0_eq

def box12107_6_gram3 : Tree 12 := .close 24 0xb196b18491849174748387918491439193818741b1806120431021b861988694b19481947194b1849184608440818640
private theorem box12107_6_gram3_checked : box12107_6_gram3.checkToFrom row12107Orientation.signs (fun _ => false) box12107_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box12107_6_gram3_run (by decide +kernel)

private def box12107_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_6_gram2_right.bind (run row12107Orientation.signs 1 0x6084))).map Grid.toRows)
private def box12107_6_gram4_run0 : Option (Grid 12) := box12107_6_gram4_run0Rows.map Grid.ofRows
private theorem box12107_6_gram4_run0_eq : (box12107_6_gram2_right.bind (run row12107Orientation.signs 1 0x6084)) = box12107_6_gram4_run0 := by decide +kernel

private theorem box12107_6_gram4_run : box12107_6_gram2_right.bind (run row12107Orientation.signs 1 0x6084) = box12107_6_gram4_run0 :=
  box12107_6_gram4_run0_eq

private def box12107_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_6_gram4_run0 0 0 4 11 (-170185859116775) false).map Grid.toRows)
private def box12107_6_gram4_left : Option (Grid 12) := box12107_6_gram4_leftRows.map Grid.ofRows
private theorem box12107_6_gram4_left_eq : splitChild? row12107Orientation.signs box12107_6_gram4_run0 0 0 4 11 (-170185859116775) false = box12107_6_gram4_left := by decide +kernel

private def box12107_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_6_gram4_run0 0 0 4 11 (-170185859116775) true).map Grid.toRows)
private def box12107_6_gram4_right : Option (Grid 12) := box12107_6_gram4_rightRows.map Grid.ofRows
private theorem box12107_6_gram4_right_eq : splitChild? row12107Orientation.signs box12107_6_gram4_run0 0 0 4 11 (-170185859116775) true = box12107_6_gram4_right := by decide +kernel

private def box12107_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_6_gram4_left.bind (run row12107Orientation.signs 11 0x4031612061a44391a19786949174a96474ba64b9a9b4))).map Grid.toRows)
private def box12107_6_gram5_run0 : Option (Grid 12) := box12107_6_gram5_run0Rows.map Grid.ofRows
private theorem box12107_6_gram5_run0_eq : (box12107_6_gram4_left.bind (run row12107Orientation.signs 11 0x4031612061a44391a19786949174a96474ba64b9a9b4)) = box12107_6_gram5_run0 := by decide +kernel

private theorem box12107_6_gram5_run : box12107_6_gram4_left.bind (run row12107Orientation.signs 11 0x4031612061a44391a19786949174a96474ba64b9a9b4) = box12107_6_gram5_run0 :=
  box12107_6_gram5_run0_eq

private def box12107_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_6_gram5_run0 0 0 4 8 (98420741837656) false).map Grid.toRows)
private def box12107_6_gram5_left : Option (Grid 12) := box12107_6_gram5_leftRows.map Grid.ofRows
private theorem box12107_6_gram5_left_eq : splitChild? row12107Orientation.signs box12107_6_gram5_run0 0 0 4 8 (98420741837656) false = box12107_6_gram5_left := by decide +kernel

private def box12107_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_6_gram5_run0 0 0 4 8 (98420741837656) true).map Grid.toRows)
private def box12107_6_gram5_right : Option (Grid 12) := box12107_6_gram5_rightRows.map Grid.ofRows
private theorem box12107_6_gram5_right_eq : splitChild? row12107Orientation.signs box12107_6_gram5_run0 0 0 4 8 (98420741837656) true = box12107_6_gram5_right := by decide +kernel

private def box12107_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_6_gram5_left.bind (run row12107Orientation.signs 18 0x92b6b296b28592b182b19271216072306130631081946384b18470846084403186404310))).map Grid.toRows)
private def box12107_6_gram6_run0 : Option (Grid 12) := box12107_6_gram6_run0Rows.map Grid.ofRows
private theorem box12107_6_gram6_run0_eq : (box12107_6_gram5_left.bind (run row12107Orientation.signs 18 0x92b6b296b28592b182b19271216072306130631081946384b18470846084403186404310)) = box12107_6_gram6_run0 := by decide +kernel

private theorem box12107_6_gram6_run : box12107_6_gram5_left.bind (run row12107Orientation.signs 18 0x92b6b296b28592b182b19271216072306130631081946384b18470846084403186404310) = box12107_6_gram6_run0 :=
  box12107_6_gram6_run0_eq

def box12107_6_gram6 : Tree 12 := .close 18 0x92b6b296b28592b182b19271216072306130631081946384b18470846084403186404310
private theorem box12107_6_gram6_checked : box12107_6_gram6.checkToFrom row12107Orientation.signs (fun _ => false) box12107_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box12107_6_gram6_run (by decide +kernel)

private def box12107_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_6_gram5_right.bind (run row12107Orientation.signs 11 0x612021b9b29692712160613063106384b18460848640))).map Grid.toRows)
private def box12107_6_gram7_run0 : Option (Grid 12) := box12107_6_gram7_run0Rows.map Grid.ofRows
private theorem box12107_6_gram7_run0_eq : (box12107_6_gram5_right.bind (run row12107Orientation.signs 11 0x612021b9b29692712160613063106384b18460848640)) = box12107_6_gram7_run0 := by decide +kernel

private theorem box12107_6_gram7_run : box12107_6_gram5_right.bind (run row12107Orientation.signs 11 0x612021b9b29692712160613063106384b18460848640) = box12107_6_gram7_run0 :=
  box12107_6_gram7_run0_eq

def box12107_6_gram7 : Tree 12 := .close 11 0x612021b9b29692712160613063106384b18460848640
private theorem box12107_6_gram7_checked : box12107_6_gram7.checkToFrom row12107Orientation.signs (fun _ => false) box12107_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box12107_6_gram7_run (by decide +kernel)

def box12107_6_gram5 : Tree 12 := .split 11 0x4031612061a44391a19786949174a96474ba64b9a9b4 4 8 (98420741837656) box12107_6_gram6 box12107_6_gram7
private theorem box12107_6_gram5_checked : box12107_6_gram5.checkToFrom row12107Orientation.signs (fun _ => false) box12107_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box12107_6_gram5_run box12107_6_gram5_left_eq box12107_6_gram5_right_eq box12107_6_gram6_checked box12107_6_gram7_checked

private def box12107_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_6_gram4_right.bind (run row12107Orientation.signs 10 0x612061b921b992b69174b180b23074bab184b084))).map Grid.toRows)
private def box12107_6_gram8_run0 : Option (Grid 12) := box12107_6_gram8_run0Rows.map Grid.ofRows
private theorem box12107_6_gram8_run0_eq : (box12107_6_gram4_right.bind (run row12107Orientation.signs 10 0x612061b921b992b69174b180b23074bab184b084)) = box12107_6_gram8_run0 := by decide +kernel

private theorem box12107_6_gram8_run : box12107_6_gram4_right.bind (run row12107Orientation.signs 10 0x612061b921b992b69174b180b23074bab184b084) = box12107_6_gram8_run0 :=
  box12107_6_gram8_run0_eq

def box12107_6_gram8 : Tree 12 := .close 10 0x612061b921b992b69174b180b23074bab184b084
private theorem box12107_6_gram8_checked : box12107_6_gram8.checkToFrom row12107Orientation.signs (fun _ => false) box12107_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box12107_6_gram8_run (by decide +kernel)

def box12107_6_gram4 : Tree 12 := .split 1 0x6084 4 11 (-170185859116775) box12107_6_gram5 box12107_6_gram8
private theorem box12107_6_gram4_checked : box12107_6_gram4.checkToFrom row12107Orientation.signs (fun _ => false) box12107_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box12107_6_gram4_run box12107_6_gram4_left_eq box12107_6_gram4_right_eq box12107_6_gram5_checked box12107_6_gram8_checked

def box12107_6_gram2 : Tree 12 := .split 4 0x84918194917474ba 4 8 (77862621548615) box12107_6_gram3 box12107_6_gram4
private theorem box12107_6_gram2_checked : box12107_6_gram2.checkToFrom row12107Orientation.signs (fun _ => false) box12107_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box12107_6_gram2_run box12107_6_gram2_left_eq box12107_6_gram2_right_eq box12107_6_gram3_checked box12107_6_gram4_checked

private def box12107_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_6_gram1_right.bind (run row12107Orientation.signs 14 0x312021b992b6b296b1849174927172b0b180b230b130b32074bab084))).map Grid.toRows)
private def box12107_6_gram9_run0 : Option (Grid 12) := box12107_6_gram9_run0Rows.map Grid.ofRows
private theorem box12107_6_gram9_run0_eq : (box12107_6_gram1_right.bind (run row12107Orientation.signs 14 0x312021b992b6b296b1849174927172b0b180b230b130b32074bab084)) = box12107_6_gram9_run0 := by decide +kernel

private theorem box12107_6_gram9_run : box12107_6_gram1_right.bind (run row12107Orientation.signs 14 0x312021b992b6b296b1849174927172b0b180b230b130b32074bab084) = box12107_6_gram9_run0 :=
  box12107_6_gram9_run0_eq

def box12107_6_gram9 : Tree 12 := .close 14 0x312021b992b6b296b1849174927172b0b180b230b130b32074bab084
private theorem box12107_6_gram9_checked : box12107_6_gram9.checkToFrom row12107Orientation.signs (fun _ => false) box12107_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box12107_6_gram9_run (by decide +kernel)

def box12107_6_gram1 : Tree 12 := .split 15 0x4031b480431040314310b084403172304310849170814031431081944031 4 11 (-133997783746506) box12107_6_gram2 box12107_6_gram9
private theorem box12107_6_gram1_checked : box12107_6_gram1.checkToFrom row12107Orientation.signs (fun _ => false) box12107_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box12107_6_gram1_run box12107_6_gram1_left_eq box12107_6_gram1_right_eq box12107_6_gram2_checked box12107_6_gram9_checked

private def box12107_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_6_gram0_right.bind (run row12107Orientation.signs 5 0x431040314310b4a84031))).map Grid.toRows)
private def box12107_6_gram10_run0 : Option (Grid 12) := box12107_6_gram10_run0Rows.map Grid.ofRows
private theorem box12107_6_gram10_run0_eq : (box12107_6_gram0_right.bind (run row12107Orientation.signs 5 0x431040314310b4a84031)) = box12107_6_gram10_run0 := by decide +kernel

private theorem box12107_6_gram10_run : box12107_6_gram0_right.bind (run row12107Orientation.signs 5 0x431040314310b4a84031) = box12107_6_gram10_run0 :=
  box12107_6_gram10_run0_eq

private def box12107_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_6_gram10_run0 0 0 4 11 (-140883714282315) false).map Grid.toRows)
private def box12107_6_gram10_left : Option (Grid 12) := box12107_6_gram10_leftRows.map Grid.ofRows
private theorem box12107_6_gram10_left_eq : splitChild? row12107Orientation.signs box12107_6_gram10_run0 0 0 4 11 (-140883714282315) false = box12107_6_gram10_left := by decide +kernel

private def box12107_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_6_gram10_run0 0 0 4 11 (-140883714282315) true).map Grid.toRows)
private def box12107_6_gram10_right : Option (Grid 12) := box12107_6_gram10_rightRows.map Grid.ofRows
private theorem box12107_6_gram10_right_eq : splitChild? row12107Orientation.signs box12107_6_gram10_run0 0 0 4 11 (-140883714282315) true = box12107_6_gram10_right := by decide +kernel

private def box12107_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_6_gram10_left.bind (run row12107Orientation.signs 5 0x43914296917474ba64b9))).map Grid.toRows)
private def box12107_6_gram11_run0 : Option (Grid 12) := box12107_6_gram11_run0Rows.map Grid.ofRows
private theorem box12107_6_gram11_run0_eq : (box12107_6_gram10_left.bind (run row12107Orientation.signs 5 0x43914296917474ba64b9)) = box12107_6_gram11_run0 := by decide +kernel

private theorem box12107_6_gram11_run : box12107_6_gram10_left.bind (run row12107Orientation.signs 5 0x43914296917474ba64b9) = box12107_6_gram11_run0 :=
  box12107_6_gram11_run0_eq

private def box12107_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_6_gram11_run0 0 0 4 8 (162676398306870) false).map Grid.toRows)
private def box12107_6_gram11_left : Option (Grid 12) := box12107_6_gram11_leftRows.map Grid.ofRows
private theorem box12107_6_gram11_left_eq : splitChild? row12107Orientation.signs box12107_6_gram11_run0 0 0 4 8 (162676398306870) false = box12107_6_gram11_left := by decide +kernel

private def box12107_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_6_gram11_run0 0 0 4 8 (162676398306870) true).map Grid.toRows)
private def box12107_6_gram11_right : Option (Grid 12) := box12107_6_gram11_rightRows.map Grid.ofRows
private theorem box12107_6_gram11_right_eq : splitChild? row12107Orientation.signs box12107_6_gram11_run0 0 0 4 8 (162676398306870) true = box12107_6_gram11_right := by decide +kernel

private def box12107_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_6_gram11_left.bind (run row12107Orientation.signs 2 0x43104031))).map Grid.toRows)
private def box12107_6_gram12_run0 : Option (Grid 12) := box12107_6_gram12_run0Rows.map Grid.ofRows
private theorem box12107_6_gram12_run0_eq : (box12107_6_gram11_left.bind (run row12107Orientation.signs 2 0x43104031)) = box12107_6_gram12_run0 := by decide +kernel

private theorem box12107_6_gram12_run : box12107_6_gram11_left.bind (run row12107Orientation.signs 2 0x43104031) = box12107_6_gram12_run0 :=
  box12107_6_gram12_run0_eq

private def box12107_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_6_gram12_run0 0 0 4 11 (-173628824384679) false).map Grid.toRows)
private def box12107_6_gram12_left : Option (Grid 12) := box12107_6_gram12_leftRows.map Grid.ofRows
private theorem box12107_6_gram12_left_eq : splitChild? row12107Orientation.signs box12107_6_gram12_run0 0 0 4 11 (-173628824384679) false = box12107_6_gram12_left := by decide +kernel

private def box12107_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_6_gram12_run0 0 0 4 11 (-173628824384679) true).map Grid.toRows)
private def box12107_6_gram12_right : Option (Grid 12) := box12107_6_gram12_rightRows.map Grid.ofRows
private theorem box12107_6_gram12_right_eq : splitChild? row12107Orientation.signs box12107_6_gram12_run0 0 0 4 11 (-173628824384679) true = box12107_6_gram12_right := by decide +kernel

private def box12107_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_6_gram12_left.bind (run row12107Orientation.signs 12 0x4391a041a197b1a461a46084a174917474ba64b9a197a9b4))).map Grid.toRows)
private def box12107_6_gram13_run0 : Option (Grid 12) := box12107_6_gram13_run0Rows.map Grid.ofRows
private theorem box12107_6_gram13_run0_eq : (box12107_6_gram12_left.bind (run row12107Orientation.signs 12 0x4391a041a197b1a461a46084a174917474ba64b9a197a9b4)) = box12107_6_gram13_run0 := by decide +kernel

private theorem box12107_6_gram13_run : box12107_6_gram12_left.bind (run row12107Orientation.signs 12 0x4391a041a197b1a461a46084a174917474ba64b9a197a9b4) = box12107_6_gram13_run0 :=
  box12107_6_gram13_run0_eq

private def box12107_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_6_gram13_run0 0 0 4 8 (140827630216783) false).map Grid.toRows)
private def box12107_6_gram13_left : Option (Grid 12) := box12107_6_gram13_leftRows.map Grid.ofRows
private theorem box12107_6_gram13_left_eq : splitChild? row12107Orientation.signs box12107_6_gram13_run0 0 0 4 8 (140827630216783) false = box12107_6_gram13_left := by decide +kernel

private def box12107_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_6_gram13_run0 0 0 4 8 (140827630216783) true).map Grid.toRows)
private def box12107_6_gram13_right : Option (Grid 12) := box12107_6_gram13_rightRows.map Grid.ofRows
private theorem box12107_6_gram13_right_eq : splitChild? row12107Orientation.signs box12107_6_gram13_run0 0 0 4 8 (140827630216783) true = box12107_6_gram13_right := by decide +kernel

private def box12107_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_6_gram13_left.bind (run row12107Orientation.signs 9 0x612021b992b6b28660a48694a07440318640))).map Grid.toRows)
private def box12107_6_gram14_run0 : Option (Grid 12) := box12107_6_gram14_run0Rows.map Grid.ofRows
private theorem box12107_6_gram14_run0_eq : (box12107_6_gram13_left.bind (run row12107Orientation.signs 9 0x612021b992b6b28660a48694a07440318640)) = box12107_6_gram14_run0 := by decide +kernel

private theorem box12107_6_gram14_run : box12107_6_gram13_left.bind (run row12107Orientation.signs 9 0x612021b992b6b28660a48694a07440318640) = box12107_6_gram14_run0 :=
  box12107_6_gram14_run0_eq

def box12107_6_gram14 : Tree 12 := .close 9 0x612021b992b6b28660a48694a07440318640
private theorem box12107_6_gram14_checked : box12107_6_gram14.checkToFrom row12107Orientation.signs (fun _ => false) box12107_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box12107_6_gram14_run (by decide +kernel)

private def box12107_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_6_gram13_right.bind (run row12107Orientation.signs 1 0x4031))).map Grid.toRows)
private def box12107_6_gram15_run0 : Option (Grid 12) := box12107_6_gram15_run0Rows.map Grid.ofRows
private theorem box12107_6_gram15_run0_eq : (box12107_6_gram13_right.bind (run row12107Orientation.signs 1 0x4031)) = box12107_6_gram15_run0 := by decide +kernel

private theorem box12107_6_gram15_run : box12107_6_gram13_right.bind (run row12107Orientation.signs 1 0x4031) = box12107_6_gram15_run0 :=
  box12107_6_gram15_run0_eq

private def box12107_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_6_gram15_run0 0 0 4 11 (-190001379435861) false).map Grid.toRows)
private def box12107_6_gram15_left : Option (Grid 12) := box12107_6_gram15_leftRows.map Grid.ofRows
private theorem box12107_6_gram15_left_eq : splitChild? row12107Orientation.signs box12107_6_gram15_run0 0 0 4 11 (-190001379435861) false = box12107_6_gram15_left := by decide +kernel

private def box12107_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_6_gram15_run0 0 0 4 11 (-190001379435861) true).map Grid.toRows)
private def box12107_6_gram15_right : Option (Grid 12) := box12107_6_gram15_rightRows.map Grid.ofRows
private theorem box12107_6_gram15_right_eq : splitChild? row12107Orientation.signs box12107_6_gram15_run0 0 0 4 11 (-190001379435861) true = box12107_6_gram15_right := by decide +kernel

private def box12107_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_6_gram15_left.bind (run row12107Orientation.signs 6 0x408686946084864064b986b4))).map Grid.toRows)
private def box12107_6_gram16_run0 : Option (Grid 12) := box12107_6_gram16_run0Rows.map Grid.ofRows
private theorem box12107_6_gram16_run0_eq : (box12107_6_gram15_left.bind (run row12107Orientation.signs 6 0x408686946084864064b986b4)) = box12107_6_gram16_run0 := by decide +kernel

private theorem box12107_6_gram16_run : box12107_6_gram15_left.bind (run row12107Orientation.signs 6 0x408686946084864064b986b4) = box12107_6_gram16_run0 :=
  box12107_6_gram16_run0_eq

def box12107_6_gram16 : Tree 12 := .close 6 0x408686946084864064b986b4
private theorem box12107_6_gram16_checked : box12107_6_gram16.checkToFrom row12107Orientation.signs (fun _ => false) box12107_6_gram15_left = true :=
  Tree.checkToFrom_close_eq box12107_6_gram16_run (by decide +kernel)

private def box12107_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_6_gram15_right.bind (run row12107Orientation.signs 10 0x4086869460747064864074ba64b976a986b476b4))).map Grid.toRows)
private def box12107_6_gram17_run0 : Option (Grid 12) := box12107_6_gram17_run0Rows.map Grid.ofRows
private theorem box12107_6_gram17_run0_eq : (box12107_6_gram15_right.bind (run row12107Orientation.signs 10 0x4086869460747064864074ba64b976a986b476b4)) = box12107_6_gram17_run0 := by decide +kernel

private theorem box12107_6_gram17_run : box12107_6_gram15_right.bind (run row12107Orientation.signs 10 0x4086869460747064864074ba64b976a986b476b4) = box12107_6_gram17_run0 :=
  box12107_6_gram17_run0_eq

def box12107_6_gram17 : Tree 12 := .close 10 0x4086869460747064864074ba64b976a986b476b4
private theorem box12107_6_gram17_checked : box12107_6_gram17.checkToFrom row12107Orientation.signs (fun _ => false) box12107_6_gram15_right = true :=
  Tree.checkToFrom_close_eq box12107_6_gram17_run (by decide +kernel)

def box12107_6_gram15 : Tree 12 := .split 1 0x4031 4 11 (-190001379435861) box12107_6_gram16 box12107_6_gram17
private theorem box12107_6_gram15_checked : box12107_6_gram15.checkToFrom row12107Orientation.signs (fun _ => false) box12107_6_gram13_right = true :=
  Tree.checkToFrom_split_eq box12107_6_gram15_run box12107_6_gram15_left_eq box12107_6_gram15_right_eq box12107_6_gram16_checked box12107_6_gram17_checked

def box12107_6_gram13 : Tree 12 := .split 12 0x4391a041a197b1a461a46084a174917474ba64b9a197a9b4 4 8 (140827630216783) box12107_6_gram14 box12107_6_gram15
private theorem box12107_6_gram13_checked : box12107_6_gram13.checkToFrom row12107Orientation.signs (fun _ => false) box12107_6_gram12_left = true :=
  Tree.checkToFrom_split_eq box12107_6_gram13_run box12107_6_gram13_left_eq box12107_6_gram13_right_eq box12107_6_gram14_checked box12107_6_gram15_checked

private def box12107_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_6_gram12_right.bind (run row12107Orientation.signs 18 0xa064607272919271a04140317230a197a0747064439197ba76b49174a96474ba64b9a9b4))).map Grid.toRows)
private def box12107_6_gram18_run0 : Option (Grid 12) := box12107_6_gram18_run0Rows.map Grid.ofRows
private theorem box12107_6_gram18_run0_eq : (box12107_6_gram12_right.bind (run row12107Orientation.signs 18 0xa064607272919271a04140317230a197a0747064439197ba76b49174a96474ba64b9a9b4)) = box12107_6_gram18_run0 := by decide +kernel

private theorem box12107_6_gram18_run : box12107_6_gram12_right.bind (run row12107Orientation.signs 18 0xa064607272919271a04140317230a197a0747064439197ba76b49174a96474ba64b9a9b4) = box12107_6_gram18_run0 :=
  box12107_6_gram18_run0_eq

def box12107_6_gram18 : Tree 12 := .close 18 0xa064607272919271a04140317230a197a0747064439197ba76b49174a96474ba64b9a9b4
private theorem box12107_6_gram18_checked : box12107_6_gram18.checkToFrom row12107Orientation.signs (fun _ => false) box12107_6_gram12_right = true :=
  Tree.checkToFrom_close_eq box12107_6_gram18_run (by decide +kernel)

def box12107_6_gram12 : Tree 12 := .split 2 0x43104031 4 11 (-173628824384679) box12107_6_gram13 box12107_6_gram18
private theorem box12107_6_gram12_checked : box12107_6_gram12.checkToFrom row12107Orientation.signs (fun _ => false) box12107_6_gram11_left = true :=
  Tree.checkToFrom_split_eq box12107_6_gram12_run box12107_6_gram12_left_eq box12107_6_gram12_right_eq box12107_6_gram13_checked box12107_6_gram18_checked

private def box12107_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_6_gram11_right.bind (run row12107Orientation.signs 14 0x725475a8421087ba5498a864958090414031431086a48794a8644031))).map Grid.toRows)
private def box12107_6_gram19_run0 : Option (Grid 12) := box12107_6_gram19_run0Rows.map Grid.ofRows
private theorem box12107_6_gram19_run0_eq : (box12107_6_gram11_right.bind (run row12107Orientation.signs 14 0x725475a8421087ba5498a864958090414031431086a48794a8644031)) = box12107_6_gram19_run0 := by decide +kernel

private theorem box12107_6_gram19_run : box12107_6_gram11_right.bind (run row12107Orientation.signs 14 0x725475a8421087ba5498a864958090414031431086a48794a8644031) = box12107_6_gram19_run0 :=
  box12107_6_gram19_run0_eq

private def box12107_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_6_gram19_run0 0 0 4 11 (-173628824384679) false).map Grid.toRows)
private def box12107_6_gram19_left : Option (Grid 12) := box12107_6_gram19_leftRows.map Grid.ofRows
private theorem box12107_6_gram19_left_eq : splitChild? row12107Orientation.signs box12107_6_gram19_run0 0 0 4 11 (-173628824384679) false = box12107_6_gram19_left := by decide +kernel

private def box12107_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_6_gram19_run0 0 0 4 11 (-173628824384679) true).map Grid.toRows)
private def box12107_6_gram19_right : Option (Grid 12) := box12107_6_gram19_rightRows.map Grid.ofRows
private theorem box12107_6_gram19_right_eq : splitChild? row12107Orientation.signs box12107_6_gram19_run0 0 0 4 11 (-173628824384679) true = box12107_6_gram19_right := by decide +kernel

private def box12107_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_6_gram19_left.bind (run row12107Orientation.signs 17 0x312021b992b6b296b1a4927121303210a197219772b676949174a96474ba64b9a9b4))).map Grid.toRows)
private def box12107_6_gram20_run0 : Option (Grid 12) := box12107_6_gram20_run0Rows.map Grid.ofRows
private theorem box12107_6_gram20_run0_eq : (box12107_6_gram19_left.bind (run row12107Orientation.signs 17 0x312021b992b6b296b1a4927121303210a197219772b676949174a96474ba64b9a9b4)) = box12107_6_gram20_run0 := by decide +kernel

private theorem box12107_6_gram20_run : box12107_6_gram19_left.bind (run row12107Orientation.signs 17 0x312021b992b6b296b1a4927121303210a197219772b676949174a96474ba64b9a9b4) = box12107_6_gram20_run0 :=
  box12107_6_gram20_run0_eq

def box12107_6_gram20 : Tree 12 := .close 17 0x312021b992b6b296b1a4927121303210a197219772b676949174a96474ba64b9a9b4
private theorem box12107_6_gram20_checked : box12107_6_gram20.checkToFrom row12107Orientation.signs (fun _ => false) box12107_6_gram19_left = true :=
  Tree.checkToFrom_close_eq box12107_6_gram20_run (by decide +kernel)

private def box12107_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_6_gram19_right.bind (run row12107Orientation.signs 18 0x612060a8219772b686a461a47694a1749174a074a8647254a041864074ba64b9a197a9b4))).map Grid.toRows)
private def box12107_6_gram21_run0 : Option (Grid 12) := box12107_6_gram21_run0Rows.map Grid.ofRows
private theorem box12107_6_gram21_run0_eq : (box12107_6_gram19_right.bind (run row12107Orientation.signs 18 0x612060a8219772b686a461a47694a1749174a074a8647254a041864074ba64b9a197a9b4)) = box12107_6_gram21_run0 := by decide +kernel

private theorem box12107_6_gram21_run : box12107_6_gram19_right.bind (run row12107Orientation.signs 18 0x612060a8219772b686a461a47694a1749174a074a8647254a041864074ba64b9a197a9b4) = box12107_6_gram21_run0 :=
  box12107_6_gram21_run0_eq

def box12107_6_gram21 : Tree 12 := .close 18 0x612060a8219772b686a461a47694a1749174a074a8647254a041864074ba64b9a197a9b4
private theorem box12107_6_gram21_checked : box12107_6_gram21.checkToFrom row12107Orientation.signs (fun _ => false) box12107_6_gram19_right = true :=
  Tree.checkToFrom_close_eq box12107_6_gram21_run (by decide +kernel)

def box12107_6_gram19 : Tree 12 := .split 14 0x725475a8421087ba5498a864958090414031431086a48794a8644031 4 11 (-173628824384679) box12107_6_gram20 box12107_6_gram21
private theorem box12107_6_gram19_checked : box12107_6_gram19.checkToFrom row12107Orientation.signs (fun _ => false) box12107_6_gram11_right = true :=
  Tree.checkToFrom_split_eq box12107_6_gram19_run box12107_6_gram19_left_eq box12107_6_gram19_right_eq box12107_6_gram20_checked box12107_6_gram21_checked

def box12107_6_gram11 : Tree 12 := .split 5 0x43914296917474ba64b9 4 8 (162676398306870) box12107_6_gram12 box12107_6_gram19
private theorem box12107_6_gram11_checked : box12107_6_gram11.checkToFrom row12107Orientation.signs (fun _ => false) box12107_6_gram10_left = true :=
  Tree.checkToFrom_split_eq box12107_6_gram11_run box12107_6_gram11_left_eq box12107_6_gram11_right_eq box12107_6_gram12_checked box12107_6_gram19_checked

private def box12107_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_6_gram10_right.bind (run row12107Orientation.signs 15 0x932121303210219792b672b69341b2304310b08440314391917484ba74ba))).map Grid.toRows)
private def box12107_6_gram22_run0 : Option (Grid 12) := box12107_6_gram22_run0Rows.map Grid.ofRows
private theorem box12107_6_gram22_run0_eq : (box12107_6_gram10_right.bind (run row12107Orientation.signs 15 0x932121303210219792b672b69341b2304310b08440314391917484ba74ba)) = box12107_6_gram22_run0 := by decide +kernel

private theorem box12107_6_gram22_run : box12107_6_gram10_right.bind (run row12107Orientation.signs 15 0x932121303210219792b672b69341b2304310b08440314391917484ba74ba) = box12107_6_gram22_run0 :=
  box12107_6_gram22_run0_eq

def box12107_6_gram22 : Tree 12 := .close 15 0x932121303210219792b672b69341b2304310b08440314391917484ba74ba
private theorem box12107_6_gram22_checked : box12107_6_gram22.checkToFrom row12107Orientation.signs (fun _ => false) box12107_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box12107_6_gram22_run (by decide +kernel)

def box12107_6_gram10 : Tree 12 := .split 5 0x431040314310b4a84031 4 11 (-140883714282315) box12107_6_gram11 box12107_6_gram22
private theorem box12107_6_gram10_checked : box12107_6_gram10.checkToFrom row12107Orientation.signs (fun _ => false) box12107_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box12107_6_gram10_run box12107_6_gram10_left_eq box12107_6_gram10_right_eq box12107_6_gram11_checked box12107_6_gram22_checked

def box12107_6_gram0 : Tree 12 := .split 24 0xb29621303210b3a721303210a3b7b3a792b6b29621303210a3b7b3a792b6b2964391213092b6b29682b561949174b083 4 8 (118978862126697) box12107_6_gram1 box12107_6_gram10
private theorem box12107_6_gram0_checked : box12107_6_gram0.checkToFrom row12107Orientation.signs (fun _ => false) box12107_6_start = true :=
  Tree.checkToFrom_split_eq box12107_6_gram0_run box12107_6_gram0_left_eq box12107_6_gram0_right_eq box12107_6_gram1_checked box12107_6_gram10_checked

def box12107_6 : CoherenceTree 12 := .box box12107_6_gram0

theorem box12107_6_checked : box12107_6.withAngles row12107Pattern row12107Orientation.signs row12107Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12107Pattern) (s := row12107Orientation.signs) (cuts := row12107Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box12107_6_gram0)
    box12107_6_start_eq box12107_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
