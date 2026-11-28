module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22836Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22836Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22836 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22836_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22836Pattern row22836Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box22836_11_start : Option (Grid 12) := box22836_11_startRows.map Grid.ofRows
private theorem box22836_11_start_eq : (some (angleStart row22836Pattern row22836Cuts (209329421742506, 209698857649439))) = box22836_11_start := by decide +kernel

private def box22836_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_11_start.bind (run row22836Orientation.signs 7 0xa3b8b3a8a3b85481438173514390))).map Grid.toRows)
private def box22836_11_gram0_run0 : Option (Grid 12) := box22836_11_gram0_run0Rows.map Grid.ofRows
private theorem box22836_11_gram0_run0_eq : (box22836_11_start.bind (run row22836Orientation.signs 7 0xa3b8b3a8a3b85481438173514390)) = box22836_11_gram0_run0 := by decide +kernel

private theorem box22836_11_gram0_run : box22836_11_start.bind (run row22836Orientation.signs 7 0xa3b8b3a8a3b85481438173514390) = box22836_11_gram0_run0 :=
  box22836_11_gram0_run0_eq

private def box22836_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_11_gram0_run0 0 0 3 4 (126491482290291) false).map Grid.toRows)
private def box22836_11_gram0_left : Option (Grid 12) := box22836_11_gram0_leftRows.map Grid.ofRows
private theorem box22836_11_gram0_left_eq : splitChild? row22836Orientation.signs box22836_11_gram0_run0 0 0 3 4 (126491482290291) false = box22836_11_gram0_left := by decide +kernel

private def box22836_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_11_gram0_run0 0 0 3 4 (126491482290291) true).map Grid.toRows)
private def box22836_11_gram0_right : Option (Grid 12) := box22836_11_gram0_rightRows.map Grid.ofRows
private theorem box22836_11_gram0_right_eq : splitChild? row22836Orientation.signs box22836_11_gram0_run0 0 0 3 4 (126491482290291) true = box22836_11_gram0_right := by decide +kernel

private def box22836_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_11_gram0_left.bind (run row22836Orientation.signs 13 0x3210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box22836_11_gram1_run0 : Option (Grid 12) := box22836_11_gram1_run0Rows.map Grid.ofRows
private theorem box22836_11_gram1_run0_eq : (box22836_11_gram0_left.bind (run row22836Orientation.signs 13 0x3210215321303210215321303210215321303210215321303210)) = box22836_11_gram1_run0 := by decide +kernel

private theorem box22836_11_gram1_run : box22836_11_gram0_left.bind (run row22836Orientation.signs 13 0x3210215321303210215321303210215321303210215321303210) = box22836_11_gram1_run0 :=
  box22836_11_gram1_run0_eq

private def box22836_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_11_gram1_run0 0 0 3 10 (-93259581437970) false).map Grid.toRows)
private def box22836_11_gram1_left : Option (Grid 12) := box22836_11_gram1_leftRows.map Grid.ofRows
private theorem box22836_11_gram1_left_eq : splitChild? row22836Orientation.signs box22836_11_gram1_run0 0 0 3 10 (-93259581437970) false = box22836_11_gram1_left := by decide +kernel

private def box22836_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_11_gram1_run0 0 0 3 10 (-93259581437970) true).map Grid.toRows)
private def box22836_11_gram1_right : Option (Grid 12) := box22836_11_gram1_rightRows.map Grid.ofRows
private theorem box22836_11_gram1_right_eq : splitChild? row22836Orientation.signs box22836_11_gram1_run0 0 0 3 10 (-93259581437970) true = box22836_11_gram1_right := by decide +kernel

private def box22836_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_11_gram1_left.bind (run row22836Orientation.signs 5 0x53a8a5b3a532a3b8b3a8))).map Grid.toRows)
private def box22836_11_gram2_run0 : Option (Grid 12) := box22836_11_gram2_run0Rows.map Grid.ofRows
private theorem box22836_11_gram2_run0_eq : (box22836_11_gram1_left.bind (run row22836Orientation.signs 5 0x53a8a5b3a532a3b8b3a8)) = box22836_11_gram2_run0 := by decide +kernel

private theorem box22836_11_gram2_run : box22836_11_gram1_left.bind (run row22836Orientation.signs 5 0x53a8a5b3a532a3b8b3a8) = box22836_11_gram2_run0 :=
  box22836_11_gram2_run0_eq

def box22836_11_gram2 : Tree 12 := .close 5 0x53a8a5b3a532a3b8b3a8
private theorem box22836_11_gram2_checked : box22836_11_gram2.checkToFrom row22836Orientation.signs (fun _ => false) box22836_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box22836_11_gram2_run (by decide +kernel)

private theorem box22836_11_gram3_run : box22836_11_gram1_right.bind (run row22836Orientation.signs 0 0x0) = box22836_11_gram1_right :=
  run_from_zero row22836Orientation.signs 0 box22836_11_gram1_right

private def box22836_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_11_gram1_right 0 0 3 4 (89331267825665) false).map Grid.toRows)
private def box22836_11_gram3_left : Option (Grid 12) := box22836_11_gram3_leftRows.map Grid.ofRows
private theorem box22836_11_gram3_left_eq : splitChild? row22836Orientation.signs box22836_11_gram1_right 0 0 3 4 (89331267825665) false = box22836_11_gram3_left := by decide +kernel

private def box22836_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_11_gram1_right 0 0 3 4 (89331267825665) true).map Grid.toRows)
private def box22836_11_gram3_right : Option (Grid 12) := box22836_11_gram3_rightRows.map Grid.ofRows
private theorem box22836_11_gram3_right_eq : splitChild? row22836Orientation.signs box22836_11_gram1_right 0 0 3 4 (89331267825665) true = box22836_11_gram3_right := by decide +kernel

private def box22836_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_11_gram3_left.bind (run row22836Orientation.signs 7 0x4385538454838453854353415431))).map Grid.toRows)
private def box22836_11_gram4_run0 : Option (Grid 12) := box22836_11_gram4_run0Rows.map Grid.ofRows
private theorem box22836_11_gram4_run0_eq : (box22836_11_gram3_left.bind (run row22836Orientation.signs 7 0x4385538454838453854353415431)) = box22836_11_gram4_run0 := by decide +kernel

private theorem box22836_11_gram4_run : box22836_11_gram3_left.bind (run row22836Orientation.signs 7 0x4385538454838453854353415431) = box22836_11_gram4_run0 :=
  box22836_11_gram4_run0_eq

def box22836_11_gram4 : Tree 12 := .close 7 0x4385538454838453854353415431
private theorem box22836_11_gram4_checked : box22836_11_gram4.checkToFrom row22836Orientation.signs (fun _ => false) box22836_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box22836_11_gram4_run (by decide +kernel)

private def box22836_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_11_gram3_right.bind (run row22836Orientation.signs 2 0x64904031))).map Grid.toRows)
private def box22836_11_gram5_run0 : Option (Grid 12) := box22836_11_gram5_run0Rows.map Grid.ofRows
private theorem box22836_11_gram5_run0_eq : (box22836_11_gram3_right.bind (run row22836Orientation.signs 2 0x64904031)) = box22836_11_gram5_run0 := by decide +kernel

private theorem box22836_11_gram5_run : box22836_11_gram3_right.bind (run row22836Orientation.signs 2 0x64904031) = box22836_11_gram5_run0 :=
  box22836_11_gram5_run0_eq

private def box22836_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_11_gram5_run0 0 0 3 10 (-61567976695786) false).map Grid.toRows)
private def box22836_11_gram5_left : Option (Grid 12) := box22836_11_gram5_leftRows.map Grid.ofRows
private theorem box22836_11_gram5_left_eq : splitChild? row22836Orientation.signs box22836_11_gram5_run0 0 0 3 10 (-61567976695786) false = box22836_11_gram5_left := by decide +kernel

private def box22836_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_11_gram5_run0 0 0 3 10 (-61567976695786) true).map Grid.toRows)
private def box22836_11_gram5_right : Option (Grid 12) := box22836_11_gram5_rightRows.map Grid.ofRows
private theorem box22836_11_gram5_right_eq : splitChild? row22836Orientation.signs box22836_11_gram5_run0 0 0 3 10 (-61567976695786) true = box22836_11_gram5_right := by decide +kernel

private def box22836_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_11_gram5_left.bind (run row22836Orientation.signs 17 0xb462b432324042a7b265a274a2b3b25365b2324053a842a7a5b3a2b3b253b3a8a532))).map Grid.toRows)
private def box22836_11_gram6_run0 : Option (Grid 12) := box22836_11_gram6_run0Rows.map Grid.ofRows
private theorem box22836_11_gram6_run0_eq : (box22836_11_gram5_left.bind (run row22836Orientation.signs 17 0xb462b432324042a7b265a274a2b3b25365b2324053a842a7a5b3a2b3b253b3a8a532)) = box22836_11_gram6_run0 := by decide +kernel

private theorem box22836_11_gram6_run : box22836_11_gram5_left.bind (run row22836Orientation.signs 17 0xb462b432324042a7b265a274a2b3b25365b2324053a842a7a5b3a2b3b253b3a8a532) = box22836_11_gram6_run0 :=
  box22836_11_gram6_run0_eq

def box22836_11_gram6 : Tree 12 := .close 17 0xb462b432324042a7b265a274a2b3b25365b2324053a842a7a5b3a2b3b253b3a8a532
private theorem box22836_11_gram6_checked : box22836_11_gram6.checkToFrom row22836Orientation.signs (fun _ => false) box22836_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box22836_11_gram6_run (by decide +kernel)

private def box22836_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_11_gram5_right.bind (run row22836Orientation.signs 2 0x63a9b3a8))).map Grid.toRows)
private def box22836_11_gram7_run0 : Option (Grid 12) := box22836_11_gram7_run0Rows.map Grid.ofRows
private theorem box22836_11_gram7_run0_eq : (box22836_11_gram5_right.bind (run row22836Orientation.signs 2 0x63a9b3a8)) = box22836_11_gram7_run0 := by decide +kernel

private theorem box22836_11_gram7_run : box22836_11_gram5_right.bind (run row22836Orientation.signs 2 0x63a9b3a8) = box22836_11_gram7_run0 :=
  box22836_11_gram7_run0_eq

private def box22836_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_11_gram7_run0 0 0 3 4 (107911375057978) false).map Grid.toRows)
private def box22836_11_gram7_left : Option (Grid 12) := box22836_11_gram7_leftRows.map Grid.ofRows
private theorem box22836_11_gram7_left_eq : splitChild? row22836Orientation.signs box22836_11_gram7_run0 0 0 3 4 (107911375057978) false = box22836_11_gram7_left := by decide +kernel

private def box22836_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_11_gram7_run0 0 0 3 4 (107911375057978) true).map Grid.toRows)
private def box22836_11_gram7_right : Option (Grid 12) := box22836_11_gram7_rightRows.map Grid.ofRows
private theorem box22836_11_gram7_right_eq : splitChild? row22836Orientation.signs box22836_11_gram7_run0 0 0 3 4 (107911375057978) true = box22836_11_gram7_right := by decide +kernel

private def box22836_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_11_gram7_left.bind (run row22836Orientation.signs 17 0xba83a340a3b8b375a06464a3a043753253716490634073a4a0839043804373414031))).map Grid.toRows)
private def box22836_11_gram8_run0 : Option (Grid 12) := box22836_11_gram8_run0Rows.map Grid.ofRows
private theorem box22836_11_gram8_run0_eq : (box22836_11_gram7_left.bind (run row22836Orientation.signs 17 0xba83a340a3b8b375a06464a3a043753253716490634073a4a0839043804373414031)) = box22836_11_gram8_run0 := by decide +kernel

private theorem box22836_11_gram8_run : box22836_11_gram7_left.bind (run row22836Orientation.signs 17 0xba83a340a3b8b375a06464a3a043753253716490634073a4a0839043804373414031) = box22836_11_gram8_run0 :=
  box22836_11_gram8_run0_eq

def box22836_11_gram8 : Tree 12 := .close 17 0xba83a340a3b8b375a06464a3a043753253716490634073a4a0839043804373414031
private theorem box22836_11_gram8_checked : box22836_11_gram8.checkToFrom row22836Orientation.signs (fun _ => false) box22836_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box22836_11_gram8_run (by decide +kernel)

private def box22836_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_11_gram7_right.bind (run row22836Orientation.signs 10 0x73a473949764634076a46490a193914390434031))).map Grid.toRows)
private def box22836_11_gram9_run0 : Option (Grid 12) := box22836_11_gram9_run0Rows.map Grid.ofRows
private theorem box22836_11_gram9_run0_eq : (box22836_11_gram7_right.bind (run row22836Orientation.signs 10 0x73a473949764634076a46490a193914390434031)) = box22836_11_gram9_run0 := by decide +kernel

private theorem box22836_11_gram9_run : box22836_11_gram7_right.bind (run row22836Orientation.signs 10 0x73a473949764634076a46490a193914390434031) = box22836_11_gram9_run0 :=
  box22836_11_gram9_run0_eq

private def box22836_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_11_gram9_run0 0 0 3 10 (-45722174324694) false).map Grid.toRows)
private def box22836_11_gram9_left : Option (Grid 12) := box22836_11_gram9_leftRows.map Grid.ofRows
private theorem box22836_11_gram9_left_eq : splitChild? row22836Orientation.signs box22836_11_gram9_run0 0 0 3 10 (-45722174324694) false = box22836_11_gram9_left := by decide +kernel

private def box22836_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_11_gram9_run0 0 0 3 10 (-45722174324694) true).map Grid.toRows)
private def box22836_11_gram9_right : Option (Grid 12) := box22836_11_gram9_rightRows.map Grid.ofRows
private theorem box22836_11_gram9_right_eq : splitChild? row22836Orientation.signs box22836_11_gram9_run0 0 0 3 10 (-45722174324694) true = box22836_11_gram9_right := by decide +kernel

private def box22836_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_11_gram9_left.bind (run row22836Orientation.signs 5 0xa3b8b3a8b37573a47532))).map Grid.toRows)
private def box22836_11_gram10_run0 : Option (Grid 12) := box22836_11_gram10_run0Rows.map Grid.ofRows
private theorem box22836_11_gram10_run0_eq : (box22836_11_gram9_left.bind (run row22836Orientation.signs 5 0xa3b8b3a8b37573a47532)) = box22836_11_gram10_run0 := by decide +kernel

private theorem box22836_11_gram10_run : box22836_11_gram9_left.bind (run row22836Orientation.signs 5 0xa3b8b3a8b37573a47532) = box22836_11_gram10_run0 :=
  box22836_11_gram10_run0_eq

def box22836_11_gram10 : Tree 12 := .close 5 0xa3b8b3a8b37573a47532
private theorem box22836_11_gram10_checked : box22836_11_gram10.checkToFrom row22836Orientation.signs (fun _ => false) box22836_11_gram9_left = true :=
  Tree.checkToFrom_close_eq box22836_11_gram10_run (by decide +kernel)

private def box22836_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_11_gram9_right.bind (run row22836Orientation.signs 14 0xa063a643a0436043a04163bab3a8b37573a463a464a3a643a1437532))).map Grid.toRows)
private def box22836_11_gram11_run0 : Option (Grid 12) := box22836_11_gram11_run0Rows.map Grid.ofRows
private theorem box22836_11_gram11_run0_eq : (box22836_11_gram9_right.bind (run row22836Orientation.signs 14 0xa063a643a0436043a04163bab3a8b37573a463a464a3a643a1437532)) = box22836_11_gram11_run0 := by decide +kernel

private theorem box22836_11_gram11_run : box22836_11_gram9_right.bind (run row22836Orientation.signs 14 0xa063a643a0436043a04163bab3a8b37573a463a464a3a643a1437532) = box22836_11_gram11_run0 :=
  box22836_11_gram11_run0_eq

def box22836_11_gram11 : Tree 12 := .close 14 0xa063a643a0436043a04163bab3a8b37573a463a464a3a643a1437532
private theorem box22836_11_gram11_checked : box22836_11_gram11.checkToFrom row22836Orientation.signs (fun _ => false) box22836_11_gram9_right = true :=
  Tree.checkToFrom_close_eq box22836_11_gram11_run (by decide +kernel)

def box22836_11_gram9 : Tree 12 := .split 10 0x73a473949764634076a46490a193914390434031 3 10 (-45722174324694) box22836_11_gram10 box22836_11_gram11
private theorem box22836_11_gram9_checked : box22836_11_gram9.checkToFrom row22836Orientation.signs (fun _ => false) box22836_11_gram7_right = true :=
  Tree.checkToFrom_split_eq box22836_11_gram9_run box22836_11_gram9_left_eq box22836_11_gram9_right_eq box22836_11_gram10_checked box22836_11_gram11_checked

def box22836_11_gram7 : Tree 12 := .split 2 0x63a9b3a8 3 4 (107911375057978) box22836_11_gram8 box22836_11_gram9
private theorem box22836_11_gram7_checked : box22836_11_gram7.checkToFrom row22836Orientation.signs (fun _ => false) box22836_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box22836_11_gram7_run box22836_11_gram7_left_eq box22836_11_gram7_right_eq box22836_11_gram8_checked box22836_11_gram9_checked

def box22836_11_gram5 : Tree 12 := .split 2 0x64904031 3 10 (-61567976695786) box22836_11_gram6 box22836_11_gram7
private theorem box22836_11_gram5_checked : box22836_11_gram5.checkToFrom row22836Orientation.signs (fun _ => false) box22836_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box22836_11_gram5_run box22836_11_gram5_left_eq box22836_11_gram5_right_eq box22836_11_gram6_checked box22836_11_gram7_checked

def box22836_11_gram3 : Tree 12 := .split 0 0x0 3 4 (89331267825665) box22836_11_gram4 box22836_11_gram5
private theorem box22836_11_gram3_checked : box22836_11_gram3.checkToFrom row22836Orientation.signs (fun _ => false) box22836_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box22836_11_gram3_run box22836_11_gram3_left_eq box22836_11_gram3_right_eq box22836_11_gram4_checked box22836_11_gram5_checked

def box22836_11_gram1 : Tree 12 := .split 13 0x3210215321303210215321303210215321303210215321303210 3 10 (-93259581437970) box22836_11_gram2 box22836_11_gram3
private theorem box22836_11_gram1_checked : box22836_11_gram1.checkToFrom row22836Orientation.signs (fun _ => false) box22836_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box22836_11_gram1_run box22836_11_gram1_left_eq box22836_11_gram1_right_eq box22836_11_gram2_checked box22836_11_gram3_checked

private def box22836_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_11_gram0_right.bind (run row22836Orientation.signs 18 0x213032102153213032102153213032102153213032102153213032102153213032102153))).map Grid.toRows)
private def box22836_11_gram12_run0 : Option (Grid 12) := box22836_11_gram12_run0Rows.map Grid.ofRows
private theorem box22836_11_gram12_run0_eq : (box22836_11_gram0_right.bind (run row22836Orientation.signs 18 0x213032102153213032102153213032102153213032102153213032102153213032102153)) = box22836_11_gram12_run0 := by decide +kernel

private theorem box22836_11_gram12_run : box22836_11_gram0_right.bind (run row22836Orientation.signs 18 0x213032102153213032102153213032102153213032102153213032102153213032102153) = box22836_11_gram12_run0 :=
  box22836_11_gram12_run0_eq

private def box22836_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_11_gram12_run0 0 0 3 10 (-75373961332800) false).map Grid.toRows)
private def box22836_11_gram12_left : Option (Grid 12) := box22836_11_gram12_leftRows.map Grid.ofRows
private theorem box22836_11_gram12_left_eq : splitChild? row22836Orientation.signs box22836_11_gram12_run0 0 0 3 10 (-75373961332800) false = box22836_11_gram12_left := by decide +kernel

private def box22836_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_11_gram12_run0 0 0 3 10 (-75373961332800) true).map Grid.toRows)
private def box22836_11_gram12_right : Option (Grid 12) := box22836_11_gram12_rightRows.map Grid.ofRows
private theorem box22836_11_gram12_right_eq : splitChild? row22836Orientation.signs box22836_11_gram12_run0 0 0 3 10 (-75373961332800) true = box22836_11_gram12_right := by decide +kernel

private def box22836_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_11_gram12_left.bind (run row22836Orientation.signs 1 0xa043))).map Grid.toRows)
private def box22836_11_gram13_run0 : Option (Grid 12) := box22836_11_gram13_run0Rows.map Grid.ofRows
private theorem box22836_11_gram13_run0_eq : (box22836_11_gram12_left.bind (run row22836Orientation.signs 1 0xa043)) = box22836_11_gram13_run0 := by decide +kernel

private theorem box22836_11_gram13_run : box22836_11_gram12_left.bind (run row22836Orientation.signs 1 0xa043) = box22836_11_gram13_run0 :=
  box22836_11_gram13_run0_eq

def box22836_11_gram13 : Tree 12 := .close 1 0xa043
private theorem box22836_11_gram13_checked : box22836_11_gram13.checkToFrom row22836Orientation.signs (fun _ => false) box22836_11_gram12_left = true :=
  Tree.checkToFrom_close_eq box22836_11_gram13_run (by decide +kernel)

private theorem box22836_11_gram14_run : box22836_11_gram12_right.bind (run row22836Orientation.signs 0 0x0) = box22836_11_gram12_right :=
  run_from_zero row22836Orientation.signs 0 box22836_11_gram12_right

private def box22836_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_11_gram12_right 0 0 3 4 (163651696754916) false).map Grid.toRows)
private def box22836_11_gram14_left : Option (Grid 12) := box22836_11_gram14_leftRows.map Grid.ofRows
private theorem box22836_11_gram14_left_eq : splitChild? row22836Orientation.signs box22836_11_gram12_right 0 0 3 4 (163651696754916) false = box22836_11_gram14_left := by decide +kernel

private def box22836_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_11_gram12_right 0 0 3 4 (163651696754916) true).map Grid.toRows)
private def box22836_11_gram14_right : Option (Grid 12) := box22836_11_gram14_rightRows.map Grid.ofRows
private theorem box22836_11_gram14_right_eq : splitChild? row22836Orientation.signs box22836_11_gram12_right 0 0 3 4 (163651696754916) true = box22836_11_gram14_right := by decide +kernel

private def box22836_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_11_gram14_left.bind (run row22836Orientation.signs 1 0x4231))).map Grid.toRows)
private def box22836_11_gram15_run0 : Option (Grid 12) := box22836_11_gram15_run0Rows.map Grid.ofRows
private theorem box22836_11_gram15_run0_eq : (box22836_11_gram14_left.bind (run row22836Orientation.signs 1 0x4231)) = box22836_11_gram15_run0 := by decide +kernel

private theorem box22836_11_gram15_run : box22836_11_gram14_left.bind (run row22836Orientation.signs 1 0x4231) = box22836_11_gram15_run0 :=
  box22836_11_gram15_run0_eq

private def box22836_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_11_gram15_run0 0 0 3 10 (-52625166643201) false).map Grid.toRows)
private def box22836_11_gram15_left : Option (Grid 12) := box22836_11_gram15_leftRows.map Grid.ofRows
private theorem box22836_11_gram15_left_eq : splitChild? row22836Orientation.signs box22836_11_gram15_run0 0 0 3 10 (-52625166643201) false = box22836_11_gram15_left := by decide +kernel

private def box22836_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_11_gram15_run0 0 0 3 10 (-52625166643201) true).map Grid.toRows)
private def box22836_11_gram15_right : Option (Grid 12) := box22836_11_gram15_rightRows.map Grid.ofRows
private theorem box22836_11_gram15_right_eq : splitChild? row22836Orientation.signs box22836_11_gram15_run0 0 0 3 10 (-52625166643201) true = box22836_11_gram15_right := by decide +kernel

private def box22836_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_11_gram15_left.bind (run row22836Orientation.signs 6 0xa47242a7a274a2b3b253b3a8))).map Grid.toRows)
private def box22836_11_gram16_run0 : Option (Grid 12) := box22836_11_gram16_run0Rows.map Grid.ofRows
private theorem box22836_11_gram16_run0_eq : (box22836_11_gram15_left.bind (run row22836Orientation.signs 6 0xa47242a7a274a2b3b253b3a8)) = box22836_11_gram16_run0 := by decide +kernel

private theorem box22836_11_gram16_run : box22836_11_gram15_left.bind (run row22836Orientation.signs 6 0xa47242a7a274a2b3b253b3a8) = box22836_11_gram16_run0 :=
  box22836_11_gram16_run0_eq

def box22836_11_gram16 : Tree 12 := .close 6 0xa47242a7a274a2b3b253b3a8
private theorem box22836_11_gram16_checked : box22836_11_gram16.checkToFrom row22836Orientation.signs (fun _ => false) box22836_11_gram15_left = true :=
  Tree.checkToFrom_close_eq box22836_11_gram16_run (by decide +kernel)

private theorem box22836_11_gram17_run : box22836_11_gram15_right.bind (run row22836Orientation.signs 0 0x0) = box22836_11_gram15_right :=
  run_from_zero row22836Orientation.signs 0 box22836_11_gram15_right

private def box22836_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_11_gram15_right 0 0 3 4 (145071589522603) false).map Grid.toRows)
private def box22836_11_gram17_left : Option (Grid 12) := box22836_11_gram17_leftRows.map Grid.ofRows
private theorem box22836_11_gram17_left_eq : splitChild? row22836Orientation.signs box22836_11_gram15_right 0 0 3 4 (145071589522603) false = box22836_11_gram17_left := by decide +kernel

private def box22836_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_11_gram15_right 0 0 3 4 (145071589522603) true).map Grid.toRows)
private def box22836_11_gram17_right : Option (Grid 12) := box22836_11_gram17_rightRows.map Grid.ofRows
private theorem box22836_11_gram17_right_eq : splitChild? row22836Orientation.signs box22836_11_gram15_right 0 0 3 4 (145071589522603) true = box22836_11_gram17_right := by decide +kernel

private def box22836_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_11_gram17_left.bind (run row22836Orientation.signs 7 0x7394976476a46490914390434031))).map Grid.toRows)
private def box22836_11_gram18_run0 : Option (Grid 12) := box22836_11_gram18_run0Rows.map Grid.ofRows
private theorem box22836_11_gram18_run0_eq : (box22836_11_gram17_left.bind (run row22836Orientation.signs 7 0x7394976476a46490914390434031)) = box22836_11_gram18_run0 := by decide +kernel

private theorem box22836_11_gram18_run : box22836_11_gram17_left.bind (run row22836Orientation.signs 7 0x7394976476a46490914390434031) = box22836_11_gram18_run0 :=
  box22836_11_gram18_run0_eq

private def box22836_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_11_gram18_run0 0 0 3 10 (-41250769298402) false).map Grid.toRows)
private def box22836_11_gram18_left : Option (Grid 12) := box22836_11_gram18_leftRows.map Grid.ofRows
private theorem box22836_11_gram18_left_eq : splitChild? row22836Orientation.signs box22836_11_gram18_run0 0 0 3 10 (-41250769298402) false = box22836_11_gram18_left := by decide +kernel

private def box22836_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_11_gram18_run0 0 0 3 10 (-41250769298402) true).map Grid.toRows)
private def box22836_11_gram18_right : Option (Grid 12) := box22836_11_gram18_rightRows.map Grid.ofRows
private theorem box22836_11_gram18_right_eq : splitChild? row22836Orientation.signs box22836_11_gram18_run0 0 0 3 10 (-41250769298402) true = box22836_11_gram18_right := by decide +kernel

private def box22836_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_11_gram18_left.bind (run row22836Orientation.signs 7 0xa47242a7a2b3a273b253b3a8b2a3))).map Grid.toRows)
private def box22836_11_gram19_run0 : Option (Grid 12) := box22836_11_gram19_run0Rows.map Grid.ofRows
private theorem box22836_11_gram19_run0_eq : (box22836_11_gram18_left.bind (run row22836Orientation.signs 7 0xa47242a7a2b3a273b253b3a8b2a3)) = box22836_11_gram19_run0 := by decide +kernel

private theorem box22836_11_gram19_run : box22836_11_gram18_left.bind (run row22836Orientation.signs 7 0xa47242a7a2b3a273b253b3a8b2a3) = box22836_11_gram19_run0 :=
  box22836_11_gram19_run0_eq

def box22836_11_gram19 : Tree 12 := .close 7 0xa47242a7a2b3a273b253b3a8b2a3
private theorem box22836_11_gram19_checked : box22836_11_gram19.checkToFrom row22836Orientation.signs (fun _ => false) box22836_11_gram18_left = true :=
  Tree.checkToFrom_close_eq box22836_11_gram19_run (by decide +kernel)

private def box22836_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_11_gram18_right.bind (run row22836Orientation.signs 32 0xb296b9a3b2a392a3a27332a0a940a043a051503153baa5b3a53232a0a051503153bab375a5b3a573a273753232a0b375a064a2735371a0415021a143a5327532b3a873a471a4a193))).map Grid.toRows)
private def box22836_11_gram20_run0 : Option (Grid 12) := box22836_11_gram20_run0Rows.map Grid.ofRows
private theorem box22836_11_gram20_run0_eq : (box22836_11_gram18_right.bind (run row22836Orientation.signs 32 0xb296b9a3b2a392a3a27332a0a940a043a051503153baa5b3a53232a0a051503153bab375a5b3a573a273753232a0b375a064a2735371a0415021a143a5327532b3a873a471a4a193)) = box22836_11_gram20_run0 := by decide +kernel

private def box22836_11_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_11_gram20_run0.bind (run row22836Orientation.signs 4 0xb296b9a3b2a392a3))).map Grid.toRows)
private def box22836_11_gram20_run32 : Option (Grid 12) := box22836_11_gram20_run32Rows.map Grid.ofRows
private theorem box22836_11_gram20_run32_eq : (box22836_11_gram20_run0.bind (run row22836Orientation.signs 4 0xb296b9a3b2a392a3)) = box22836_11_gram20_run32 := by decide +kernel

private theorem box22836_11_gram20_run : box22836_11_gram18_right.bind (run row22836Orientation.signs 36 0xb296b9a3b2a392a3a27332a0a940a043a051503153baa5b3a53232a0a051503153bab375a5b3a573a273753232a0b375a064a2735371a0415021a143a5327532b3a873a471a4a193) = box22836_11_gram20_run32 :=
  run_from_eq row22836Orientation.signs 32 4 0xb296b9a3b2a392a3a27332a0a940a043a051503153baa5b3a53232a0a051503153bab375a5b3a573a273753232a0b375a064a2735371a0415021a143a5327532b3a873a471a4a193 box22836_11_gram20_run0_eq (box22836_11_gram20_run32_eq)

def box22836_11_gram20 : Tree 12 := .close 36 0xb296b9a3b2a392a3a27332a0a940a043a051503153baa5b3a53232a0a051503153bab375a5b3a573a273753232a0b375a064a2735371a0415021a143a5327532b3a873a471a4a193
private theorem box22836_11_gram20_checked : box22836_11_gram20.checkToFrom row22836Orientation.signs (fun _ => false) box22836_11_gram18_right = true :=
  Tree.checkToFrom_close_eq box22836_11_gram20_run (by decide +kernel)

def box22836_11_gram18 : Tree 12 := .split 7 0x7394976476a46490914390434031 3 10 (-41250769298402) box22836_11_gram19 box22836_11_gram20
private theorem box22836_11_gram18_checked : box22836_11_gram18.checkToFrom row22836Orientation.signs (fun _ => false) box22836_11_gram17_left = true :=
  Tree.checkToFrom_split_eq box22836_11_gram18_run box22836_11_gram18_left_eq box22836_11_gram18_right_eq box22836_11_gram19_checked box22836_11_gram20_checked

private def box22836_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_11_gram17_right.bind (run row22836Orientation.signs 6 0x97a1a1939143904342314031))).map Grid.toRows)
private def box22836_11_gram21_run0 : Option (Grid 12) := box22836_11_gram21_run0Rows.map Grid.ofRows
private theorem box22836_11_gram21_run0_eq : (box22836_11_gram17_right.bind (run row22836Orientation.signs 6 0x97a1a1939143904342314031)) = box22836_11_gram21_run0 := by decide +kernel

private theorem box22836_11_gram21_run : box22836_11_gram17_right.bind (run row22836Orientation.signs 6 0x97a1a1939143904342314031) = box22836_11_gram21_run0 :=
  box22836_11_gram21_run0_eq

private def box22836_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_11_gram21_run0 0 0 3 10 (-41250769298402) false).map Grid.toRows)
private def box22836_11_gram21_left : Option (Grid 12) := box22836_11_gram21_leftRows.map Grid.ofRows
private theorem box22836_11_gram21_left_eq : splitChild? row22836Orientation.signs box22836_11_gram21_run0 0 0 3 10 (-41250769298402) false = box22836_11_gram21_left := by decide +kernel

private def box22836_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_11_gram21_run0 0 0 3 10 (-41250769298402) true).map Grid.toRows)
private def box22836_11_gram21_right : Option (Grid 12) := box22836_11_gram21_rightRows.map Grid.ofRows
private theorem box22836_11_gram21_right_eq : splitChild? row22836Orientation.signs box22836_11_gram21_run0 0 0 3 10 (-41250769298402) true = box22836_11_gram21_right := by decide +kernel

private def box22836_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_11_gram21_left.bind (run row22836Orientation.signs 6 0x42a7a274a2b3b253b3a8b2a3))).map Grid.toRows)
private def box22836_11_gram22_run0 : Option (Grid 12) := box22836_11_gram22_run0Rows.map Grid.ofRows
private theorem box22836_11_gram22_run0_eq : (box22836_11_gram21_left.bind (run row22836Orientation.signs 6 0x42a7a274a2b3b253b3a8b2a3)) = box22836_11_gram22_run0 := by decide +kernel

private theorem box22836_11_gram22_run : box22836_11_gram21_left.bind (run row22836Orientation.signs 6 0x42a7a274a2b3b253b3a8b2a3) = box22836_11_gram22_run0 :=
  box22836_11_gram22_run0_eq

def box22836_11_gram22 : Tree 12 := .close 6 0x42a7a274a2b3b253b3a8b2a3
private theorem box22836_11_gram22_checked : box22836_11_gram22.checkToFrom row22836Orientation.signs (fun _ => false) box22836_11_gram21_left = true :=
  Tree.checkToFrom_close_eq box22836_11_gram22_run (by decide +kernel)

private def box22836_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_11_gram21_right.bind (run row22836Orientation.signs 21 0xa27373207094b7a397a37320709497a37320709497a37320709497a37320709497a363a9b3a873a47394))).map Grid.toRows)
private def box22836_11_gram23_run0 : Option (Grid 12) := box22836_11_gram23_run0Rows.map Grid.ofRows
private theorem box22836_11_gram23_run0_eq : (box22836_11_gram21_right.bind (run row22836Orientation.signs 21 0xa27373207094b7a397a37320709497a37320709497a37320709497a37320709497a363a9b3a873a47394)) = box22836_11_gram23_run0 := by decide +kernel

private theorem box22836_11_gram23_run : box22836_11_gram21_right.bind (run row22836Orientation.signs 21 0xa27373207094b7a397a37320709497a37320709497a37320709497a37320709497a363a9b3a873a47394) = box22836_11_gram23_run0 :=
  box22836_11_gram23_run0_eq

private def box22836_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_11_gram23_run0 0 0 3 4 (154361643138759) false).map Grid.toRows)
private def box22836_11_gram23_left : Option (Grid 12) := box22836_11_gram23_leftRows.map Grid.ofRows
private theorem box22836_11_gram23_left_eq : splitChild? row22836Orientation.signs box22836_11_gram23_run0 0 0 3 4 (154361643138759) false = box22836_11_gram23_left := by decide +kernel

private def box22836_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_11_gram23_run0 0 0 3 4 (154361643138759) true).map Grid.toRows)
private def box22836_11_gram23_right : Option (Grid 12) := box22836_11_gram23_rightRows.map Grid.ofRows
private theorem box22836_11_gram23_right_eq : splitChild? row22836Orientation.signs box22836_11_gram23_run0 0 0 3 4 (154361643138759) true = box22836_11_gram23_right := by decide +kernel

private def box22836_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_11_gram23_left.bind (run row22836Orientation.signs 28 0xa3b6b375a674b7a3635276427532423164903240213042a765a3a27360723240a23042a776a4a064a573a273649073207094a04390434031))).map Grid.toRows)
private def box22836_11_gram24_run0 : Option (Grid 12) := box22836_11_gram24_run0Rows.map Grid.ofRows
private theorem box22836_11_gram24_run0_eq : (box22836_11_gram23_left.bind (run row22836Orientation.signs 28 0xa3b6b375a674b7a3635276427532423164903240213042a765a3a27360723240a23042a776a4a064a573a273649073207094a04390434031)) = box22836_11_gram24_run0 := by decide +kernel

private theorem box22836_11_gram24_run : box22836_11_gram23_left.bind (run row22836Orientation.signs 28 0xa3b6b375a674b7a3635276427532423164903240213042a765a3a27360723240a23042a776a4a064a573a273649073207094a04390434031) = box22836_11_gram24_run0 :=
  box22836_11_gram24_run0_eq

def box22836_11_gram24 : Tree 12 := .close 28 0xa3b6b375a674b7a3635276427532423164903240213042a765a3a27360723240a23042a776a4a064a573a273649073207094a04390434031
private theorem box22836_11_gram24_checked : box22836_11_gram24.checkToFrom row22836Orientation.signs (fun _ => false) box22836_11_gram23_left = true :=
  Tree.checkToFrom_close_eq box22836_11_gram24_run (by decide +kernel)

private def box22836_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_11_gram23_right.bind (run row22836Orientation.signs 32 0x906464726072704276b1423132402130321042a761b5b17571a4b7a365a3a273b173a1732173a5327532649061903240a230732073a471a4a194709442a36193a1439143a043904342314031))).map Grid.toRows)
private def box22836_11_gram25_run0 : Option (Grid 12) := box22836_11_gram25_run0Rows.map Grid.ofRows
private theorem box22836_11_gram25_run0_eq : (box22836_11_gram23_right.bind (run row22836Orientation.signs 32 0x906464726072704276b1423132402130321042a761b5b17571a4b7a365a3a273b173a1732173a5327532649061903240a230732073a471a4a194709442a36193a1439143a043904342314031)) = box22836_11_gram25_run0 := by decide +kernel

private def box22836_11_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_11_gram25_run0.bind (run row22836Orientation.signs 6 0x906464726072704276b14231))).map Grid.toRows)
private def box22836_11_gram25_run32 : Option (Grid 12) := box22836_11_gram25_run32Rows.map Grid.ofRows
private theorem box22836_11_gram25_run32_eq : (box22836_11_gram25_run0.bind (run row22836Orientation.signs 6 0x906464726072704276b14231)) = box22836_11_gram25_run32 := by decide +kernel

private theorem box22836_11_gram25_run : box22836_11_gram23_right.bind (run row22836Orientation.signs 38 0x906464726072704276b1423132402130321042a761b5b17571a4b7a365a3a273b173a1732173a5327532649061903240a230732073a471a4a194709442a36193a1439143a043904342314031) = box22836_11_gram25_run32 :=
  run_from_eq row22836Orientation.signs 32 6 0x906464726072704276b1423132402130321042a761b5b17571a4b7a365a3a273b173a1732173a5327532649061903240a230732073a471a4a194709442a36193a1439143a043904342314031 box22836_11_gram25_run0_eq (box22836_11_gram25_run32_eq)

def box22836_11_gram25 : Tree 12 := .close 38 0x906464726072704276b1423132402130321042a761b5b17571a4b7a365a3a273b173a1732173a5327532649061903240a230732073a471a4a194709442a36193a1439143a043904342314031
private theorem box22836_11_gram25_checked : box22836_11_gram25.checkToFrom row22836Orientation.signs (fun _ => false) box22836_11_gram23_right = true :=
  Tree.checkToFrom_close_eq box22836_11_gram25_run (by decide +kernel)

def box22836_11_gram23 : Tree 12 := .split 21 0xa27373207094b7a397a37320709497a37320709497a37320709497a37320709497a363a9b3a873a47394 3 4 (154361643138759) box22836_11_gram24 box22836_11_gram25
private theorem box22836_11_gram23_checked : box22836_11_gram23.checkToFrom row22836Orientation.signs (fun _ => false) box22836_11_gram21_right = true :=
  Tree.checkToFrom_split_eq box22836_11_gram23_run box22836_11_gram23_left_eq box22836_11_gram23_right_eq box22836_11_gram24_checked box22836_11_gram25_checked

def box22836_11_gram21 : Tree 12 := .split 6 0x97a1a1939143904342314031 3 10 (-41250769298402) box22836_11_gram22 box22836_11_gram23
private theorem box22836_11_gram21_checked : box22836_11_gram21.checkToFrom row22836Orientation.signs (fun _ => false) box22836_11_gram17_right = true :=
  Tree.checkToFrom_split_eq box22836_11_gram21_run box22836_11_gram21_left_eq box22836_11_gram21_right_eq box22836_11_gram22_checked box22836_11_gram23_checked

def box22836_11_gram17 : Tree 12 := .split 0 0x0 3 4 (145071589522603) box22836_11_gram18 box22836_11_gram21
private theorem box22836_11_gram17_checked : box22836_11_gram17.checkToFrom row22836Orientation.signs (fun _ => false) box22836_11_gram15_right = true :=
  Tree.checkToFrom_split_eq box22836_11_gram17_run box22836_11_gram17_left_eq box22836_11_gram17_right_eq box22836_11_gram18_checked box22836_11_gram21_checked

def box22836_11_gram15 : Tree 12 := .split 1 0x4231 3 10 (-52625166643201) box22836_11_gram16 box22836_11_gram17
private theorem box22836_11_gram15_checked : box22836_11_gram15.checkToFrom row22836Orientation.signs (fun _ => false) box22836_11_gram14_left = true :=
  Tree.checkToFrom_split_eq box22836_11_gram15_run box22836_11_gram15_left_eq box22836_11_gram15_right_eq box22836_11_gram16_checked box22836_11_gram17_checked

private def box22836_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_11_gram14_right.bind (run row22836Orientation.signs 16 0x42a7a274a24342312130321042a72185a27443818230813042a7a24380434031))).map Grid.toRows)
private def box22836_11_gram26_run0 : Option (Grid 12) := box22836_11_gram26_run0Rows.map Grid.ofRows
private theorem box22836_11_gram26_run0_eq : (box22836_11_gram14_right.bind (run row22836Orientation.signs 16 0x42a7a274a24342312130321042a72185a27443818230813042a7a24380434031)) = box22836_11_gram26_run0 := by decide +kernel

private theorem box22836_11_gram26_run : box22836_11_gram14_right.bind (run row22836Orientation.signs 16 0x42a7a274a24342312130321042a72185a27443818230813042a7a24380434031) = box22836_11_gram26_run0 :=
  box22836_11_gram26_run0_eq

def box22836_11_gram26 : Tree 12 := .close 16 0x42a7a274a24342312130321042a72185a27443818230813042a7a24380434031
private theorem box22836_11_gram26_checked : box22836_11_gram26.checkToFrom row22836Orientation.signs (fun _ => false) box22836_11_gram14_right = true :=
  Tree.checkToFrom_close_eq box22836_11_gram26_run (by decide +kernel)

def box22836_11_gram14 : Tree 12 := .split 0 0x0 3 4 (163651696754916) box22836_11_gram15 box22836_11_gram26
private theorem box22836_11_gram14_checked : box22836_11_gram14.checkToFrom row22836Orientation.signs (fun _ => false) box22836_11_gram12_right = true :=
  Tree.checkToFrom_split_eq box22836_11_gram14_run box22836_11_gram14_left_eq box22836_11_gram14_right_eq box22836_11_gram15_checked box22836_11_gram26_checked

def box22836_11_gram12 : Tree 12 := .split 18 0x213032102153213032102153213032102153213032102153213032102153213032102153 3 10 (-75373961332800) box22836_11_gram13 box22836_11_gram14
private theorem box22836_11_gram12_checked : box22836_11_gram12.checkToFrom row22836Orientation.signs (fun _ => false) box22836_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box22836_11_gram12_run box22836_11_gram12_left_eq box22836_11_gram12_right_eq box22836_11_gram13_checked box22836_11_gram14_checked

def box22836_11_gram0 : Tree 12 := .split 7 0xa3b8b3a8a3b85481438173514390 3 4 (126491482290291) box22836_11_gram1 box22836_11_gram12
private theorem box22836_11_gram0_checked : box22836_11_gram0.checkToFrom row22836Orientation.signs (fun _ => false) box22836_11_start = true :=
  Tree.checkToFrom_split_eq box22836_11_gram0_run box22836_11_gram0_left_eq box22836_11_gram0_right_eq box22836_11_gram1_checked box22836_11_gram12_checked

def box22836_11 : CoherenceTree 12 := .box box22836_11_gram0

theorem box22836_11_checked : box22836_11.withAngles row22836Pattern row22836Orientation.signs row22836Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22836Pattern) (s := row22836Orientation.signs) (cuts := row22836Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box22836_11_gram0)
    box22836_11_start_eq box22836_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
