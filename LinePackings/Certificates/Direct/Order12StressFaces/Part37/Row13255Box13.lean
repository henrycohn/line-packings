module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13255Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13255Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13255 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13255_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13255Pattern row13255Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box13255_13_start : Option (Grid 12) := box13255_13_startRows.map Grid.ofRows
private theorem box13255_13_start_eq : (some (angleStart row13255Pattern row13255Cuts (208959985835573, 209329421742506))) = box13255_13_start := by decide +kernel

private def box13255_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_13_start.bind (run row13255Orientation.signs 10 0x6371612021303210213032102130321061a761a4))).map Grid.toRows)
private def box13255_13_gram0_run0 : Option (Grid 12) := box13255_13_gram0_run0Rows.map Grid.ofRows
private theorem box13255_13_gram0_run0_eq : (box13255_13_start.bind (run row13255Orientation.signs 10 0x6371612021303210213032102130321061a761a4)) = box13255_13_gram0_run0 := by decide +kernel

private theorem box13255_13_gram0_run : box13255_13_start.bind (run row13255Orientation.signs 10 0x6371612021303210213032102130321061a761a4) = box13255_13_gram0_run0 :=
  box13255_13_gram0_run0_eq

private def box13255_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_13_gram0_run0 0 0 4 7 (-130360724871544) false).map Grid.toRows)
private def box13255_13_gram0_left : Option (Grid 12) := box13255_13_gram0_leftRows.map Grid.ofRows
private theorem box13255_13_gram0_left_eq : splitChild? row13255Orientation.signs box13255_13_gram0_run0 0 0 4 7 (-130360724871544) false = box13255_13_gram0_left := by decide +kernel

private def box13255_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_13_gram0_run0 0 0 4 7 (-130360724871544) true).map Grid.toRows)
private def box13255_13_gram0_right : Option (Grid 12) := box13255_13_gram0_rightRows.map Grid.ofRows
private theorem box13255_13_gram0_right_eq : splitChild? row13255Orientation.signs box13255_13_gram0_run0 0 0 4 7 (-130360724871544) true = box13255_13_gram0_right := by decide +kernel

private theorem box13255_13_gram1_run : box13255_13_gram0_left.bind (run row13255Orientation.signs 0 0x0) = box13255_13_gram0_left :=
  run_from_zero row13255Orientation.signs 0 box13255_13_gram0_left

private def box13255_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_13_gram0_left 0 0 3 4 (72090623409845) false).map Grid.toRows)
private def box13255_13_gram1_left : Option (Grid 12) := box13255_13_gram1_leftRows.map Grid.ofRows
private theorem box13255_13_gram1_left_eq : splitChild? row13255Orientation.signs box13255_13_gram0_left 0 0 3 4 (72090623409845) false = box13255_13_gram1_left := by decide +kernel

private def box13255_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_13_gram0_left 0 0 3 4 (72090623409845) true).map Grid.toRows)
private def box13255_13_gram1_right : Option (Grid 12) := box13255_13_gram1_rightRows.map Grid.ofRows
private theorem box13255_13_gram1_right_eq : splitChild? row13255Orientation.signs box13255_13_gram0_left 0 0 3 4 (72090623409845) true = box13255_13_gram1_right := by decide +kernel

private theorem box13255_13_gram2_run : box13255_13_gram1_left.bind (run row13255Orientation.signs 0 0x0) = box13255_13_gram1_left :=
  run_from_zero row13255Orientation.signs 0 box13255_13_gram1_left

private def box13255_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_13_gram1_left 0 0 4 7 (-169845073307025) false).map Grid.toRows)
private def box13255_13_gram2_left : Option (Grid 12) := box13255_13_gram2_leftRows.map Grid.ofRows
private theorem box13255_13_gram2_left_eq : splitChild? row13255Orientation.signs box13255_13_gram1_left 0 0 4 7 (-169845073307025) false = box13255_13_gram2_left := by decide +kernel

private def box13255_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_13_gram1_left 0 0 4 7 (-169845073307025) true).map Grid.toRows)
private def box13255_13_gram2_right : Option (Grid 12) := box13255_13_gram2_rightRows.map Grid.ofRows
private theorem box13255_13_gram2_right_eq : splitChild? row13255Orientation.signs box13255_13_gram1_left 0 0 4 7 (-169845073307025) true = box13255_13_gram2_right := by decide +kernel

private def box13255_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_13_gram2_left.bind (run row13255Orientation.signs 1 0x7041))).map Grid.toRows)
private def box13255_13_gram3_run0 : Option (Grid 12) := box13255_13_gram3_run0Rows.map Grid.ofRows
private theorem box13255_13_gram3_run0_eq : (box13255_13_gram2_left.bind (run row13255Orientation.signs 1 0x7041)) = box13255_13_gram3_run0 := by decide +kernel

private theorem box13255_13_gram3_run : box13255_13_gram2_left.bind (run row13255Orientation.signs 1 0x7041) = box13255_13_gram3_run0 :=
  box13255_13_gram3_run0_eq

def box13255_13_gram3 : Tree 12 := .close 1 0x7041
private theorem box13255_13_gram3_checked : box13255_13_gram3.checkToFrom row13255Orientation.signs (fun _ => false) box13255_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box13255_13_gram3_run (by decide +kernel)

private def box13255_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_13_gram2_right.bind (run row13255Orientation.signs 4 0x96ba64a7ba749674))).map Grid.toRows)
private def box13255_13_gram4_run0 : Option (Grid 12) := box13255_13_gram4_run0Rows.map Grid.ofRows
private theorem box13255_13_gram4_run0_eq : (box13255_13_gram2_right.bind (run row13255Orientation.signs 4 0x96ba64a7ba749674)) = box13255_13_gram4_run0 := by decide +kernel

private theorem box13255_13_gram4_run : box13255_13_gram2_right.bind (run row13255Orientation.signs 4 0x96ba64a7ba749674) = box13255_13_gram4_run0 :=
  box13255_13_gram4_run0_eq

private def box13255_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_13_gram4_run0 0 0 3 4 (50434492834277) false).map Grid.toRows)
private def box13255_13_gram4_left : Option (Grid 12) := box13255_13_gram4_leftRows.map Grid.ofRows
private theorem box13255_13_gram4_left_eq : splitChild? row13255Orientation.signs box13255_13_gram4_run0 0 0 3 4 (50434492834277) false = box13255_13_gram4_left := by decide +kernel

private def box13255_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_13_gram4_run0 0 0 3 4 (50434492834277) true).map Grid.toRows)
private def box13255_13_gram4_right : Option (Grid 12) := box13255_13_gram4_rightRows.map Grid.ofRows
private theorem box13255_13_gram4_right_eq : splitChild? row13255Orientation.signs box13255_13_gram4_run0 0 0 3 4 (50434492834277) true = box13255_13_gram4_right := by decide +kernel

private def box13255_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_13_gram4_left.bind (run row13255Orientation.signs 10 0xa1949143b0439043904193a4b3649143b0414031))).map Grid.toRows)
private def box13255_13_gram5_run0 : Option (Grid 12) := box13255_13_gram5_run0Rows.map Grid.ofRows
private theorem box13255_13_gram5_run0_eq : (box13255_13_gram4_left.bind (run row13255Orientation.signs 10 0xa1949143b0439043904193a4b3649143b0414031)) = box13255_13_gram5_run0 := by decide +kernel

private theorem box13255_13_gram5_run : box13255_13_gram4_left.bind (run row13255Orientation.signs 10 0xa1949143b0439043904193a4b3649143b0414031) = box13255_13_gram5_run0 :=
  box13255_13_gram5_run0_eq

private def box13255_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_13_gram5_run0 0 0 4 7 (-150102899089285) false).map Grid.toRows)
private def box13255_13_gram5_left : Option (Grid 12) := box13255_13_gram5_leftRows.map Grid.ofRows
private theorem box13255_13_gram5_left_eq : splitChild? row13255Orientation.signs box13255_13_gram5_run0 0 0 4 7 (-150102899089285) false = box13255_13_gram5_left := by decide +kernel

private def box13255_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_13_gram5_run0 0 0 4 7 (-150102899089285) true).map Grid.toRows)
private def box13255_13_gram5_right : Option (Grid 12) := box13255_13_gram5_rightRows.map Grid.ofRows
private theorem box13255_13_gram5_right_eq : splitChild? row13255Orientation.signs box13255_13_gram5_run0 0 0 4 7 (-150102899089285) true = box13255_13_gram5_right := by decide +kernel

private def box13255_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_13_gram5_left.bind (run row13255Orientation.signs 13 0x76a1613063106194604396ba60b9b6a764a7b9a4ba7463747143))).map Grid.toRows)
private def box13255_13_gram6_run0 : Option (Grid 12) := box13255_13_gram6_run0Rows.map Grid.ofRows
private theorem box13255_13_gram6_run0_eq : (box13255_13_gram5_left.bind (run row13255Orientation.signs 13 0x76a1613063106194604396ba60b9b6a764a7b9a4ba7463747143)) = box13255_13_gram6_run0 := by decide +kernel

private theorem box13255_13_gram6_run : box13255_13_gram5_left.bind (run row13255Orientation.signs 13 0x76a1613063106194604396ba60b9b6a764a7b9a4ba7463747143) = box13255_13_gram6_run0 :=
  box13255_13_gram6_run0_eq

def box13255_13_gram6 : Tree 12 := .close 13 0x76a1613063106194604396ba60b9b6a764a7b9a4ba7463747143
private theorem box13255_13_gram6_checked : box13255_13_gram6.checkToFrom row13255Orientation.signs (fun _ => false) box13255_13_gram5_left = true :=
  Tree.checkToFrom_close_eq box13255_13_gram6_run (by decide +kernel)

private def box13255_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_13_gram5_right.bind (run row13255Orientation.signs 16 0x70a6a07670a370636043a03163106374a064604360b9b6a764a7b9a4ba746374))).map Grid.toRows)
private def box13255_13_gram7_run0 : Option (Grid 12) := box13255_13_gram7_run0Rows.map Grid.ofRows
private theorem box13255_13_gram7_run0_eq : (box13255_13_gram5_right.bind (run row13255Orientation.signs 16 0x70a6a07670a370636043a03163106374a064604360b9b6a764a7b9a4ba746374)) = box13255_13_gram7_run0 := by decide +kernel

private theorem box13255_13_gram7_run : box13255_13_gram5_right.bind (run row13255Orientation.signs 16 0x70a6a07670a370636043a03163106374a064604360b9b6a764a7b9a4ba746374) = box13255_13_gram7_run0 :=
  box13255_13_gram7_run0_eq

def box13255_13_gram7 : Tree 12 := .close 16 0x70a6a07670a370636043a03163106374a064604360b9b6a764a7b9a4ba746374
private theorem box13255_13_gram7_checked : box13255_13_gram7.checkToFrom row13255Orientation.signs (fun _ => false) box13255_13_gram5_right = true :=
  Tree.checkToFrom_close_eq box13255_13_gram7_run (by decide +kernel)

def box13255_13_gram5 : Tree 12 := .split 10 0xa1949143b0439043904193a4b3649143b0414031 4 7 (-150102899089285) box13255_13_gram6 box13255_13_gram7
private theorem box13255_13_gram5_checked : box13255_13_gram5.checkToFrom row13255Orientation.signs (fun _ => false) box13255_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box13255_13_gram5_run box13255_13_gram5_left_eq box13255_13_gram5_right_eq box13255_13_gram6_checked box13255_13_gram7_checked

private def box13255_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_13_gram4_right.bind (run row13255Orientation.signs 12 0x30644063604363406073634070a36073a0437043a0414031))).map Grid.toRows)
private def box13255_13_gram8_run0 : Option (Grid 12) := box13255_13_gram8_run0Rows.map Grid.ofRows
private theorem box13255_13_gram8_run0_eq : (box13255_13_gram4_right.bind (run row13255Orientation.signs 12 0x30644063604363406073634070a36073a0437043a0414031)) = box13255_13_gram8_run0 := by decide +kernel

private theorem box13255_13_gram8_run : box13255_13_gram4_right.bind (run row13255Orientation.signs 12 0x30644063604363406073634070a36073a0437043a0414031) = box13255_13_gram8_run0 :=
  box13255_13_gram8_run0_eq

def box13255_13_gram8 : Tree 12 := .close 12 0x30644063604363406073634070a36073a0437043a0414031
private theorem box13255_13_gram8_checked : box13255_13_gram8.checkToFrom row13255Orientation.signs (fun _ => false) box13255_13_gram4_right = true :=
  Tree.checkToFrom_close_eq box13255_13_gram8_run (by decide +kernel)

def box13255_13_gram4 : Tree 12 := .split 4 0x96ba64a7ba749674 3 4 (50434492834277) box13255_13_gram5 box13255_13_gram8
private theorem box13255_13_gram4_checked : box13255_13_gram4.checkToFrom row13255Orientation.signs (fun _ => false) box13255_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box13255_13_gram4_run box13255_13_gram4_left_eq box13255_13_gram4_right_eq box13255_13_gram5_checked box13255_13_gram8_checked

def box13255_13_gram2 : Tree 12 := .split 0 0x0 4 7 (-169845073307025) box13255_13_gram3 box13255_13_gram4
private theorem box13255_13_gram2_checked : box13255_13_gram2.checkToFrom row13255Orientation.signs (fun _ => false) box13255_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box13255_13_gram2_run box13255_13_gram2_left_eq box13255_13_gram2_right_eq box13255_13_gram3_checked box13255_13_gram4_checked

private def box13255_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_13_gram1_right.bind (run row13255Orientation.signs 1 0x7043))).map Grid.toRows)
private def box13255_13_gram9_run0 : Option (Grid 12) := box13255_13_gram9_run0Rows.map Grid.ofRows
private theorem box13255_13_gram9_run0_eq : (box13255_13_gram1_right.bind (run row13255Orientation.signs 1 0x7043)) = box13255_13_gram9_run0 := by decide +kernel

private theorem box13255_13_gram9_run : box13255_13_gram1_right.bind (run row13255Orientation.signs 1 0x7043) = box13255_13_gram9_run0 :=
  box13255_13_gram9_run0_eq

def box13255_13_gram9 : Tree 12 := .close 1 0x7043
private theorem box13255_13_gram9_checked : box13255_13_gram9.checkToFrom row13255Orientation.signs (fun _ => false) box13255_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box13255_13_gram9_run (by decide +kernel)

def box13255_13_gram1 : Tree 12 := .split 0 0x0 3 4 (72090623409845) box13255_13_gram2 box13255_13_gram9
private theorem box13255_13_gram1_checked : box13255_13_gram1.checkToFrom row13255Orientation.signs (fun _ => false) box13255_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box13255_13_gram1_run box13255_13_gram1_left_eq box13255_13_gram1_right_eq box13255_13_gram2_checked box13255_13_gram9_checked

private theorem box13255_13_gram10_run : box13255_13_gram0_right.bind (run row13255Orientation.signs 0 0x0) = box13255_13_gram0_right :=
  run_from_zero row13255Orientation.signs 0 box13255_13_gram0_right

private def box13255_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_13_gram0_right 0 0 3 4 (106621582663499) false).map Grid.toRows)
private def box13255_13_gram10_left : Option (Grid 12) := box13255_13_gram10_leftRows.map Grid.ofRows
private theorem box13255_13_gram10_left_eq : splitChild? row13255Orientation.signs box13255_13_gram0_right 0 0 3 4 (106621582663499) false = box13255_13_gram10_left := by decide +kernel

private def box13255_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_13_gram0_right 0 0 3 4 (106621582663499) true).map Grid.toRows)
private def box13255_13_gram10_right : Option (Grid 12) := box13255_13_gram10_rightRows.map Grid.ofRows
private theorem box13255_13_gram10_right_eq : splitChild? row13255Orientation.signs box13255_13_gram0_right 0 0 3 4 (106621582663499) true = box13255_13_gram10_right := by decide +kernel

private theorem box13255_13_gram11_run : box13255_13_gram10_left.bind (run row13255Orientation.signs 0 0x0) = box13255_13_gram10_left :=
  run_from_zero row13255Orientation.signs 0 box13255_13_gram10_left

private def box13255_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_13_gram10_left 0 0 4 7 (-90876376436063) false).map Grid.toRows)
private def box13255_13_gram11_left : Option (Grid 12) := box13255_13_gram11_leftRows.map Grid.ofRows
private theorem box13255_13_gram11_left_eq : splitChild? row13255Orientation.signs box13255_13_gram10_left 0 0 4 7 (-90876376436063) false = box13255_13_gram11_left := by decide +kernel

private def box13255_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_13_gram10_left 0 0 4 7 (-90876376436063) true).map Grid.toRows)
private def box13255_13_gram11_right : Option (Grid 12) := box13255_13_gram11_rightRows.map Grid.ofRows
private theorem box13255_13_gram11_right_eq : splitChild? row13255Orientation.signs box13255_13_gram10_left 0 0 4 7 (-90876376436063) true = box13255_13_gram11_right := by decide +kernel

private def box13255_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_13_gram11_left.bind (run row13255Orientation.signs 1 0x64a7))).map Grid.toRows)
private def box13255_13_gram12_run0 : Option (Grid 12) := box13255_13_gram12_run0Rows.map Grid.ofRows
private theorem box13255_13_gram12_run0_eq : (box13255_13_gram11_left.bind (run row13255Orientation.signs 1 0x64a7)) = box13255_13_gram12_run0 := by decide +kernel

private theorem box13255_13_gram12_run : box13255_13_gram11_left.bind (run row13255Orientation.signs 1 0x64a7) = box13255_13_gram12_run0 :=
  box13255_13_gram12_run0_eq

private def box13255_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_13_gram12_run0 0 0 3 4 (67699972461104) false).map Grid.toRows)
private def box13255_13_gram12_left : Option (Grid 12) := box13255_13_gram12_leftRows.map Grid.ofRows
private theorem box13255_13_gram12_left_eq : splitChild? row13255Orientation.signs box13255_13_gram12_run0 0 0 3 4 (67699972461104) false = box13255_13_gram12_left := by decide +kernel

private def box13255_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_13_gram12_run0 0 0 3 4 (67699972461104) true).map Grid.toRows)
private def box13255_13_gram12_right : Option (Grid 12) := box13255_13_gram12_rightRows.map Grid.ofRows
private theorem box13255_13_gram12_right_eq : splitChild? row13255Orientation.signs box13255_13_gram12_run0 0 0 3 4 (67699972461104) true = box13255_13_gram12_right := by decide +kernel

private def box13255_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_13_gram12_left.bind (run row13255Orientation.signs 2 0x914393a4))).map Grid.toRows)
private def box13255_13_gram13_run0 : Option (Grid 12) := box13255_13_gram13_run0Rows.map Grid.ofRows
private theorem box13255_13_gram13_run0_eq : (box13255_13_gram12_left.bind (run row13255Orientation.signs 2 0x914393a4)) = box13255_13_gram13_run0 := by decide +kernel

private theorem box13255_13_gram13_run : box13255_13_gram12_left.bind (run row13255Orientation.signs 2 0x914393a4) = box13255_13_gram13_run0 :=
  box13255_13_gram13_run0_eq

private def box13255_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_13_gram13_run0 0 0 4 7 (-110618550653804) false).map Grid.toRows)
private def box13255_13_gram13_left : Option (Grid 12) := box13255_13_gram13_leftRows.map Grid.ofRows
private theorem box13255_13_gram13_left_eq : splitChild? row13255Orientation.signs box13255_13_gram13_run0 0 0 4 7 (-110618550653804) false = box13255_13_gram13_left := by decide +kernel

private def box13255_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_13_gram13_run0 0 0 4 7 (-110618550653804) true).map Grid.toRows)
private def box13255_13_gram13_right : Option (Grid 12) := box13255_13_gram13_rightRows.map Grid.ofRows
private theorem box13255_13_gram13_right_eq : splitChild? row13255Orientation.signs box13255_13_gram13_run0 0 0 4 7 (-110618550653804) true = box13255_13_gram13_right := by decide +kernel

private def box13255_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_13_gram13_left.bind (run row13255Orientation.signs 7 0x9674b6a764a7b9a497a4b3a4ba74))).map Grid.toRows)
private def box13255_13_gram14_run0 : Option (Grid 12) := box13255_13_gram14_run0Rows.map Grid.ofRows
private theorem box13255_13_gram14_run0_eq : (box13255_13_gram13_left.bind (run row13255Orientation.signs 7 0x9674b6a764a7b9a497a4b3a4ba74)) = box13255_13_gram14_run0 := by decide +kernel

private theorem box13255_13_gram14_run : box13255_13_gram13_left.bind (run row13255Orientation.signs 7 0x9674b6a764a7b9a497a4b3a4ba74) = box13255_13_gram14_run0 :=
  box13255_13_gram14_run0_eq

private def box13255_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_13_gram14_run0 0 0 3 4 (48239167359907) false).map Grid.toRows)
private def box13255_13_gram14_left : Option (Grid 12) := box13255_13_gram14_leftRows.map Grid.ofRows
private theorem box13255_13_gram14_left_eq : splitChild? row13255Orientation.signs box13255_13_gram14_run0 0 0 3 4 (48239167359907) false = box13255_13_gram14_left := by decide +kernel

private def box13255_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_13_gram14_run0 0 0 3 4 (48239167359907) true).map Grid.toRows)
private def box13255_13_gram14_right : Option (Grid 12) := box13255_13_gram14_rightRows.map Grid.ofRows
private theorem box13255_13_gram14_right_eq : splitChild? row13255Orientation.signs box13255_13_gram14_run0 0 0 3 4 (48239167359907) true = box13255_13_gram14_right := by decide +kernel

private def box13255_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_13_gram14_left.bind (run row13255Orientation.signs 9 0x76a1613060b96374b0439043b04190414031))).map Grid.toRows)
private def box13255_13_gram15_run0 : Option (Grid 12) := box13255_13_gram15_run0Rows.map Grid.ofRows
private theorem box13255_13_gram15_run0_eq : (box13255_13_gram14_left.bind (run row13255Orientation.signs 9 0x76a1613060b96374b0439043b04190414031)) = box13255_13_gram15_run0 := by decide +kernel

private theorem box13255_13_gram15_run : box13255_13_gram14_left.bind (run row13255Orientation.signs 9 0x76a1613060b96374b0439043b04190414031) = box13255_13_gram15_run0 :=
  box13255_13_gram15_run0_eq

def box13255_13_gram15 : Tree 12 := .close 9 0x76a1613060b96374b0439043b04190414031
private theorem box13255_13_gram15_checked : box13255_13_gram15.checkToFrom row13255Orientation.signs (fun _ => false) box13255_13_gram14_left = true :=
  Tree.checkToFrom_close_eq box13255_13_gram15_run (by decide +kernel)

private def box13255_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_13_gram14_right.bind (run row13255Orientation.signs 9 0x6043634060b990b4b064b043b04190414031))).map Grid.toRows)
private def box13255_13_gram16_run0 : Option (Grid 12) := box13255_13_gram16_run0Rows.map Grid.ofRows
private theorem box13255_13_gram16_run0_eq : (box13255_13_gram14_right.bind (run row13255Orientation.signs 9 0x6043634060b990b4b064b043b04190414031)) = box13255_13_gram16_run0 := by decide +kernel

private theorem box13255_13_gram16_run : box13255_13_gram14_right.bind (run row13255Orientation.signs 9 0x6043634060b990b4b064b043b04190414031) = box13255_13_gram16_run0 :=
  box13255_13_gram16_run0_eq

def box13255_13_gram16 : Tree 12 := .close 9 0x6043634060b990b4b064b043b04190414031
private theorem box13255_13_gram16_checked : box13255_13_gram16.checkToFrom row13255Orientation.signs (fun _ => false) box13255_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box13255_13_gram16_run (by decide +kernel)

def box13255_13_gram14 : Tree 12 := .split 7 0x9674b6a764a7b9a497a4b3a4ba74 3 4 (48239167359907) box13255_13_gram15 box13255_13_gram16
private theorem box13255_13_gram14_checked : box13255_13_gram14.checkToFrom row13255Orientation.signs (fun _ => false) box13255_13_gram13_left = true :=
  Tree.checkToFrom_split_eq box13255_13_gram14_run box13255_13_gram14_left_eq box13255_13_gram14_right_eq box13255_13_gram15_checked box13255_13_gram16_checked

private def box13255_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_13_gram13_right.bind (run row13255Orientation.signs 10 0x106363716031613061a7a1946374917464a797a4))).map Grid.toRows)
private def box13255_13_gram17_run0 : Option (Grid 12) := box13255_13_gram17_run0Rows.map Grid.ofRows
private theorem box13255_13_gram17_run0_eq : (box13255_13_gram13_right.bind (run row13255Orientation.signs 10 0x106363716031613061a7a1946374917464a797a4)) = box13255_13_gram17_run0 := by decide +kernel

private theorem box13255_13_gram17_run : box13255_13_gram13_right.bind (run row13255Orientation.signs 10 0x106363716031613061a7a1946374917464a797a4) = box13255_13_gram17_run0 :=
  box13255_13_gram17_run0_eq

def box13255_13_gram17 : Tree 12 := .close 10 0x106363716031613061a7a1946374917464a797a4
private theorem box13255_13_gram17_checked : box13255_13_gram17.checkToFrom row13255Orientation.signs (fun _ => false) box13255_13_gram13_right = true :=
  Tree.checkToFrom_close_eq box13255_13_gram17_run (by decide +kernel)

def box13255_13_gram13 : Tree 12 := .split 2 0x914393a4 4 7 (-110618550653804) box13255_13_gram14 box13255_13_gram17
private theorem box13255_13_gram13_checked : box13255_13_gram13.checkToFrom row13255Orientation.signs (fun _ => false) box13255_13_gram12_left = true :=
  Tree.checkToFrom_split_eq box13255_13_gram13_run box13255_13_gram13_left_eq box13255_13_gram13_right_eq box13255_13_gram14_checked box13255_13_gram17_checked

private def box13255_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_13_gram12_right.bind (run row13255Orientation.signs 15 0x6370634060a770a6a0766073634070646073634070a360a1a031a0414031))).map Grid.toRows)
private def box13255_13_gram18_run0 : Option (Grid 12) := box13255_13_gram18_run0Rows.map Grid.ofRows
private theorem box13255_13_gram18_run0_eq : (box13255_13_gram12_right.bind (run row13255Orientation.signs 15 0x6370634060a770a6a0766073634070646073634070a360a1a031a0414031)) = box13255_13_gram18_run0 := by decide +kernel

private theorem box13255_13_gram18_run : box13255_13_gram12_right.bind (run row13255Orientation.signs 15 0x6370634060a770a6a0766073634070646073634070a360a1a031a0414031) = box13255_13_gram18_run0 :=
  box13255_13_gram18_run0_eq

def box13255_13_gram18 : Tree 12 := .close 15 0x6370634060a770a6a0766073634070646073634070a360a1a031a0414031
private theorem box13255_13_gram18_checked : box13255_13_gram18.checkToFrom row13255Orientation.signs (fun _ => false) box13255_13_gram12_right = true :=
  Tree.checkToFrom_close_eq box13255_13_gram18_run (by decide +kernel)

def box13255_13_gram12 : Tree 12 := .split 1 0x64a7 3 4 (67699972461104) box13255_13_gram13 box13255_13_gram18
private theorem box13255_13_gram12_checked : box13255_13_gram12.checkToFrom row13255Orientation.signs (fun _ => false) box13255_13_gram11_left = true :=
  Tree.checkToFrom_split_eq box13255_13_gram12_run box13255_13_gram12_left_eq box13255_13_gram12_right_eq box13255_13_gram13_checked box13255_13_gram18_checked

private def box13255_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_13_gram11_right.bind (run row13255Orientation.signs 13 0x637186a961b4b1949674b174917474b964b7b6a797b4b9a4ba74))).map Grid.toRows)
private def box13255_13_gram19_run0 : Option (Grid 12) := box13255_13_gram19_run0Rows.map Grid.ofRows
private theorem box13255_13_gram19_run0_eq : (box13255_13_gram11_right.bind (run row13255Orientation.signs 13 0x637186a961b4b1949674b174917474b964b7b6a797b4b9a4ba74)) = box13255_13_gram19_run0 := by decide +kernel

private theorem box13255_13_gram19_run : box13255_13_gram11_right.bind (run row13255Orientation.signs 13 0x637186a961b4b1949674b174917474b964b7b6a797b4b9a4ba74) = box13255_13_gram19_run0 :=
  box13255_13_gram19_run0_eq

private def box13255_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_13_gram19_run0 0 0 3 4 (67699972461104) false).map Grid.toRows)
private def box13255_13_gram19_left : Option (Grid 12) := box13255_13_gram19_leftRows.map Grid.ofRows
private theorem box13255_13_gram19_left_eq : splitChild? row13255Orientation.signs box13255_13_gram19_run0 0 0 3 4 (67699972461104) false = box13255_13_gram19_left := by decide +kernel

private def box13255_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_13_gram19_run0 0 0 3 4 (67699972461104) true).map Grid.toRows)
private def box13255_13_gram19_right : Option (Grid 12) := box13255_13_gram19_rightRows.map Grid.ofRows
private theorem box13255_13_gram19_right_eq : splitChild? row13255Orientation.signs box13255_13_gram19_run0 0 0 3 4 (67699972461104) true = box13255_13_gram19_right := by decide +kernel

private def box13255_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_13_gram19_left.bind (run row13255Orientation.signs 2 0x97439341))).map Grid.toRows)
private def box13255_13_gram20_run0 : Option (Grid 12) := box13255_13_gram20_run0Rows.map Grid.ofRows
private theorem box13255_13_gram20_run0_eq : (box13255_13_gram19_left.bind (run row13255Orientation.signs 2 0x97439341)) = box13255_13_gram20_run0 := by decide +kernel

private theorem box13255_13_gram20_run : box13255_13_gram19_left.bind (run row13255Orientation.signs 2 0x97439341) = box13255_13_gram20_run0 :=
  box13255_13_gram20_run0_eq

def box13255_13_gram20 : Tree 12 := .close 2 0x97439341
private theorem box13255_13_gram20_checked : box13255_13_gram20.checkToFrom row13255Orientation.signs (fun _ => false) box13255_13_gram19_left = true :=
  Tree.checkToFrom_close_eq box13255_13_gram20_run (by decide +kernel)

private def box13255_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_13_gram19_right.bind (run row13255Orientation.signs 9 0x864086306430631084a960b4b043b0414031))).map Grid.toRows)
private def box13255_13_gram21_run0 : Option (Grid 12) := box13255_13_gram21_run0Rows.map Grid.ofRows
private theorem box13255_13_gram21_run0_eq : (box13255_13_gram19_right.bind (run row13255Orientation.signs 9 0x864086306430631084a960b4b043b0414031)) = box13255_13_gram21_run0 := by decide +kernel

private theorem box13255_13_gram21_run : box13255_13_gram19_right.bind (run row13255Orientation.signs 9 0x864086306430631084a960b4b043b0414031) = box13255_13_gram21_run0 :=
  box13255_13_gram21_run0_eq

def box13255_13_gram21 : Tree 12 := .close 9 0x864086306430631084a960b4b043b0414031
private theorem box13255_13_gram21_checked : box13255_13_gram21.checkToFrom row13255Orientation.signs (fun _ => false) box13255_13_gram19_right = true :=
  Tree.checkToFrom_close_eq box13255_13_gram21_run (by decide +kernel)

def box13255_13_gram19 : Tree 12 := .split 13 0x637186a961b4b1949674b174917474b964b7b6a797b4b9a4ba74 3 4 (67699972461104) box13255_13_gram20 box13255_13_gram21
private theorem box13255_13_gram19_checked : box13255_13_gram19.checkToFrom row13255Orientation.signs (fun _ => false) box13255_13_gram11_right = true :=
  Tree.checkToFrom_split_eq box13255_13_gram19_run box13255_13_gram19_left_eq box13255_13_gram19_right_eq box13255_13_gram20_checked box13255_13_gram21_checked

def box13255_13_gram11 : Tree 12 := .split 0 0x0 4 7 (-90876376436063) box13255_13_gram12 box13255_13_gram19
private theorem box13255_13_gram11_checked : box13255_13_gram11.checkToFrom row13255Orientation.signs (fun _ => false) box13255_13_gram10_left = true :=
  Tree.checkToFrom_split_eq box13255_13_gram11_run box13255_13_gram11_left_eq box13255_13_gram11_right_eq box13255_13_gram12_checked box13255_13_gram19_checked

private def box13255_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_13_gram10_right.bind (run row13255Orientation.signs 1 0x3041))).map Grid.toRows)
private def box13255_13_gram22_run0 : Option (Grid 12) := box13255_13_gram22_run0Rows.map Grid.ofRows
private theorem box13255_13_gram22_run0_eq : (box13255_13_gram10_right.bind (run row13255Orientation.signs 1 0x3041)) = box13255_13_gram22_run0 := by decide +kernel

private theorem box13255_13_gram22_run : box13255_13_gram10_right.bind (run row13255Orientation.signs 1 0x3041) = box13255_13_gram22_run0 :=
  box13255_13_gram22_run0_eq

def box13255_13_gram22 : Tree 12 := .close 1 0x3041
private theorem box13255_13_gram22_checked : box13255_13_gram22.checkToFrom row13255Orientation.signs (fun _ => false) box13255_13_gram10_right = true :=
  Tree.checkToFrom_close_eq box13255_13_gram22_run (by decide +kernel)

def box13255_13_gram10 : Tree 12 := .split 0 0x0 3 4 (106621582663499) box13255_13_gram11 box13255_13_gram22
private theorem box13255_13_gram10_checked : box13255_13_gram10.checkToFrom row13255Orientation.signs (fun _ => false) box13255_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box13255_13_gram10_run box13255_13_gram10_left_eq box13255_13_gram10_right_eq box13255_13_gram11_checked box13255_13_gram22_checked

def box13255_13_gram0 : Tree 12 := .split 10 0x6371612021303210213032102130321061a761a4 4 7 (-130360724871544) box13255_13_gram1 box13255_13_gram10
private theorem box13255_13_gram0_checked : box13255_13_gram0.checkToFrom row13255Orientation.signs (fun _ => false) box13255_13_start = true :=
  Tree.checkToFrom_split_eq box13255_13_gram0_run box13255_13_gram0_left_eq box13255_13_gram0_right_eq box13255_13_gram1_checked box13255_13_gram10_checked

def box13255_13 : CoherenceTree 12 := .box box13255_13_gram0

theorem box13255_13_checked : box13255_13.withAngles row13255Pattern row13255Orientation.signs row13255Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13255Pattern) (s := row13255Orientation.signs) (cuts := row13255Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box13255_13_gram0)
    box13255_13_start_eq box13255_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
