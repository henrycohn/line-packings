module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13255Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13255Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13255 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13255_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13255Pattern row13255Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box13255_14_start : Option (Grid 12) := box13255_14_startRows.map Grid.ofRows
private theorem box13255_14_start_eq : (some (angleStart row13255Pattern row13255Cuts (209329421742506, 209698857649439))) = box13255_14_start := by decide +kernel

private def box13255_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_14_start.bind (run row13255Orientation.signs 14 0x6371213061203210213032102130321084a961a761a4a08321303210))).map Grid.toRows)
private def box13255_14_gram0_run0 : Option (Grid 12) := box13255_14_gram0_run0Rows.map Grid.ofRows
private theorem box13255_14_gram0_run0_eq : (box13255_14_start.bind (run row13255Orientation.signs 14 0x6371213061203210213032102130321084a961a761a4a08321303210)) = box13255_14_gram0_run0 := by decide +kernel

private theorem box13255_14_gram0_run : box13255_14_start.bind (run row13255Orientation.signs 14 0x6371213061203210213032102130321084a961a761a4a08321303210) = box13255_14_gram0_run0 :=
  box13255_14_gram0_run0_eq

private def box13255_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_14_gram0_run0 0 0 4 7 (-130934955505240) false).map Grid.toRows)
private def box13255_14_gram0_left : Option (Grid 12) := box13255_14_gram0_leftRows.map Grid.ofRows
private theorem box13255_14_gram0_left_eq : splitChild? row13255Orientation.signs box13255_14_gram0_run0 0 0 4 7 (-130934955505240) false = box13255_14_gram0_left := by decide +kernel

private def box13255_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_14_gram0_run0 0 0 4 7 (-130934955505240) true).map Grid.toRows)
private def box13255_14_gram0_right : Option (Grid 12) := box13255_14_gram0_rightRows.map Grid.ofRows
private theorem box13255_14_gram0_right_eq : splitChild? row13255Orientation.signs box13255_14_gram0_run0 0 0 4 7 (-130934955505240) true = box13255_14_gram0_right := by decide +kernel

private theorem box13255_14_gram1_run : box13255_14_gram0_left.bind (run row13255Orientation.signs 0 0x0) = box13255_14_gram0_left :=
  run_from_zero row13255Orientation.signs 0 box13255_14_gram0_left

private def box13255_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_14_gram0_left 0 0 3 4 (72054895415984) false).map Grid.toRows)
private def box13255_14_gram1_left : Option (Grid 12) := box13255_14_gram1_leftRows.map Grid.ofRows
private theorem box13255_14_gram1_left_eq : splitChild? row13255Orientation.signs box13255_14_gram0_left 0 0 3 4 (72054895415984) false = box13255_14_gram1_left := by decide +kernel

private def box13255_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_14_gram0_left 0 0 3 4 (72054895415984) true).map Grid.toRows)
private def box13255_14_gram1_right : Option (Grid 12) := box13255_14_gram1_rightRows.map Grid.ofRows
private theorem box13255_14_gram1_right_eq : splitChild? row13255Orientation.signs box13255_14_gram0_left 0 0 3 4 (72054895415984) true = box13255_14_gram1_right := by decide +kernel

private theorem box13255_14_gram2_run : box13255_14_gram1_left.bind (run row13255Orientation.signs 0 0x0) = box13255_14_gram1_left :=
  run_from_zero row13255Orientation.signs 0 box13255_14_gram1_left

private def box13255_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_14_gram1_left 0 0 4 7 (-170316906577340) false).map Grid.toRows)
private def box13255_14_gram2_left : Option (Grid 12) := box13255_14_gram2_leftRows.map Grid.ofRows
private theorem box13255_14_gram2_left_eq : splitChild? row13255Orientation.signs box13255_14_gram1_left 0 0 4 7 (-170316906577340) false = box13255_14_gram2_left := by decide +kernel

private def box13255_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_14_gram1_left 0 0 4 7 (-170316906577340) true).map Grid.toRows)
private def box13255_14_gram2_right : Option (Grid 12) := box13255_14_gram2_rightRows.map Grid.ofRows
private theorem box13255_14_gram2_right_eq : splitChild? row13255Orientation.signs box13255_14_gram1_left 0 0 4 7 (-170316906577340) true = box13255_14_gram2_right := by decide +kernel

private def box13255_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_14_gram2_left.bind (run row13255Orientation.signs 1 0x7041))).map Grid.toRows)
private def box13255_14_gram3_run0 : Option (Grid 12) := box13255_14_gram3_run0Rows.map Grid.ofRows
private theorem box13255_14_gram3_run0_eq : (box13255_14_gram2_left.bind (run row13255Orientation.signs 1 0x7041)) = box13255_14_gram3_run0 := by decide +kernel

private theorem box13255_14_gram3_run : box13255_14_gram2_left.bind (run row13255Orientation.signs 1 0x7041) = box13255_14_gram3_run0 :=
  box13255_14_gram3_run0_eq

def box13255_14_gram3 : Tree 12 := .close 1 0x7041
private theorem box13255_14_gram3_checked : box13255_14_gram3.checkToFrom row13255Orientation.signs (fun _ => false) box13255_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box13255_14_gram3_run (by decide +kernel)

private def box13255_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_14_gram2_right.bind (run row13255Orientation.signs 4 0x96ba64a7ba749674))).map Grid.toRows)
private def box13255_14_gram4_run0 : Option (Grid 12) := box13255_14_gram4_run0Rows.map Grid.ofRows
private theorem box13255_14_gram4_run0_eq : (box13255_14_gram2_right.bind (run row13255Orientation.signs 4 0x96ba64a7ba749674)) = box13255_14_gram4_run0 := by decide +kernel

private theorem box13255_14_gram4_run : box13255_14_gram2_right.bind (run row13255Orientation.signs 4 0x96ba64a7ba749674) = box13255_14_gram4_run0 :=
  box13255_14_gram4_run0_eq

private def box13255_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_14_gram4_run0 0 0 3 4 (50965633684793) false).map Grid.toRows)
private def box13255_14_gram4_left : Option (Grid 12) := box13255_14_gram4_leftRows.map Grid.ofRows
private theorem box13255_14_gram4_left_eq : splitChild? row13255Orientation.signs box13255_14_gram4_run0 0 0 3 4 (50965633684793) false = box13255_14_gram4_left := by decide +kernel

private def box13255_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_14_gram4_run0 0 0 3 4 (50965633684793) true).map Grid.toRows)
private def box13255_14_gram4_right : Option (Grid 12) := box13255_14_gram4_rightRows.map Grid.ofRows
private theorem box13255_14_gram4_right_eq : splitChild? row13255Orientation.signs box13255_14_gram4_run0 0 0 3 4 (50965633684793) true = box13255_14_gram4_right := by decide +kernel

private def box13255_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_14_gram4_left.bind (run row13255Orientation.signs 11 0xa1949143b04390439041b3a493a4b3649143b0414031))).map Grid.toRows)
private def box13255_14_gram5_run0 : Option (Grid 12) := box13255_14_gram5_run0Rows.map Grid.ofRows
private theorem box13255_14_gram5_run0_eq : (box13255_14_gram4_left.bind (run row13255Orientation.signs 11 0xa1949143b04390439041b3a493a4b3649143b0414031)) = box13255_14_gram5_run0 := by decide +kernel

private theorem box13255_14_gram5_run : box13255_14_gram4_left.bind (run row13255Orientation.signs 11 0xa1949143b04390439041b3a493a4b3649143b0414031) = box13255_14_gram5_run0 :=
  box13255_14_gram5_run0_eq

private def box13255_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_14_gram5_run0 0 0 4 7 (-150625931041290) false).map Grid.toRows)
private def box13255_14_gram5_left : Option (Grid 12) := box13255_14_gram5_leftRows.map Grid.ofRows
private theorem box13255_14_gram5_left_eq : splitChild? row13255Orientation.signs box13255_14_gram5_run0 0 0 4 7 (-150625931041290) false = box13255_14_gram5_left := by decide +kernel

private def box13255_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_14_gram5_run0 0 0 4 7 (-150625931041290) true).map Grid.toRows)
private def box13255_14_gram5_right : Option (Grid 12) := box13255_14_gram5_rightRows.map Grid.ofRows
private theorem box13255_14_gram5_right_eq : splitChild? row13255Orientation.signs box13255_14_gram5_run0 0 0 4 7 (-150625931041290) true = box13255_14_gram5_right := by decide +kernel

private def box13255_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_14_gram5_left.bind (run row13255Orientation.signs 15 0xa07670a37063a031603161306310a064604360b9b6a764a7b9a4ba746374))).map Grid.toRows)
private def box13255_14_gram6_run0 : Option (Grid 12) := box13255_14_gram6_run0Rows.map Grid.ofRows
private theorem box13255_14_gram6_run0_eq : (box13255_14_gram5_left.bind (run row13255Orientation.signs 15 0xa07670a37063a031603161306310a064604360b9b6a764a7b9a4ba746374)) = box13255_14_gram6_run0 := by decide +kernel

private theorem box13255_14_gram6_run : box13255_14_gram5_left.bind (run row13255Orientation.signs 15 0xa07670a37063a031603161306310a064604360b9b6a764a7b9a4ba746374) = box13255_14_gram6_run0 :=
  box13255_14_gram6_run0_eq

def box13255_14_gram6 : Tree 12 := .close 15 0xa07670a37063a031603161306310a064604360b9b6a764a7b9a4ba746374
private theorem box13255_14_gram6_checked : box13255_14_gram6.checkToFrom row13255Orientation.signs (fun _ => false) box13255_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box13255_14_gram6_run (by decide +kernel)

private def box13255_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_14_gram5_right.bind (run row13255Orientation.signs 16 0x7063631060a770a6a07670a36043a0316374a064604360b9b6a764a7b9a4ba74))).map Grid.toRows)
private def box13255_14_gram7_run0 : Option (Grid 12) := box13255_14_gram7_run0Rows.map Grid.ofRows
private theorem box13255_14_gram7_run0_eq : (box13255_14_gram5_right.bind (run row13255Orientation.signs 16 0x7063631060a770a6a07670a36043a0316374a064604360b9b6a764a7b9a4ba74)) = box13255_14_gram7_run0 := by decide +kernel

private theorem box13255_14_gram7_run : box13255_14_gram5_right.bind (run row13255Orientation.signs 16 0x7063631060a770a6a07670a36043a0316374a064604360b9b6a764a7b9a4ba74) = box13255_14_gram7_run0 :=
  box13255_14_gram7_run0_eq

def box13255_14_gram7 : Tree 12 := .close 16 0x7063631060a770a6a07670a36043a0316374a064604360b9b6a764a7b9a4ba74
private theorem box13255_14_gram7_checked : box13255_14_gram7.checkToFrom row13255Orientation.signs (fun _ => false) box13255_14_gram5_right = true :=
  Tree.checkToFrom_close_eq box13255_14_gram7_run (by decide +kernel)

def box13255_14_gram5 : Tree 12 := .split 11 0xa1949143b04390439041b3a493a4b3649143b0414031 4 7 (-150625931041290) box13255_14_gram6 box13255_14_gram7
private theorem box13255_14_gram5_checked : box13255_14_gram5.checkToFrom row13255Orientation.signs (fun _ => false) box13255_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box13255_14_gram5_run box13255_14_gram5_left_eq box13255_14_gram5_right_eq box13255_14_gram6_checked box13255_14_gram7_checked

private def box13255_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_14_gram4_right.bind (run row13255Orientation.signs 11 0x307670647063604363406073637470a3a043a0414031))).map Grid.toRows)
private def box13255_14_gram8_run0 : Option (Grid 12) := box13255_14_gram8_run0Rows.map Grid.ofRows
private theorem box13255_14_gram8_run0_eq : (box13255_14_gram4_right.bind (run row13255Orientation.signs 11 0x307670647063604363406073637470a3a043a0414031)) = box13255_14_gram8_run0 := by decide +kernel

private theorem box13255_14_gram8_run : box13255_14_gram4_right.bind (run row13255Orientation.signs 11 0x307670647063604363406073637470a3a043a0414031) = box13255_14_gram8_run0 :=
  box13255_14_gram8_run0_eq

def box13255_14_gram8 : Tree 12 := .close 11 0x307670647063604363406073637470a3a043a0414031
private theorem box13255_14_gram8_checked : box13255_14_gram8.checkToFrom row13255Orientation.signs (fun _ => false) box13255_14_gram4_right = true :=
  Tree.checkToFrom_close_eq box13255_14_gram8_run (by decide +kernel)

def box13255_14_gram4 : Tree 12 := .split 4 0x96ba64a7ba749674 3 4 (50965633684793) box13255_14_gram5 box13255_14_gram8
private theorem box13255_14_gram4_checked : box13255_14_gram4.checkToFrom row13255Orientation.signs (fun _ => false) box13255_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box13255_14_gram4_run box13255_14_gram4_left_eq box13255_14_gram4_right_eq box13255_14_gram5_checked box13255_14_gram8_checked

def box13255_14_gram2 : Tree 12 := .split 0 0x0 4 7 (-170316906577340) box13255_14_gram3 box13255_14_gram4
private theorem box13255_14_gram2_checked : box13255_14_gram2.checkToFrom row13255Orientation.signs (fun _ => false) box13255_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box13255_14_gram2_run box13255_14_gram2_left_eq box13255_14_gram2_right_eq box13255_14_gram3_checked box13255_14_gram4_checked

private def box13255_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_14_gram1_right.bind (run row13255Orientation.signs 1 0x7043))).map Grid.toRows)
private def box13255_14_gram9_run0 : Option (Grid 12) := box13255_14_gram9_run0Rows.map Grid.ofRows
private theorem box13255_14_gram9_run0_eq : (box13255_14_gram1_right.bind (run row13255Orientation.signs 1 0x7043)) = box13255_14_gram9_run0 := by decide +kernel

private theorem box13255_14_gram9_run : box13255_14_gram1_right.bind (run row13255Orientation.signs 1 0x7043) = box13255_14_gram9_run0 :=
  box13255_14_gram9_run0_eq

def box13255_14_gram9 : Tree 12 := .close 1 0x7043
private theorem box13255_14_gram9_checked : box13255_14_gram9.checkToFrom row13255Orientation.signs (fun _ => false) box13255_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box13255_14_gram9_run (by decide +kernel)

def box13255_14_gram1 : Tree 12 := .split 0 0x0 3 4 (72054895415984) box13255_14_gram2 box13255_14_gram9
private theorem box13255_14_gram1_checked : box13255_14_gram1.checkToFrom row13255Orientation.signs (fun _ => false) box13255_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box13255_14_gram1_run box13255_14_gram1_left_eq box13255_14_gram1_right_eq box13255_14_gram2_checked box13255_14_gram9_checked

private theorem box13255_14_gram10_run : box13255_14_gram0_right.bind (run row13255Orientation.signs 0 0x0) = box13255_14_gram0_right :=
  run_from_zero row13255Orientation.signs 0 box13255_14_gram0_right

private def box13255_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_14_gram0_right 0 0 3 4 (106970480779591) false).map Grid.toRows)
private def box13255_14_gram10_left : Option (Grid 12) := box13255_14_gram10_leftRows.map Grid.ofRows
private theorem box13255_14_gram10_left_eq : splitChild? row13255Orientation.signs box13255_14_gram0_right 0 0 3 4 (106970480779591) false = box13255_14_gram10_left := by decide +kernel

private def box13255_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_14_gram0_right 0 0 3 4 (106970480779591) true).map Grid.toRows)
private def box13255_14_gram10_right : Option (Grid 12) := box13255_14_gram10_rightRows.map Grid.ofRows
private theorem box13255_14_gram10_right_eq : splitChild? row13255Orientation.signs box13255_14_gram0_right 0 0 3 4 (106970480779591) true = box13255_14_gram10_right := by decide +kernel

private theorem box13255_14_gram11_run : box13255_14_gram10_left.bind (run row13255Orientation.signs 0 0x0) = box13255_14_gram10_left :=
  run_from_zero row13255Orientation.signs 0 box13255_14_gram10_left

private def box13255_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_14_gram10_left 0 0 4 7 (-91553004433140) false).map Grid.toRows)
private def box13255_14_gram11_left : Option (Grid 12) := box13255_14_gram11_leftRows.map Grid.ofRows
private theorem box13255_14_gram11_left_eq : splitChild? row13255Orientation.signs box13255_14_gram10_left 0 0 4 7 (-91553004433140) false = box13255_14_gram11_left := by decide +kernel

private def box13255_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_14_gram10_left 0 0 4 7 (-91553004433140) true).map Grid.toRows)
private def box13255_14_gram11_right : Option (Grid 12) := box13255_14_gram11_rightRows.map Grid.ofRows
private theorem box13255_14_gram11_right_eq : splitChild? row13255Orientation.signs box13255_14_gram10_left 0 0 4 7 (-91553004433140) true = box13255_14_gram11_right := by decide +kernel

private def box13255_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_14_gram11_left.bind (run row13255Orientation.signs 1 0x64a7))).map Grid.toRows)
private def box13255_14_gram12_run0 : Option (Grid 12) := box13255_14_gram12_run0Rows.map Grid.ofRows
private theorem box13255_14_gram12_run0_eq : (box13255_14_gram11_left.bind (run row13255Orientation.signs 1 0x64a7)) = box13255_14_gram12_run0 := by decide +kernel

private theorem box13255_14_gram12_run : box13255_14_gram11_left.bind (run row13255Orientation.signs 1 0x64a7) = box13255_14_gram12_run0 :=
  box13255_14_gram12_run0_eq

private def box13255_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_14_gram12_run0 0 0 3 4 (68423426366596) false).map Grid.toRows)
private def box13255_14_gram12_left : Option (Grid 12) := box13255_14_gram12_leftRows.map Grid.ofRows
private theorem box13255_14_gram12_left_eq : splitChild? row13255Orientation.signs box13255_14_gram12_run0 0 0 3 4 (68423426366596) false = box13255_14_gram12_left := by decide +kernel

private def box13255_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_14_gram12_run0 0 0 3 4 (68423426366596) true).map Grid.toRows)
private def box13255_14_gram12_right : Option (Grid 12) := box13255_14_gram12_rightRows.map Grid.ofRows
private theorem box13255_14_gram12_right_eq : splitChild? row13255Orientation.signs box13255_14_gram12_run0 0 0 3 4 (68423426366596) true = box13255_14_gram12_right := by decide +kernel

private def box13255_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_14_gram12_left.bind (run row13255Orientation.signs 1 0x93a4))).map Grid.toRows)
private def box13255_14_gram13_run0 : Option (Grid 12) := box13255_14_gram13_run0Rows.map Grid.ofRows
private theorem box13255_14_gram13_run0_eq : (box13255_14_gram12_left.bind (run row13255Orientation.signs 1 0x93a4)) = box13255_14_gram13_run0 := by decide +kernel

private theorem box13255_14_gram13_run : box13255_14_gram12_left.bind (run row13255Orientation.signs 1 0x93a4) = box13255_14_gram13_run0 :=
  box13255_14_gram13_run0_eq

private def box13255_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_14_gram13_run0 0 0 4 7 (-111243979969190) false).map Grid.toRows)
private def box13255_14_gram13_left : Option (Grid 12) := box13255_14_gram13_leftRows.map Grid.ofRows
private theorem box13255_14_gram13_left_eq : splitChild? row13255Orientation.signs box13255_14_gram13_run0 0 0 4 7 (-111243979969190) false = box13255_14_gram13_left := by decide +kernel

private def box13255_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_14_gram13_run0 0 0 4 7 (-111243979969190) true).map Grid.toRows)
private def box13255_14_gram13_right : Option (Grid 12) := box13255_14_gram13_rightRows.map Grid.ofRows
private theorem box13255_14_gram13_right_eq : splitChild? row13255Orientation.signs box13255_14_gram13_run0 0 0 4 7 (-111243979969190) true = box13255_14_gram13_right := by decide +kernel

private def box13255_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_14_gram13_left.bind (run row13255Orientation.signs 9 0x96749143b6a764a7b1a7b9a497a4b3a4ba74))).map Grid.toRows)
private def box13255_14_gram14_run0 : Option (Grid 12) := box13255_14_gram14_run0Rows.map Grid.ofRows
private theorem box13255_14_gram14_run0_eq : (box13255_14_gram13_left.bind (run row13255Orientation.signs 9 0x96749143b6a764a7b1a7b9a497a4b3a4ba74)) = box13255_14_gram14_run0 := by decide +kernel

private theorem box13255_14_gram14_run : box13255_14_gram13_left.bind (run row13255Orientation.signs 9 0x96749143b6a764a7b1a7b9a497a4b3a4ba74) = box13255_14_gram14_run0 :=
  box13255_14_gram14_run0_eq

private def box13255_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_14_gram14_run0 0 0 3 4 (49149899160099) false).map Grid.toRows)
private def box13255_14_gram14_left : Option (Grid 12) := box13255_14_gram14_leftRows.map Grid.ofRows
private theorem box13255_14_gram14_left_eq : splitChild? row13255Orientation.signs box13255_14_gram14_run0 0 0 3 4 (49149899160099) false = box13255_14_gram14_left := by decide +kernel

private def box13255_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_14_gram14_run0 0 0 3 4 (49149899160099) true).map Grid.toRows)
private def box13255_14_gram14_right : Option (Grid 12) := box13255_14_gram14_rightRows.map Grid.ofRows
private theorem box13255_14_gram14_right_eq : splitChild? row13255Orientation.signs box13255_14_gram14_run0 0 0 3 4 (49149899160099) true = box13255_14_gram14_right := by decide +kernel

private def box13255_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_14_gram14_left.bind (run row13255Orientation.signs 16 0x60a770a670a3a0316031613060b9a3b7b3a4a3746374b0439043b04190414031))).map Grid.toRows)
private def box13255_14_gram15_run0 : Option (Grid 12) := box13255_14_gram15_run0Rows.map Grid.ofRows
private theorem box13255_14_gram15_run0_eq : (box13255_14_gram14_left.bind (run row13255Orientation.signs 16 0x60a770a670a3a0316031613060b9a3b7b3a4a3746374b0439043b04190414031)) = box13255_14_gram15_run0 := by decide +kernel

private theorem box13255_14_gram15_run : box13255_14_gram14_left.bind (run row13255Orientation.signs 16 0x60a770a670a3a0316031613060b9a3b7b3a4a3746374b0439043b04190414031) = box13255_14_gram15_run0 :=
  box13255_14_gram15_run0_eq

def box13255_14_gram15 : Tree 12 := .close 16 0x60a770a670a3a0316031613060b9a3b7b3a4a3746374b0439043b04190414031
private theorem box13255_14_gram15_checked : box13255_14_gram15.checkToFrom row13255Orientation.signs (fun _ => false) box13255_14_gram14_left = true :=
  Tree.checkToFrom_close_eq box13255_14_gram15_run (by decide +kernel)

private def box13255_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_14_gram14_right.bind (run row13255Orientation.signs 9 0x6043634060b9b064b0439043b04190414031))).map Grid.toRows)
private def box13255_14_gram16_run0 : Option (Grid 12) := box13255_14_gram16_run0Rows.map Grid.ofRows
private theorem box13255_14_gram16_run0_eq : (box13255_14_gram14_right.bind (run row13255Orientation.signs 9 0x6043634060b9b064b0439043b04190414031)) = box13255_14_gram16_run0 := by decide +kernel

private theorem box13255_14_gram16_run : box13255_14_gram14_right.bind (run row13255Orientation.signs 9 0x6043634060b9b064b0439043b04190414031) = box13255_14_gram16_run0 :=
  box13255_14_gram16_run0_eq

def box13255_14_gram16 : Tree 12 := .close 9 0x6043634060b9b064b0439043b04190414031
private theorem box13255_14_gram16_checked : box13255_14_gram16.checkToFrom row13255Orientation.signs (fun _ => false) box13255_14_gram14_right = true :=
  Tree.checkToFrom_close_eq box13255_14_gram16_run (by decide +kernel)

def box13255_14_gram14 : Tree 12 := .split 9 0x96749143b6a764a7b1a7b9a497a4b3a4ba74 3 4 (49149899160099) box13255_14_gram15 box13255_14_gram16
private theorem box13255_14_gram14_checked : box13255_14_gram14.checkToFrom row13255Orientation.signs (fun _ => false) box13255_14_gram13_left = true :=
  Tree.checkToFrom_split_eq box13255_14_gram14_run box13255_14_gram14_left_eq box13255_14_gram14_right_eq box13255_14_gram15_checked box13255_14_gram16_checked

private def box13255_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_14_gram13_right.bind (run row13255Orientation.signs 14 0x612063716174b1a77194914396749374b6a764a7b9a497a4b3a4ba74))).map Grid.toRows)
private def box13255_14_gram17_run0 : Option (Grid 12) := box13255_14_gram17_run0Rows.map Grid.ofRows
private theorem box13255_14_gram17_run0_eq : (box13255_14_gram13_right.bind (run row13255Orientation.signs 14 0x612063716174b1a77194914396749374b6a764a7b9a497a4b3a4ba74)) = box13255_14_gram17_run0 := by decide +kernel

private theorem box13255_14_gram17_run : box13255_14_gram13_right.bind (run row13255Orientation.signs 14 0x612063716174b1a77194914396749374b6a764a7b9a497a4b3a4ba74) = box13255_14_gram17_run0 :=
  box13255_14_gram17_run0_eq

private def box13255_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_14_gram17_run0 0 0 3 4 (49149899160099) false).map Grid.toRows)
private def box13255_14_gram17_left : Option (Grid 12) := box13255_14_gram17_leftRows.map Grid.ofRows
private theorem box13255_14_gram17_left_eq : splitChild? row13255Orientation.signs box13255_14_gram17_run0 0 0 3 4 (49149899160099) false = box13255_14_gram17_left := by decide +kernel

private def box13255_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_14_gram17_run0 0 0 3 4 (49149899160099) true).map Grid.toRows)
private def box13255_14_gram17_right : Option (Grid 12) := box13255_14_gram17_rightRows.map Grid.ofRows
private theorem box13255_14_gram17_right_eq : splitChild? row13255Orientation.signs box13255_14_gram17_run0 0 0 3 4 (49149899160099) true = box13255_14_gram17_right := by decide +kernel

private def box13255_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_14_gram17_left.bind (run row13255Orientation.signs 8 0x613060b96374b0439043b04190414031))).map Grid.toRows)
private def box13255_14_gram18_run0 : Option (Grid 12) := box13255_14_gram18_run0Rows.map Grid.ofRows
private theorem box13255_14_gram18_run0_eq : (box13255_14_gram17_left.bind (run row13255Orientation.signs 8 0x613060b96374b0439043b04190414031)) = box13255_14_gram18_run0 := by decide +kernel

private theorem box13255_14_gram18_run : box13255_14_gram17_left.bind (run row13255Orientation.signs 8 0x613060b96374b0439043b04190414031) = box13255_14_gram18_run0 :=
  box13255_14_gram18_run0_eq

def box13255_14_gram18 : Tree 12 := .close 8 0x613060b96374b0439043b04190414031
private theorem box13255_14_gram18_checked : box13255_14_gram18.checkToFrom row13255Orientation.signs (fun _ => false) box13255_14_gram17_left = true :=
  Tree.checkToFrom_close_eq box13255_14_gram18_run (by decide +kernel)

private def box13255_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_14_gram17_right.bind (run row13255Orientation.signs 21 0x631060baa0b960b9b0a9a0b790b7b09790b660b470946374b064b043a0439043b041a041904160414031))).map Grid.toRows)
private def box13255_14_gram19_run0 : Option (Grid 12) := box13255_14_gram19_run0Rows.map Grid.ofRows
private theorem box13255_14_gram19_run0_eq : (box13255_14_gram17_right.bind (run row13255Orientation.signs 21 0x631060baa0b960b9b0a9a0b790b7b09790b660b470946374b064b043a0439043b041a041904160414031)) = box13255_14_gram19_run0 := by decide +kernel

private theorem box13255_14_gram19_run : box13255_14_gram17_right.bind (run row13255Orientation.signs 21 0x631060baa0b960b9b0a9a0b790b7b09790b660b470946374b064b043a0439043b041a041904160414031) = box13255_14_gram19_run0 :=
  box13255_14_gram19_run0_eq

def box13255_14_gram19 : Tree 12 := .close 21 0x631060baa0b960b9b0a9a0b790b7b09790b660b470946374b064b043a0439043b041a041904160414031
private theorem box13255_14_gram19_checked : box13255_14_gram19.checkToFrom row13255Orientation.signs (fun _ => false) box13255_14_gram17_right = true :=
  Tree.checkToFrom_close_eq box13255_14_gram19_run (by decide +kernel)

def box13255_14_gram17 : Tree 12 := .split 14 0x612063716174b1a77194914396749374b6a764a7b9a497a4b3a4ba74 3 4 (49149899160099) box13255_14_gram18 box13255_14_gram19
private theorem box13255_14_gram17_checked : box13255_14_gram17.checkToFrom row13255Orientation.signs (fun _ => false) box13255_14_gram13_right = true :=
  Tree.checkToFrom_split_eq box13255_14_gram17_run box13255_14_gram17_left_eq box13255_14_gram17_right_eq box13255_14_gram18_checked box13255_14_gram19_checked

def box13255_14_gram13 : Tree 12 := .split 1 0x93a4 4 7 (-111243979969190) box13255_14_gram14 box13255_14_gram17
private theorem box13255_14_gram13_checked : box13255_14_gram13.checkToFrom row13255Orientation.signs (fun _ => false) box13255_14_gram12_left = true :=
  Tree.checkToFrom_split_eq box13255_14_gram13_run box13255_14_gram13_left_eq box13255_14_gram13_right_eq box13255_14_gram14_checked box13255_14_gram17_checked

private def box13255_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_14_gram12_right.bind (run row13255Orientation.signs 15 0x7063634060a770a6a0766073634070646073634070a360a1a031a0414031))).map Grid.toRows)
private def box13255_14_gram20_run0 : Option (Grid 12) := box13255_14_gram20_run0Rows.map Grid.ofRows
private theorem box13255_14_gram20_run0_eq : (box13255_14_gram12_right.bind (run row13255Orientation.signs 15 0x7063634060a770a6a0766073634070646073634070a360a1a031a0414031)) = box13255_14_gram20_run0 := by decide +kernel

private theorem box13255_14_gram20_run : box13255_14_gram12_right.bind (run row13255Orientation.signs 15 0x7063634060a770a6a0766073634070646073634070a360a1a031a0414031) = box13255_14_gram20_run0 :=
  box13255_14_gram20_run0_eq

def box13255_14_gram20 : Tree 12 := .close 15 0x7063634060a770a6a0766073634070646073634070a360a1a031a0414031
private theorem box13255_14_gram20_checked : box13255_14_gram20.checkToFrom row13255Orientation.signs (fun _ => false) box13255_14_gram12_right = true :=
  Tree.checkToFrom_close_eq box13255_14_gram20_run (by decide +kernel)

def box13255_14_gram12 : Tree 12 := .split 1 0x64a7 3 4 (68423426366596) box13255_14_gram13 box13255_14_gram20
private theorem box13255_14_gram12_checked : box13255_14_gram12.checkToFrom row13255Orientation.signs (fun _ => false) box13255_14_gram11_left = true :=
  Tree.checkToFrom_split_eq box13255_14_gram12_run box13255_14_gram12_left_eq box13255_14_gram12_right_eq box13255_14_gram13_checked box13255_14_gram20_checked

private def box13255_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_14_gram11_right.bind (run row13255Orientation.signs 12 0x637186a961b4b1949674b174917474b964b797b4b9a4ba74))).map Grid.toRows)
private def box13255_14_gram21_run0 : Option (Grid 12) := box13255_14_gram21_run0Rows.map Grid.ofRows
private theorem box13255_14_gram21_run0_eq : (box13255_14_gram11_right.bind (run row13255Orientation.signs 12 0x637186a961b4b1949674b174917474b964b797b4b9a4ba74)) = box13255_14_gram21_run0 := by decide +kernel

private theorem box13255_14_gram21_run : box13255_14_gram11_right.bind (run row13255Orientation.signs 12 0x637186a961b4b1949674b174917474b964b797b4b9a4ba74) = box13255_14_gram21_run0 :=
  box13255_14_gram21_run0_eq

private def box13255_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_14_gram21_run0 0 0 3 4 (68423426366596) false).map Grid.toRows)
private def box13255_14_gram21_left : Option (Grid 12) := box13255_14_gram21_leftRows.map Grid.ofRows
private theorem box13255_14_gram21_left_eq : splitChild? row13255Orientation.signs box13255_14_gram21_run0 0 0 3 4 (68423426366596) false = box13255_14_gram21_left := by decide +kernel

private def box13255_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_14_gram21_run0 0 0 3 4 (68423426366596) true).map Grid.toRows)
private def box13255_14_gram21_right : Option (Grid 12) := box13255_14_gram21_rightRows.map Grid.ofRows
private theorem box13255_14_gram21_right_eq : splitChild? row13255Orientation.signs box13255_14_gram21_run0 0 0 3 4 (68423426366596) true = box13255_14_gram21_right := by decide +kernel

private def box13255_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_14_gram21_left.bind (run row13255Orientation.signs 2 0x97439341))).map Grid.toRows)
private def box13255_14_gram22_run0 : Option (Grid 12) := box13255_14_gram22_run0Rows.map Grid.ofRows
private theorem box13255_14_gram22_run0_eq : (box13255_14_gram21_left.bind (run row13255Orientation.signs 2 0x97439341)) = box13255_14_gram22_run0 := by decide +kernel

private theorem box13255_14_gram22_run : box13255_14_gram21_left.bind (run row13255Orientation.signs 2 0x97439341) = box13255_14_gram22_run0 :=
  box13255_14_gram22_run0_eq

def box13255_14_gram22 : Tree 12 := .close 2 0x97439341
private theorem box13255_14_gram22_checked : box13255_14_gram22.checkToFrom row13255Orientation.signs (fun _ => false) box13255_14_gram21_left = true :=
  Tree.checkToFrom_close_eq box13255_14_gram22_run (by decide +kernel)

private def box13255_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_14_gram21_right.bind (run row13255Orientation.signs 9 0x6480846086408630631060b4b043b0414031))).map Grid.toRows)
private def box13255_14_gram23_run0 : Option (Grid 12) := box13255_14_gram23_run0Rows.map Grid.ofRows
private theorem box13255_14_gram23_run0_eq : (box13255_14_gram21_right.bind (run row13255Orientation.signs 9 0x6480846086408630631060b4b043b0414031)) = box13255_14_gram23_run0 := by decide +kernel

private theorem box13255_14_gram23_run : box13255_14_gram21_right.bind (run row13255Orientation.signs 9 0x6480846086408630631060b4b043b0414031) = box13255_14_gram23_run0 :=
  box13255_14_gram23_run0_eq

def box13255_14_gram23 : Tree 12 := .close 9 0x6480846086408630631060b4b043b0414031
private theorem box13255_14_gram23_checked : box13255_14_gram23.checkToFrom row13255Orientation.signs (fun _ => false) box13255_14_gram21_right = true :=
  Tree.checkToFrom_close_eq box13255_14_gram23_run (by decide +kernel)

def box13255_14_gram21 : Tree 12 := .split 12 0x637186a961b4b1949674b174917474b964b797b4b9a4ba74 3 4 (68423426366596) box13255_14_gram22 box13255_14_gram23
private theorem box13255_14_gram21_checked : box13255_14_gram21.checkToFrom row13255Orientation.signs (fun _ => false) box13255_14_gram11_right = true :=
  Tree.checkToFrom_split_eq box13255_14_gram21_run box13255_14_gram21_left_eq box13255_14_gram21_right_eq box13255_14_gram22_checked box13255_14_gram23_checked

def box13255_14_gram11 : Tree 12 := .split 0 0x0 4 7 (-91553004433140) box13255_14_gram12 box13255_14_gram21
private theorem box13255_14_gram11_checked : box13255_14_gram11.checkToFrom row13255Orientation.signs (fun _ => false) box13255_14_gram10_left = true :=
  Tree.checkToFrom_split_eq box13255_14_gram11_run box13255_14_gram11_left_eq box13255_14_gram11_right_eq box13255_14_gram12_checked box13255_14_gram21_checked

private def box13255_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_14_gram10_right.bind (run row13255Orientation.signs 1 0x3041))).map Grid.toRows)
private def box13255_14_gram24_run0 : Option (Grid 12) := box13255_14_gram24_run0Rows.map Grid.ofRows
private theorem box13255_14_gram24_run0_eq : (box13255_14_gram10_right.bind (run row13255Orientation.signs 1 0x3041)) = box13255_14_gram24_run0 := by decide +kernel

private theorem box13255_14_gram24_run : box13255_14_gram10_right.bind (run row13255Orientation.signs 1 0x3041) = box13255_14_gram24_run0 :=
  box13255_14_gram24_run0_eq

def box13255_14_gram24 : Tree 12 := .close 1 0x3041
private theorem box13255_14_gram24_checked : box13255_14_gram24.checkToFrom row13255Orientation.signs (fun _ => false) box13255_14_gram10_right = true :=
  Tree.checkToFrom_close_eq box13255_14_gram24_run (by decide +kernel)

def box13255_14_gram10 : Tree 12 := .split 0 0x0 3 4 (106970480779591) box13255_14_gram11 box13255_14_gram24
private theorem box13255_14_gram10_checked : box13255_14_gram10.checkToFrom row13255Orientation.signs (fun _ => false) box13255_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box13255_14_gram10_run box13255_14_gram10_left_eq box13255_14_gram10_right_eq box13255_14_gram11_checked box13255_14_gram24_checked

def box13255_14_gram0 : Tree 12 := .split 14 0x6371213061203210213032102130321084a961a761a4a08321303210 4 7 (-130934955505240) box13255_14_gram1 box13255_14_gram10
private theorem box13255_14_gram0_checked : box13255_14_gram0.checkToFrom row13255Orientation.signs (fun _ => false) box13255_14_start = true :=
  Tree.checkToFrom_split_eq box13255_14_gram0_run box13255_14_gram0_left_eq box13255_14_gram0_right_eq box13255_14_gram1_checked box13255_14_gram10_checked

def box13255_14 : CoherenceTree 12 := .box box13255_14_gram0

theorem box13255_14_checked : box13255_14.withAngles row13255Pattern row13255Orientation.signs row13255Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13255Pattern) (s := row13255Orientation.signs) (cuts := row13255Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box13255_14_gram0)
    box13255_14_start_eq box13255_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
