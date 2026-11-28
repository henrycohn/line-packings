module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11968Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11968Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11968 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11968_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11968Pattern row11968Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box11968_2_start : Option (Grid 12) := box11968_2_startRows.map Grid.ofRows
private theorem box11968_2_start_eq : (some (angleStart row11968Pattern row11968Cuts (204526754952379, 204896190859312))) = box11968_2_start := by decide +kernel

private def box11968_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_2_start.bind (run row11968Orientation.signs 5 0xb372b2636592b3729762))).map Grid.toRows)
private def box11968_2_gram0_run0 : Option (Grid 12) := box11968_2_gram0_run0Rows.map Grid.ofRows
private theorem box11968_2_gram0_run0_eq : (box11968_2_start.bind (run row11968Orientation.signs 5 0xb372b2636592b3729762)) = box11968_2_gram0_run0 := by decide +kernel

private theorem box11968_2_gram0_run : box11968_2_start.bind (run row11968Orientation.signs 5 0xb372b2636592b3729762) = box11968_2_gram0_run0 :=
  box11968_2_gram0_run0_eq

private def box11968_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_2_gram0_run0 0 0 5 11 (-110324860391599) false).map Grid.toRows)
private def box11968_2_gram0_left : Option (Grid 12) := box11968_2_gram0_leftRows.map Grid.ofRows
private theorem box11968_2_gram0_left_eq : splitChild? row11968Orientation.signs box11968_2_gram0_run0 0 0 5 11 (-110324860391599) false = box11968_2_gram0_left := by decide +kernel

private def box11968_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_2_gram0_run0 0 0 5 11 (-110324860391599) true).map Grid.toRows)
private def box11968_2_gram0_right : Option (Grid 12) := box11968_2_gram0_rightRows.map Grid.ofRows
private theorem box11968_2_gram0_right_eq : splitChild? row11968Orientation.signs box11968_2_gram0_run0 0 0 5 11 (-110324860391599) true = box11968_2_gram0_right := by decide +kernel

private def box11968_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_2_gram0_left.bind (run row11968Orientation.signs 2 0x53b853b7))).map Grid.toRows)
private def box11968_2_gram1_run0 : Option (Grid 12) := box11968_2_gram1_run0Rows.map Grid.ofRows
private theorem box11968_2_gram1_run0_eq : (box11968_2_gram0_left.bind (run row11968Orientation.signs 2 0x53b853b7)) = box11968_2_gram1_run0 := by decide +kernel

private theorem box11968_2_gram1_run : box11968_2_gram0_left.bind (run row11968Orientation.signs 2 0x53b853b7) = box11968_2_gram1_run0 :=
  box11968_2_gram1_run0_eq

private def box11968_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_2_gram1_run0 0 0 5 6 (92982857195777) false).map Grid.toRows)
private def box11968_2_gram1_left : Option (Grid 12) := box11968_2_gram1_leftRows.map Grid.ofRows
private theorem box11968_2_gram1_left_eq : splitChild? row11968Orientation.signs box11968_2_gram1_run0 0 0 5 6 (92982857195777) false = box11968_2_gram1_left := by decide +kernel

private def box11968_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_2_gram1_run0 0 0 5 6 (92982857195777) true).map Grid.toRows)
private def box11968_2_gram1_right : Option (Grid 12) := box11968_2_gram1_rightRows.map Grid.ofRows
private theorem box11968_2_gram1_right_eq : splitChild? row11968Orientation.signs box11968_2_gram1_run0 0 0 5 6 (92982857195777) true = box11968_2_gram1_right := by decide +kernel

private def box11968_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_2_gram1_left.bind (run row11968Orientation.signs 14 0xb5969586a194659291729732213053b7b59653869286328693658265))).map Grid.toRows)
private def box11968_2_gram2_run0 : Option (Grid 12) := box11968_2_gram2_run0Rows.map Grid.ofRows
private theorem box11968_2_gram2_run0_eq : (box11968_2_gram1_left.bind (run row11968Orientation.signs 14 0xb5969586a194659291729732213053b7b59653869286328693658265)) = box11968_2_gram2_run0 := by decide +kernel

private theorem box11968_2_gram2_run : box11968_2_gram1_left.bind (run row11968Orientation.signs 14 0xb5969586a194659291729732213053b7b59653869286328693658265) = box11968_2_gram2_run0 :=
  box11968_2_gram2_run0_eq

private def box11968_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_2_gram2_run0 0 0 5 11 (-144314128577643) false).map Grid.toRows)
private def box11968_2_gram2_left : Option (Grid 12) := box11968_2_gram2_leftRows.map Grid.ofRows
private theorem box11968_2_gram2_left_eq : splitChild? row11968Orientation.signs box11968_2_gram2_run0 0 0 5 11 (-144314128577643) false = box11968_2_gram2_left := by decide +kernel

private def box11968_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_2_gram2_run0 0 0 5 11 (-144314128577643) true).map Grid.toRows)
private def box11968_2_gram2_right : Option (Grid 12) := box11968_2_gram2_rightRows.map Grid.ofRows
private theorem box11968_2_gram2_right_eq : splitChild? row11968Orientation.signs box11968_2_gram2_run0 0 0 5 11 (-144314128577643) true = box11968_2_gram2_right := by decide +kernel

private def box11968_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_2_gram2_left.bind (run row11968Orientation.signs 11 0xa194a172a952a2712130a2b83286a7b5a2b582b5b285))).map Grid.toRows)
private def box11968_2_gram3_run0 : Option (Grid 12) := box11968_2_gram3_run0Rows.map Grid.ofRows
private theorem box11968_2_gram3_run0_eq : (box11968_2_gram2_left.bind (run row11968Orientation.signs 11 0xa194a172a952a2712130a2b83286a7b5a2b582b5b285)) = box11968_2_gram3_run0 := by decide +kernel

private theorem box11968_2_gram3_run : box11968_2_gram2_left.bind (run row11968Orientation.signs 11 0xa194a172a952a2712130a2b83286a7b5a2b582b5b285) = box11968_2_gram3_run0 :=
  box11968_2_gram3_run0_eq

def box11968_2_gram3 : Tree 12 := .close 11 0xa194a172a952a2712130a2b83286a7b5a2b582b5b285
private theorem box11968_2_gram3_checked : box11968_2_gram3.checkToFrom row11968Orientation.signs (fun _ => false) box11968_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box11968_2_gram3_run (by decide +kernel)

private def box11968_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_2_gram2_right.bind (run row11968Orientation.signs 1 0xa7b5))).map Grid.toRows)
private def box11968_2_gram4_run0 : Option (Grid 12) := box11968_2_gram4_run0Rows.map Grid.ofRows
private theorem box11968_2_gram4_run0_eq : (box11968_2_gram2_right.bind (run row11968Orientation.signs 1 0xa7b5)) = box11968_2_gram4_run0 := by decide +kernel

private theorem box11968_2_gram4_run : box11968_2_gram2_right.bind (run row11968Orientation.signs 1 0xa7b5) = box11968_2_gram4_run0 :=
  box11968_2_gram4_run0_eq

private def box11968_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_2_gram4_run0 0 0 5 6 (70761250732371) false).map Grid.toRows)
private def box11968_2_gram4_left : Option (Grid 12) := box11968_2_gram4_leftRows.map Grid.ofRows
private theorem box11968_2_gram4_left_eq : splitChild? row11968Orientation.signs box11968_2_gram4_run0 0 0 5 6 (70761250732371) false = box11968_2_gram4_left := by decide +kernel

private def box11968_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_2_gram4_run0 0 0 5 6 (70761250732371) true).map Grid.toRows)
private def box11968_2_gram4_right : Option (Grid 12) := box11968_2_gram4_rightRows.map Grid.ofRows
private theorem box11968_2_gram4_right_eq : splitChild? row11968Orientation.signs box11968_2_gram4_run0 0 0 5 6 (70761250732371) true = box11968_2_gram4_right := by decide +kernel

private def box11968_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_2_gram4_left.bind (run row11968Orientation.signs 2 0x81208265))).map Grid.toRows)
private def box11968_2_gram5_run0 : Option (Grid 12) := box11968_2_gram5_run0Rows.map Grid.ofRows
private theorem box11968_2_gram5_run0_eq : (box11968_2_gram4_left.bind (run row11968Orientation.signs 2 0x81208265)) = box11968_2_gram5_run0 := by decide +kernel

private theorem box11968_2_gram5_run : box11968_2_gram4_left.bind (run row11968Orientation.signs 2 0x81208265) = box11968_2_gram5_run0 :=
  box11968_2_gram5_run0_eq

def box11968_2_gram5 : Tree 12 := .close 2 0x81208265
private theorem box11968_2_gram5_checked : box11968_2_gram5.checkToFrom row11968Orientation.signs (fun _ => false) box11968_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box11968_2_gram5_run (by decide +kernel)

private def box11968_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_2_gram4_right.bind (run row11968Orientation.signs 22 0x2197729591a4a172973297212130321021977295a975a27597839732873295869286328587659365a2658265))).map Grid.toRows)
private def box11968_2_gram6_run0 : Option (Grid 12) := box11968_2_gram6_run0Rows.map Grid.ofRows
private theorem box11968_2_gram6_run0_eq : (box11968_2_gram4_right.bind (run row11968Orientation.signs 22 0x2197729591a4a172973297212130321021977295a975a27597839732873295869286328587659365a2658265)) = box11968_2_gram6_run0 := by decide +kernel

private theorem box11968_2_gram6_run : box11968_2_gram4_right.bind (run row11968Orientation.signs 22 0x2197729591a4a172973297212130321021977295a975a27597839732873295869286328587659365a2658265) = box11968_2_gram6_run0 :=
  box11968_2_gram6_run0_eq

def box11968_2_gram6 : Tree 12 := .close 22 0x2197729591a4a172973297212130321021977295a975a27597839732873295869286328587659365a2658265
private theorem box11968_2_gram6_checked : box11968_2_gram6.checkToFrom row11968Orientation.signs (fun _ => false) box11968_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box11968_2_gram6_run (by decide +kernel)

def box11968_2_gram4 : Tree 12 := .split 1 0xa7b5 5 6 (70761250732371) box11968_2_gram5 box11968_2_gram6
private theorem box11968_2_gram4_checked : box11968_2_gram4.checkToFrom row11968Orientation.signs (fun _ => false) box11968_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box11968_2_gram4_run box11968_2_gram4_left_eq box11968_2_gram4_right_eq box11968_2_gram5_checked box11968_2_gram6_checked

def box11968_2_gram2 : Tree 12 := .split 14 0xb5969586a194659291729732213053b7b59653869286328693658265 5 11 (-144314128577643) box11968_2_gram3 box11968_2_gram4
private theorem box11968_2_gram2_checked : box11968_2_gram2.checkToFrom row11968Orientation.signs (fun _ => false) box11968_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box11968_2_gram2_run box11968_2_gram2_left_eq box11968_2_gram2_right_eq box11968_2_gram3_checked box11968_2_gram4_checked

private def box11968_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_2_gram1_right.bind (run row11968Orientation.signs 1 0xb596))).map Grid.toRows)
private def box11968_2_gram7_run0 : Option (Grid 12) := box11968_2_gram7_run0Rows.map Grid.ofRows
private theorem box11968_2_gram7_run0_eq : (box11968_2_gram1_right.bind (run row11968Orientation.signs 1 0xb596)) = box11968_2_gram7_run0 := by decide +kernel

private theorem box11968_2_gram7_run : box11968_2_gram1_right.bind (run row11968Orientation.signs 1 0xb596) = box11968_2_gram7_run0 :=
  box11968_2_gram7_run0_eq

private def box11968_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_2_gram7_run0 0 0 5 6 (116361709263312) false).map Grid.toRows)
private def box11968_2_gram7_left : Option (Grid 12) := box11968_2_gram7_leftRows.map Grid.ofRows
private theorem box11968_2_gram7_left_eq : splitChild? row11968Orientation.signs box11968_2_gram7_run0 0 0 5 6 (116361709263312) false = box11968_2_gram7_left := by decide +kernel

private def box11968_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_2_gram7_run0 0 0 5 6 (116361709263312) true).map Grid.toRows)
private def box11968_2_gram7_right : Option (Grid 12) := box11968_2_gram7_rightRows.map Grid.ofRows
private theorem box11968_2_gram7_right_eq : splitChild? row11968Orientation.signs box11968_2_gram7_run0 0 0 5 6 (116361709263312) true = box11968_2_gram7_right := by decide +kernel

private def box11968_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_2_gram7_left.bind (run row11968Orientation.signs 19 0x91a4a172a952a271a7b5a1949172a95297322130a2b8b5969586928632859365b265a2658265))).map Grid.toRows)
private def box11968_2_gram8_run0 : Option (Grid 12) := box11968_2_gram8_run0Rows.map Grid.ofRows
private theorem box11968_2_gram8_run0_eq : (box11968_2_gram7_left.bind (run row11968Orientation.signs 19 0x91a4a172a952a271a7b5a1949172a95297322130a2b8b5969586928632859365b265a2658265)) = box11968_2_gram8_run0 := by decide +kernel

private theorem box11968_2_gram8_run : box11968_2_gram7_left.bind (run row11968Orientation.signs 19 0x91a4a172a952a271a7b5a1949172a95297322130a2b8b5969586928632859365b265a2658265) = box11968_2_gram8_run0 :=
  box11968_2_gram8_run0_eq

def box11968_2_gram8 : Tree 12 := .close 19 0x91a4a172a952a271a7b5a1949172a95297322130a2b8b5969586928632859365b265a2658265
private theorem box11968_2_gram8_checked : box11968_2_gram8.checkToFrom row11968Orientation.signs (fun _ => false) box11968_2_gram7_left = true :=
  Tree.checkToFrom_close_eq box11968_2_gram8_run (by decide +kernel)

private def box11968_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_2_gram7_right.bind (run row11968Orientation.signs 1 0xb065))).map Grid.toRows)
private def box11968_2_gram9_run0 : Option (Grid 12) := box11968_2_gram9_run0Rows.map Grid.ofRows
private theorem box11968_2_gram9_run0_eq : (box11968_2_gram7_right.bind (run row11968Orientation.signs 1 0xb065)) = box11968_2_gram9_run0 := by decide +kernel

private theorem box11968_2_gram9_run : box11968_2_gram7_right.bind (run row11968Orientation.signs 1 0xb065) = box11968_2_gram9_run0 :=
  box11968_2_gram9_run0_eq

def box11968_2_gram9 : Tree 12 := .close 1 0xb065
private theorem box11968_2_gram9_checked : box11968_2_gram9.checkToFrom row11968Orientation.signs (fun _ => false) box11968_2_gram7_right = true :=
  Tree.checkToFrom_close_eq box11968_2_gram9_run (by decide +kernel)

def box11968_2_gram7 : Tree 12 := .split 1 0xb596 5 6 (116361709263312) box11968_2_gram8 box11968_2_gram9
private theorem box11968_2_gram7_checked : box11968_2_gram7.checkToFrom row11968Orientation.signs (fun _ => false) box11968_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box11968_2_gram7_run box11968_2_gram7_left_eq box11968_2_gram7_right_eq box11968_2_gram8_checked box11968_2_gram9_checked

def box11968_2_gram1 : Tree 12 := .split 2 0x53b853b7 5 6 (92982857195777) box11968_2_gram2 box11968_2_gram7
private theorem box11968_2_gram1_checked : box11968_2_gram1.checkToFrom row11968Orientation.signs (fun _ => false) box11968_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box11968_2_gram1_run box11968_2_gram1_left_eq box11968_2_gram1_right_eq box11968_2_gram2_checked box11968_2_gram7_checked

private theorem box11968_2_gram10_run : box11968_2_gram0_right.bind (run row11968Orientation.signs 0 0x0) = box11968_2_gram0_right :=
  run_from_zero row11968Orientation.signs 0 box11968_2_gram0_right

private def box11968_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_2_gram0_right 0 0 5 6 (125560671960009) false).map Grid.toRows)
private def box11968_2_gram10_left : Option (Grid 12) := box11968_2_gram10_leftRows.map Grid.ofRows
private theorem box11968_2_gram10_left_eq : splitChild? row11968Orientation.signs box11968_2_gram0_right 0 0 5 6 (125560671960009) false = box11968_2_gram10_left := by decide +kernel

private def box11968_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_2_gram0_right 0 0 5 6 (125560671960009) true).map Grid.toRows)
private def box11968_2_gram10_right : Option (Grid 12) := box11968_2_gram10_rightRows.map Grid.ofRows
private theorem box11968_2_gram10_right_eq : splitChild? row11968Orientation.signs box11968_2_gram0_right 0 0 5 6 (125560671960009) true = box11968_2_gram10_right := by decide +kernel

private def box11968_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_2_gram10_left.bind (run row11968Orientation.signs 1 0x8265))).map Grid.toRows)
private def box11968_2_gram11_run0 : Option (Grid 12) := box11968_2_gram11_run0Rows.map Grid.ofRows
private theorem box11968_2_gram11_run0_eq : (box11968_2_gram10_left.bind (run row11968Orientation.signs 1 0x8265)) = box11968_2_gram11_run0 := by decide +kernel

private theorem box11968_2_gram11_run : box11968_2_gram10_left.bind (run row11968Orientation.signs 1 0x8265) = box11968_2_gram11_run0 :=
  box11968_2_gram11_run0_eq

private def box11968_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_2_gram11_run0 0 0 5 11 (-63039195157743) false).map Grid.toRows)
private def box11968_2_gram11_left : Option (Grid 12) := box11968_2_gram11_leftRows.map Grid.ofRows
private theorem box11968_2_gram11_left_eq : splitChild? row11968Orientation.signs box11968_2_gram11_run0 0 0 5 11 (-63039195157743) false = box11968_2_gram11_left := by decide +kernel

private def box11968_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_2_gram11_run0 0 0 5 11 (-63039195157743) true).map Grid.toRows)
private def box11968_2_gram11_right : Option (Grid 12) := box11968_2_gram11_rightRows.map Grid.ofRows
private theorem box11968_2_gram11_right_eq : splitChild? row11968Orientation.signs box11968_2_gram11_run0 0 0 5 11 (-63039195157743) true = box11968_2_gram11_right := by decide +kernel

private theorem box11968_2_gram12_run : box11968_2_gram11_left.bind (run row11968Orientation.signs 0 0x0) = box11968_2_gram11_left :=
  run_from_zero row11968Orientation.signs 0 box11968_2_gram11_left

private def box11968_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_2_gram11_left 0 0 5 6 (85892912510358) false).map Grid.toRows)
private def box11968_2_gram12_left : Option (Grid 12) := box11968_2_gram12_leftRows.map Grid.ofRows
private theorem box11968_2_gram12_left_eq : splitChild? row11968Orientation.signs box11968_2_gram11_left 0 0 5 6 (85892912510358) false = box11968_2_gram12_left := by decide +kernel

private def box11968_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_2_gram11_left 0 0 5 6 (85892912510358) true).map Grid.toRows)
private def box11968_2_gram12_right : Option (Grid 12) := box11968_2_gram12_rightRows.map Grid.ofRows
private theorem box11968_2_gram12_right_eq : splitChild? row11968Orientation.signs box11968_2_gram11_left 0 0 5 6 (85892912510358) true = box11968_2_gram12_right := by decide +kernel

private def box11968_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_2_gram12_left.bind (run row11968Orientation.signs 28 0x9321213032102197729593729172973297219321213021979586328593658265978365929172973287322130538692863286936582655362))).map Grid.toRows)
private def box11968_2_gram13_run0 : Option (Grid 12) := box11968_2_gram13_run0Rows.map Grid.ofRows
private theorem box11968_2_gram13_run0_eq : (box11968_2_gram12_left.bind (run row11968Orientation.signs 28 0x9321213032102197729593729172973297219321213021979586328593658265978365929172973287322130538692863286936582655362)) = box11968_2_gram13_run0 := by decide +kernel

private theorem box11968_2_gram13_run : box11968_2_gram12_left.bind (run row11968Orientation.signs 28 0x9321213032102197729593729172973297219321213021979586328593658265978365929172973287322130538692863286936582655362) = box11968_2_gram13_run0 :=
  box11968_2_gram13_run0_eq

def box11968_2_gram13 : Tree 12 := .close 28 0x9321213032102197729593729172973297219321213021979586328593658265978365929172973287322130538692863286936582655362
private theorem box11968_2_gram13_checked : box11968_2_gram13.checkToFrom row11968Orientation.signs (fun _ => false) box11968_2_gram12_left = true :=
  Tree.checkToFrom_close_eq box11968_2_gram13_run (by decide +kernel)

private theorem box11968_2_gram14_run : box11968_2_gram12_right.bind (run row11968Orientation.signs 0 0x0) = box11968_2_gram12_right :=
  run_from_zero row11968Orientation.signs 0 box11968_2_gram12_right

private def box11968_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_2_gram12_right 0 0 5 11 (-86682027774671) false).map Grid.toRows)
private def box11968_2_gram14_left : Option (Grid 12) := box11968_2_gram14_leftRows.map Grid.ofRows
private theorem box11968_2_gram14_left_eq : splitChild? row11968Orientation.signs box11968_2_gram12_right 0 0 5 11 (-86682027774671) false = box11968_2_gram14_left := by decide +kernel

private def box11968_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_2_gram12_right 0 0 5 11 (-86682027774671) true).map Grid.toRows)
private def box11968_2_gram14_right : Option (Grid 12) := box11968_2_gram14_rightRows.map Grid.ofRows
private theorem box11968_2_gram14_right_eq : splitChild? row11968Orientation.signs box11968_2_gram12_right 0 0 5 11 (-86682027774671) true = box11968_2_gram14_right := by decide +kernel

private def box11968_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_2_gram14_left.bind (run row11968Orientation.signs 2 0xa7b5a2b5))).map Grid.toRows)
private def box11968_2_gram15_run0 : Option (Grid 12) := box11968_2_gram15_run0Rows.map Grid.ofRows
private theorem box11968_2_gram15_run0_eq : (box11968_2_gram14_left.bind (run row11968Orientation.signs 2 0xa7b5a2b5)) = box11968_2_gram15_run0 := by decide +kernel

private theorem box11968_2_gram15_run : box11968_2_gram14_left.bind (run row11968Orientation.signs 2 0xa7b5a2b5) = box11968_2_gram15_run0 :=
  box11968_2_gram15_run0_eq

private def box11968_2_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_2_gram15_run0 0 0 5 6 (105726792235183) false).map Grid.toRows)
private def box11968_2_gram15_left : Option (Grid 12) := box11968_2_gram15_leftRows.map Grid.ofRows
private theorem box11968_2_gram15_left_eq : splitChild? row11968Orientation.signs box11968_2_gram15_run0 0 0 5 6 (105726792235183) false = box11968_2_gram15_left := by decide +kernel

private def box11968_2_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_2_gram15_run0 0 0 5 6 (105726792235183) true).map Grid.toRows)
private def box11968_2_gram15_right : Option (Grid 12) := box11968_2_gram15_rightRows.map Grid.ofRows
private theorem box11968_2_gram15_right_eq : splitChild? row11968Orientation.signs box11968_2_gram15_run0 0 0 5 6 (105726792235183) true = box11968_2_gram15_right := by decide +kernel

private def box11968_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_2_gram15_left.bind (run row11968Orientation.signs 25 0x923193212130321021a72197a2857285a875a194978387b5a975978391729732873221309586928632868765936582655362))).map Grid.toRows)
private def box11968_2_gram16_run0 : Option (Grid 12) := box11968_2_gram16_run0Rows.map Grid.ofRows
private theorem box11968_2_gram16_run0_eq : (box11968_2_gram15_left.bind (run row11968Orientation.signs 25 0x923193212130321021a72197a2857285a875a194978387b5a975978391729732873221309586928632868765936582655362)) = box11968_2_gram16_run0 := by decide +kernel

private theorem box11968_2_gram16_run : box11968_2_gram15_left.bind (run row11968Orientation.signs 25 0x923193212130321021a72197a2857285a875a194978387b5a975978391729732873221309586928632868765936582655362) = box11968_2_gram16_run0 :=
  box11968_2_gram16_run0_eq

def box11968_2_gram16 : Tree 12 := .close 25 0x923193212130321021a72197a2857285a875a194978387b5a975978391729732873221309586928632868765936582655362
private theorem box11968_2_gram16_checked : box11968_2_gram16.checkToFrom row11968Orientation.signs (fun _ => false) box11968_2_gram15_left = true :=
  Tree.checkToFrom_close_eq box11968_2_gram16_run (by decide +kernel)

private def box11968_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_2_gram15_right.bind (run row11968Orientation.signs 15 0xa19491729732936553b7a985b37221309586b2869286327676b5a2858265))).map Grid.toRows)
private def box11968_2_gram17_run0 : Option (Grid 12) := box11968_2_gram17_run0Rows.map Grid.ofRows
private theorem box11968_2_gram17_run0_eq : (box11968_2_gram15_right.bind (run row11968Orientation.signs 15 0xa19491729732936553b7a985b37221309586b2869286327676b5a2858265)) = box11968_2_gram17_run0 := by decide +kernel

private theorem box11968_2_gram17_run : box11968_2_gram15_right.bind (run row11968Orientation.signs 15 0xa19491729732936553b7a985b37221309586b2869286327676b5a2858265) = box11968_2_gram17_run0 :=
  box11968_2_gram17_run0_eq

private def box11968_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_2_gram17_run0 0 0 5 11 (-98503444083135) false).map Grid.toRows)
private def box11968_2_gram17_left : Option (Grid 12) := box11968_2_gram17_leftRows.map Grid.ofRows
private theorem box11968_2_gram17_left_eq : splitChild? row11968Orientation.signs box11968_2_gram17_run0 0 0 5 11 (-98503444083135) false = box11968_2_gram17_left := by decide +kernel

private def box11968_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_2_gram17_run0 0 0 5 11 (-98503444083135) true).map Grid.toRows)
private def box11968_2_gram17_right : Option (Grid 12) := box11968_2_gram17_rightRows.map Grid.ofRows
private theorem box11968_2_gram17_right_eq : splitChild? row11968Orientation.signs box11968_2_gram17_run0 0 0 5 11 (-98503444083135) true = box11968_2_gram17_right := by decide +kernel

private def box11968_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_2_gram17_left.bind (run row11968Orientation.signs 6 0xa194a172a952a271a7b5a2b5))).map Grid.toRows)
private def box11968_2_gram18_run0 : Option (Grid 12) := box11968_2_gram18_run0Rows.map Grid.ofRows
private theorem box11968_2_gram18_run0_eq : (box11968_2_gram17_left.bind (run row11968Orientation.signs 6 0xa194a172a952a271a7b5a2b5)) = box11968_2_gram18_run0 := by decide +kernel

private theorem box11968_2_gram18_run : box11968_2_gram17_left.bind (run row11968Orientation.signs 6 0xa194a172a952a271a7b5a2b5) = box11968_2_gram18_run0 :=
  box11968_2_gram18_run0_eq

def box11968_2_gram18 : Tree 12 := .close 6 0xa194a172a952a271a7b5a2b5
private theorem box11968_2_gram18_checked : box11968_2_gram18.checkToFrom row11968Orientation.signs (fun _ => false) box11968_2_gram17_left = true :=
  Tree.checkToFrom_close_eq box11968_2_gram18_run (by decide +kernel)

private def box11968_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_2_gram17_right.bind (run row11968Orientation.signs 6 0x91a4a172a952a271a7b5a2b5))).map Grid.toRows)
private def box11968_2_gram19_run0 : Option (Grid 12) := box11968_2_gram19_run0Rows.map Grid.ofRows
private theorem box11968_2_gram19_run0_eq : (box11968_2_gram17_right.bind (run row11968Orientation.signs 6 0x91a4a172a952a271a7b5a2b5)) = box11968_2_gram19_run0 := by decide +kernel

private theorem box11968_2_gram19_run : box11968_2_gram17_right.bind (run row11968Orientation.signs 6 0x91a4a172a952a271a7b5a2b5) = box11968_2_gram19_run0 :=
  box11968_2_gram19_run0_eq

def box11968_2_gram19 : Tree 12 := .close 6 0x91a4a172a952a271a7b5a2b5
private theorem box11968_2_gram19_checked : box11968_2_gram19.checkToFrom row11968Orientation.signs (fun _ => false) box11968_2_gram17_right = true :=
  Tree.checkToFrom_close_eq box11968_2_gram19_run (by decide +kernel)

def box11968_2_gram17 : Tree 12 := .split 15 0xa19491729732936553b7a985b37221309586b2869286327676b5a2858265 5 11 (-98503444083135) box11968_2_gram18 box11968_2_gram19
private theorem box11968_2_gram17_checked : box11968_2_gram17.checkToFrom row11968Orientation.signs (fun _ => false) box11968_2_gram15_right = true :=
  Tree.checkToFrom_split_eq box11968_2_gram17_run box11968_2_gram17_left_eq box11968_2_gram17_right_eq box11968_2_gram18_checked box11968_2_gram19_checked

def box11968_2_gram15 : Tree 12 := .split 2 0xa7b5a2b5 5 6 (105726792235183) box11968_2_gram16 box11968_2_gram17
private theorem box11968_2_gram15_checked : box11968_2_gram15.checkToFrom row11968Orientation.signs (fun _ => false) box11968_2_gram14_left = true :=
  Tree.checkToFrom_split_eq box11968_2_gram15_run box11968_2_gram15_left_eq box11968_2_gram15_right_eq box11968_2_gram16_checked box11968_2_gram17_checked

private def box11968_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_2_gram14_right.bind (run row11968Orientation.signs 4 0x978387b587baa7b5))).map Grid.toRows)
private def box11968_2_gram20_run0 : Option (Grid 12) := box11968_2_gram20_run0Rows.map Grid.ofRows
private theorem box11968_2_gram20_run0_eq : (box11968_2_gram14_right.bind (run row11968Orientation.signs 4 0x978387b587baa7b5)) = box11968_2_gram20_run0 := by decide +kernel

private theorem box11968_2_gram20_run : box11968_2_gram14_right.bind (run row11968Orientation.signs 4 0x978387b587baa7b5) = box11968_2_gram20_run0 :=
  box11968_2_gram20_run0_eq

private def box11968_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_2_gram20_run0 0 0 5 6 (105726792235183) false).map Grid.toRows)
private def box11968_2_gram20_left : Option (Grid 12) := box11968_2_gram20_leftRows.map Grid.ofRows
private theorem box11968_2_gram20_left_eq : splitChild? row11968Orientation.signs box11968_2_gram20_run0 0 0 5 6 (105726792235183) false = box11968_2_gram20_left := by decide +kernel

private def box11968_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_2_gram20_run0 0 0 5 6 (105726792235183) true).map Grid.toRows)
private def box11968_2_gram20_right : Option (Grid 12) := box11968_2_gram20_rightRows.map Grid.ofRows
private theorem box11968_2_gram20_right_eq : splitChild? row11968Orientation.signs box11968_2_gram20_run0 0 0 5 6 (105726792235183) true = box11968_2_gram20_right := by decide +kernel

private def box11968_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_2_gram20_left.bind (run row11968Orientation.signs 18 0x9231932121303210219797b67685b9659765917297322130958692863286936582655362))).map Grid.toRows)
private def box11968_2_gram21_run0 : Option (Grid 12) := box11968_2_gram21_run0Rows.map Grid.ofRows
private theorem box11968_2_gram21_run0_eq : (box11968_2_gram20_left.bind (run row11968Orientation.signs 18 0x9231932121303210219797b67685b9659765917297322130958692863286936582655362)) = box11968_2_gram21_run0 := by decide +kernel

private theorem box11968_2_gram21_run : box11968_2_gram20_left.bind (run row11968Orientation.signs 18 0x9231932121303210219797b67685b9659765917297322130958692863286936582655362) = box11968_2_gram21_run0 :=
  box11968_2_gram21_run0_eq

def box11968_2_gram21 : Tree 12 := .close 18 0x9231932121303210219797b67685b9659765917297322130958692863286936582655362
private theorem box11968_2_gram21_checked : box11968_2_gram21.checkToFrom row11968Orientation.signs (fun _ => false) box11968_2_gram20_left = true :=
  Tree.checkToFrom_close_eq box11968_2_gram21_run (by decide +kernel)

private def box11968_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_2_gram20_right.bind (run row11968Orientation.signs 27 0x91a4a1729172a952a2712130321021979785a2857285a875a194978291728762a9522130958692863276a2b57685b285a28572858265))).map Grid.toRows)
private def box11968_2_gram22_run0 : Option (Grid 12) := box11968_2_gram22_run0Rows.map Grid.ofRows
private theorem box11968_2_gram22_run0_eq : (box11968_2_gram20_right.bind (run row11968Orientation.signs 27 0x91a4a1729172a952a2712130321021979785a2857285a875a194978291728762a9522130958692863276a2b57685b285a28572858265)) = box11968_2_gram22_run0 := by decide +kernel

private theorem box11968_2_gram22_run : box11968_2_gram20_right.bind (run row11968Orientation.signs 27 0x91a4a1729172a952a2712130321021979785a2857285a875a194978291728762a9522130958692863276a2b57685b285a28572858265) = box11968_2_gram22_run0 :=
  box11968_2_gram22_run0_eq

def box11968_2_gram22 : Tree 12 := .close 27 0x91a4a1729172a952a2712130321021979785a2857285a875a194978291728762a9522130958692863276a2b57685b285a28572858265
private theorem box11968_2_gram22_checked : box11968_2_gram22.checkToFrom row11968Orientation.signs (fun _ => false) box11968_2_gram20_right = true :=
  Tree.checkToFrom_close_eq box11968_2_gram22_run (by decide +kernel)

def box11968_2_gram20 : Tree 12 := .split 4 0x978387b587baa7b5 5 6 (105726792235183) box11968_2_gram21 box11968_2_gram22
private theorem box11968_2_gram20_checked : box11968_2_gram20.checkToFrom row11968Orientation.signs (fun _ => false) box11968_2_gram14_right = true :=
  Tree.checkToFrom_split_eq box11968_2_gram20_run box11968_2_gram20_left_eq box11968_2_gram20_right_eq box11968_2_gram21_checked box11968_2_gram22_checked

def box11968_2_gram14 : Tree 12 := .split 0 0x0 5 11 (-86682027774671) box11968_2_gram15 box11968_2_gram20
private theorem box11968_2_gram14_checked : box11968_2_gram14.checkToFrom row11968Orientation.signs (fun _ => false) box11968_2_gram12_right = true :=
  Tree.checkToFrom_split_eq box11968_2_gram14_run box11968_2_gram14_left_eq box11968_2_gram14_right_eq box11968_2_gram15_checked box11968_2_gram20_checked

def box11968_2_gram12 : Tree 12 := .split 0 0x0 5 6 (85892912510358) box11968_2_gram13 box11968_2_gram14
private theorem box11968_2_gram12_checked : box11968_2_gram12.checkToFrom row11968Orientation.signs (fun _ => false) box11968_2_gram11_left = true :=
  Tree.checkToFrom_split_eq box11968_2_gram12_run box11968_2_gram12_left_eq box11968_2_gram12_right_eq box11968_2_gram13_checked box11968_2_gram14_checked

private def box11968_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_2_gram11_right.bind (run row11968Orientation.signs 32 0x32a1a2312130321021a72197a387a87591a4a194a1729172a94121303210a3b721977285a975a1949783a172917221303210219787b5a2b5b3857285a975936597832130b5a753873276a7b587b593657683b5a75387a7b587b5b5a7a7b587bab5a7a7b5b285))).map Grid.toRows)
private def box11968_2_gram23_run0 : Option (Grid 12) := box11968_2_gram23_run0Rows.map Grid.ofRows
private theorem box11968_2_gram23_run0_eq : (box11968_2_gram11_right.bind (run row11968Orientation.signs 32 0x32a1a2312130321021a72197a387a87591a4a194a1729172a94121303210a3b721977285a975a1949783a172917221303210219787b5a2b5b3857285a975936597832130b5a753873276a7b587b593657683b5a75387a7b587b5b5a7a7b587bab5a7a7b5b285)) = box11968_2_gram23_run0 := by decide +kernel

private def box11968_2_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_2_gram23_run0.bind (run row11968Orientation.signs 19 0x32a1a2312130321021a72197a387a87591a4a194a1729172a94121303210a3b721977285a975))).map Grid.toRows)
private def box11968_2_gram23_run32 : Option (Grid 12) := box11968_2_gram23_run32Rows.map Grid.ofRows
private theorem box11968_2_gram23_run32_eq : (box11968_2_gram23_run0.bind (run row11968Orientation.signs 19 0x32a1a2312130321021a72197a387a87591a4a194a1729172a94121303210a3b721977285a975)) = box11968_2_gram23_run32 := by decide +kernel

private theorem box11968_2_gram23_run : box11968_2_gram11_right.bind (run row11968Orientation.signs 51 0x32a1a2312130321021a72197a387a87591a4a194a1729172a94121303210a3b721977285a975a1949783a172917221303210219787b5a2b5b3857285a975936597832130b5a753873276a7b587b593657683b5a75387a7b587b5b5a7a7b587bab5a7a7b5b285) = box11968_2_gram23_run32 :=
  run_from_eq row11968Orientation.signs 32 19 0x32a1a2312130321021a72197a387a87591a4a194a1729172a94121303210a3b721977285a975a1949783a172917221303210219787b5a2b5b3857285a975936597832130b5a753873276a7b587b593657683b5a75387a7b587b5b5a7a7b587bab5a7a7b5b285 box11968_2_gram23_run0_eq (box11968_2_gram23_run32_eq)

def box11968_2_gram23 : Tree 12 := .close 51 0x32a1a2312130321021a72197a387a87591a4a194a1729172a94121303210a3b721977285a975a1949783a172917221303210219787b5a2b5b3857285a975936597832130b5a753873276a7b587b593657683b5a75387a7b587b5b5a7a7b587bab5a7a7b5b285
private theorem box11968_2_gram23_checked : box11968_2_gram23.checkToFrom row11968Orientation.signs (fun _ => false) box11968_2_gram11_right = true :=
  Tree.checkToFrom_close_eq box11968_2_gram23_run (by decide +kernel)

def box11968_2_gram11 : Tree 12 := .split 1 0x8265 5 11 (-63039195157743) box11968_2_gram12 box11968_2_gram23
private theorem box11968_2_gram11_checked : box11968_2_gram11.checkToFrom row11968Orientation.signs (fun _ => false) box11968_2_gram10_left = true :=
  Tree.checkToFrom_split_eq box11968_2_gram11_run box11968_2_gram11_left_eq box11968_2_gram11_right_eq box11968_2_gram12_checked box11968_2_gram23_checked

private def box11968_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_2_gram10_right.bind (run row11968Orientation.signs 2 0x61306032))).map Grid.toRows)
private def box11968_2_gram24_run0 : Option (Grid 12) := box11968_2_gram24_run0Rows.map Grid.ofRows
private theorem box11968_2_gram24_run0_eq : (box11968_2_gram10_right.bind (run row11968Orientation.signs 2 0x61306032)) = box11968_2_gram24_run0 := by decide +kernel

private theorem box11968_2_gram24_run : box11968_2_gram10_right.bind (run row11968Orientation.signs 2 0x61306032) = box11968_2_gram24_run0 :=
  box11968_2_gram24_run0_eq

private def box11968_2_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_2_gram24_run0 0 0 5 11 (-63039195157743) false).map Grid.toRows)
private def box11968_2_gram24_left : Option (Grid 12) := box11968_2_gram24_leftRows.map Grid.ofRows
private theorem box11968_2_gram24_left_eq : splitChild? row11968Orientation.signs box11968_2_gram24_run0 0 0 5 11 (-63039195157743) false = box11968_2_gram24_left := by decide +kernel

private def box11968_2_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_2_gram24_run0 0 0 5 11 (-63039195157743) true).map Grid.toRows)
private def box11968_2_gram24_right : Option (Grid 12) := box11968_2_gram24_rightRows.map Grid.ofRows
private theorem box11968_2_gram24_right_eq : splitChild? row11968Orientation.signs box11968_2_gram24_run0 0 0 5 11 (-63039195157743) true = box11968_2_gram24_right := by decide +kernel

private theorem box11968_2_gram25_run : box11968_2_gram24_left.bind (run row11968Orientation.signs 0 0x0) = box11968_2_gram24_left :=
  run_from_zero row11968Orientation.signs 0 box11968_2_gram24_left

private def box11968_2_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_2_gram24_left 0 0 5 6 (152282650967763) false).map Grid.toRows)
private def box11968_2_gram25_left : Option (Grid 12) := box11968_2_gram25_leftRows.map Grid.ofRows
private theorem box11968_2_gram25_left_eq : splitChild? row11968Orientation.signs box11968_2_gram24_left 0 0 5 6 (152282650967763) false = box11968_2_gram25_left := by decide +kernel

private def box11968_2_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_2_gram24_left 0 0 5 6 (152282650967763) true).map Grid.toRows)
private def box11968_2_gram25_right : Option (Grid 12) := box11968_2_gram25_rightRows.map Grid.ofRows
private theorem box11968_2_gram25_right_eq : splitChild? row11968Orientation.signs box11968_2_gram24_left 0 0 5 6 (152282650967763) true = box11968_2_gram25_right := by decide +kernel

private def box11968_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_2_gram25_left.bind (run row11968Orientation.signs 4 0x9586b28692868265))).map Grid.toRows)
private def box11968_2_gram26_run0 : Option (Grid 12) := box11968_2_gram26_run0Rows.map Grid.ofRows
private theorem box11968_2_gram26_run0_eq : (box11968_2_gram25_left.bind (run row11968Orientation.signs 4 0x9586b28692868265)) = box11968_2_gram26_run0 := by decide +kernel

private theorem box11968_2_gram26_run : box11968_2_gram25_left.bind (run row11968Orientation.signs 4 0x9586b28692868265) = box11968_2_gram26_run0 :=
  box11968_2_gram26_run0_eq

private def box11968_2_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_2_gram26_run0 0 0 5 11 (-86682027774671) false).map Grid.toRows)
private def box11968_2_gram26_left : Option (Grid 12) := box11968_2_gram26_leftRows.map Grid.ofRows
private theorem box11968_2_gram26_left_eq : splitChild? row11968Orientation.signs box11968_2_gram26_run0 0 0 5 11 (-86682027774671) false = box11968_2_gram26_left := by decide +kernel

private def box11968_2_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_2_gram26_run0 0 0 5 11 (-86682027774671) true).map Grid.toRows)
private def box11968_2_gram26_right : Option (Grid 12) := box11968_2_gram26_rightRows.map Grid.ofRows
private theorem box11968_2_gram26_right_eq : splitChild? row11968Orientation.signs box11968_2_gram26_run0 0 0 5 11 (-86682027774671) true = box11968_2_gram26_right := by decide +kernel

private def box11968_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_2_gram26_left.bind (run row11968Orientation.signs 1 0xb065))).map Grid.toRows)
private def box11968_2_gram27_run0 : Option (Grid 12) := box11968_2_gram27_run0Rows.map Grid.ofRows
private theorem box11968_2_gram27_run0_eq : (box11968_2_gram26_left.bind (run row11968Orientation.signs 1 0xb065)) = box11968_2_gram27_run0 := by decide +kernel

private theorem box11968_2_gram27_run : box11968_2_gram26_left.bind (run row11968Orientation.signs 1 0xb065) = box11968_2_gram27_run0 :=
  box11968_2_gram27_run0_eq

def box11968_2_gram27 : Tree 12 := .close 1 0xb065
private theorem box11968_2_gram27_checked : box11968_2_gram27.checkToFrom row11968Orientation.signs (fun _ => false) box11968_2_gram26_left = true :=
  Tree.checkToFrom_close_eq box11968_2_gram27_run (by decide +kernel)

private def box11968_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_2_gram26_right.bind (run row11968Orientation.signs 27 0xa3212130321021a72197a37672a591a4a194a952a27197857685a285a1949172978687b5213087baa3b7a9863276a7b5a6b576b5a2b5))).map Grid.toRows)
private def box11968_2_gram28_run0 : Option (Grid 12) := box11968_2_gram28_run0Rows.map Grid.ofRows
private theorem box11968_2_gram28_run0_eq : (box11968_2_gram26_right.bind (run row11968Orientation.signs 27 0xa3212130321021a72197a37672a591a4a194a952a27197857685a285a1949172978687b5213087baa3b7a9863276a7b5a6b576b5a2b5)) = box11968_2_gram28_run0 := by decide +kernel

private theorem box11968_2_gram28_run : box11968_2_gram26_right.bind (run row11968Orientation.signs 27 0xa3212130321021a72197a37672a591a4a194a952a27197857685a285a1949172978687b5213087baa3b7a9863276a7b5a6b576b5a2b5) = box11968_2_gram28_run0 :=
  box11968_2_gram28_run0_eq

def box11968_2_gram28 : Tree 12 := .close 27 0xa3212130321021a72197a37672a591a4a194a952a27197857685a285a1949172978687b5213087baa3b7a9863276a7b5a6b576b5a2b5
private theorem box11968_2_gram28_checked : box11968_2_gram28.checkToFrom row11968Orientation.signs (fun _ => false) box11968_2_gram26_right = true :=
  Tree.checkToFrom_close_eq box11968_2_gram28_run (by decide +kernel)

def box11968_2_gram26 : Tree 12 := .split 4 0x9586b28692868265 5 11 (-86682027774671) box11968_2_gram27 box11968_2_gram28
private theorem box11968_2_gram26_checked : box11968_2_gram26.checkToFrom row11968Orientation.signs (fun _ => false) box11968_2_gram25_left = true :=
  Tree.checkToFrom_split_eq box11968_2_gram26_run box11968_2_gram26_left_eq box11968_2_gram26_right_eq box11968_2_gram27_checked box11968_2_gram28_checked

private def box11968_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_2_gram25_right.bind (run row11968Orientation.signs 1 0xb065))).map Grid.toRows)
private def box11968_2_gram29_run0 : Option (Grid 12) := box11968_2_gram29_run0Rows.map Grid.ofRows
private theorem box11968_2_gram29_run0_eq : (box11968_2_gram25_right.bind (run row11968Orientation.signs 1 0xb065)) = box11968_2_gram29_run0 := by decide +kernel

private theorem box11968_2_gram29_run : box11968_2_gram25_right.bind (run row11968Orientation.signs 1 0xb065) = box11968_2_gram29_run0 :=
  box11968_2_gram29_run0_eq

def box11968_2_gram29 : Tree 12 := .close 1 0xb065
private theorem box11968_2_gram29_checked : box11968_2_gram29.checkToFrom row11968Orientation.signs (fun _ => false) box11968_2_gram25_right = true :=
  Tree.checkToFrom_close_eq box11968_2_gram29_run (by decide +kernel)

def box11968_2_gram25 : Tree 12 := .split 0 0x0 5 6 (152282650967763) box11968_2_gram26 box11968_2_gram29
private theorem box11968_2_gram25_checked : box11968_2_gram25.checkToFrom row11968Orientation.signs (fun _ => false) box11968_2_gram24_left = true :=
  Tree.checkToFrom_split_eq box11968_2_gram25_run box11968_2_gram25_left_eq box11968_2_gram25_right_eq box11968_2_gram26_checked box11968_2_gram29_checked

private def box11968_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_2_gram24_right.bind (run row11968Orientation.signs 27 0xa194a183816361a7a986a376a6b57685a875a19491726172213065b8a3b7b5a7a98697863276a7b587b5a6b5768587ba65b8b5a7a7b5))).map Grid.toRows)
private def box11968_2_gram30_run0 : Option (Grid 12) := box11968_2_gram30_run0Rows.map Grid.ofRows
private theorem box11968_2_gram30_run0_eq : (box11968_2_gram24_right.bind (run row11968Orientation.signs 27 0xa194a183816361a7a986a376a6b57685a875a19491726172213065b8a3b7b5a7a98697863276a7b587b5a6b5768587ba65b8b5a7a7b5)) = box11968_2_gram30_run0 := by decide +kernel

private theorem box11968_2_gram30_run : box11968_2_gram24_right.bind (run row11968Orientation.signs 27 0xa194a183816361a7a986a376a6b57685a875a19491726172213065b8a3b7b5a7a98697863276a7b587b5a6b5768587ba65b8b5a7a7b5) = box11968_2_gram30_run0 :=
  box11968_2_gram30_run0_eq

def box11968_2_gram30 : Tree 12 := .close 27 0xa194a183816361a7a986a376a6b57685a875a19491726172213065b8a3b7b5a7a98697863276a7b587b5a6b5768587ba65b8b5a7a7b5
private theorem box11968_2_gram30_checked : box11968_2_gram30.checkToFrom row11968Orientation.signs (fun _ => false) box11968_2_gram24_right = true :=
  Tree.checkToFrom_close_eq box11968_2_gram30_run (by decide +kernel)

def box11968_2_gram24 : Tree 12 := .split 2 0x61306032 5 11 (-63039195157743) box11968_2_gram25 box11968_2_gram30
private theorem box11968_2_gram24_checked : box11968_2_gram24.checkToFrom row11968Orientation.signs (fun _ => false) box11968_2_gram10_right = true :=
  Tree.checkToFrom_split_eq box11968_2_gram24_run box11968_2_gram24_left_eq box11968_2_gram24_right_eq box11968_2_gram25_checked box11968_2_gram30_checked

def box11968_2_gram10 : Tree 12 := .split 0 0x0 5 6 (125560671960009) box11968_2_gram11 box11968_2_gram24
private theorem box11968_2_gram10_checked : box11968_2_gram10.checkToFrom row11968Orientation.signs (fun _ => false) box11968_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box11968_2_gram10_run box11968_2_gram10_left_eq box11968_2_gram10_right_eq box11968_2_gram11_checked box11968_2_gram24_checked

def box11968_2_gram0 : Tree 12 := .split 5 0xb372b2636592b3729762 5 11 (-110324860391599) box11968_2_gram1 box11968_2_gram10
private theorem box11968_2_gram0_checked : box11968_2_gram0.checkToFrom row11968Orientation.signs (fun _ => false) box11968_2_start = true :=
  Tree.checkToFrom_split_eq box11968_2_gram0_run box11968_2_gram0_left_eq box11968_2_gram0_right_eq box11968_2_gram1_checked box11968_2_gram10_checked

def box11968_2 : CoherenceTree 12 := .box box11968_2_gram0

theorem box11968_2_checked : box11968_2.withAngles row11968Pattern row11968Orientation.signs row11968Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11968Pattern) (s := row11968Orientation.signs) (cuts := row11968Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box11968_2_gram0)
    box11968_2_start_eq box11968_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
