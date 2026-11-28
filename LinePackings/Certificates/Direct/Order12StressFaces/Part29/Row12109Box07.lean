module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12109 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12109_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12109Pattern row12109Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box12109_7_start : Option (Grid 12) := box12109_7_startRows.map Grid.ofRows
private theorem box12109_7_start_eq : (some (angleStart row12109Pattern row12109Cuts (206373934487043, 206743370393976))) = box12109_7_start := by decide +kernel

private def box12109_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_7_start.bind (run row12109Orientation.signs 4 0x321075b891742130))).map Grid.toRows)
private def box12109_7_gram0_run0 : Option (Grid 12) := box12109_7_gram0_run0Rows.map Grid.ofRows
private theorem box12109_7_gram0_run0_eq : (box12109_7_start.bind (run row12109Orientation.signs 4 0x321075b891742130)) = box12109_7_gram0_run0 := by decide +kernel

private theorem box12109_7_gram0_run : box12109_7_start.bind (run row12109Orientation.signs 4 0x321075b891742130) = box12109_7_gram0_run0 :=
  box12109_7_gram0_run0_eq

private def box12109_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_7_gram0_run0 0 0 2 8 (-113944985933378) false).map Grid.toRows)
private def box12109_7_gram0_left : Option (Grid 12) := box12109_7_gram0_leftRows.map Grid.ofRows
private theorem box12109_7_gram0_left_eq : splitChild? row12109Orientation.signs box12109_7_gram0_run0 0 0 2 8 (-113944985933378) false = box12109_7_gram0_left := by decide +kernel

private def box12109_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_7_gram0_run0 0 0 2 8 (-113944985933378) true).map Grid.toRows)
private def box12109_7_gram0_right : Option (Grid 12) := box12109_7_gram0_rightRows.map Grid.ofRows
private theorem box12109_7_gram0_right_eq : splitChild? row12109Orientation.signs box12109_7_gram0_run0 0 0 2 8 (-113944985933378) true = box12109_7_gram0_right := by decide +kernel

private def box12109_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_7_gram0_left.bind (run row12109Orientation.signs 4 0x72b6b28572853280))).map Grid.toRows)
private def box12109_7_gram1_run0 : Option (Grid 12) := box12109_7_gram1_run0Rows.map Grid.ofRows
private theorem box12109_7_gram1_run0_eq : (box12109_7_gram0_left.bind (run row12109Orientation.signs 4 0x72b6b28572853280)) = box12109_7_gram1_run0 := by decide +kernel

private theorem box12109_7_gram1_run : box12109_7_gram0_left.bind (run row12109Orientation.signs 4 0x72b6b28572853280) = box12109_7_gram1_run0 :=
  box12109_7_gram1_run0_eq

private def box12109_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_7_gram1_run0 0 0 2 3 (78040691734400) false).map Grid.toRows)
private def box12109_7_gram1_left : Option (Grid 12) := box12109_7_gram1_leftRows.map Grid.ofRows
private theorem box12109_7_gram1_left_eq : splitChild? row12109Orientation.signs box12109_7_gram1_run0 0 0 2 3 (78040691734400) false = box12109_7_gram1_left := by decide +kernel

private def box12109_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_7_gram1_run0 0 0 2 3 (78040691734400) true).map Grid.toRows)
private def box12109_7_gram1_right : Option (Grid 12) := box12109_7_gram1_rightRows.map Grid.ofRows
private theorem box12109_7_gram1_right_eq : splitChild? row12109Orientation.signs box12109_7_gram1_run0 0 0 2 3 (78040691734400) true = box12109_7_gram1_right := by decide +kernel

private theorem box12109_7_gram2_run : box12109_7_gram1_left.bind (run row12109Orientation.signs 0 0x0) = box12109_7_gram1_left :=
  run_from_zero row12109Orientation.signs 0 box12109_7_gram1_left

private def box12109_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_7_gram1_left 0 0 2 8 (-160344178163677) false).map Grid.toRows)
private def box12109_7_gram2_left : Option (Grid 12) := box12109_7_gram2_leftRows.map Grid.ofRows
private theorem box12109_7_gram2_left_eq : splitChild? row12109Orientation.signs box12109_7_gram1_left 0 0 2 8 (-160344178163677) false = box12109_7_gram2_left := by decide +kernel

private def box12109_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_7_gram1_left 0 0 2 8 (-160344178163677) true).map Grid.toRows)
private def box12109_7_gram2_right : Option (Grid 12) := box12109_7_gram2_rightRows.map Grid.ofRows
private theorem box12109_7_gram2_right_eq : splitChild? row12109Orientation.signs box12109_7_gram1_left 0 0 2 8 (-160344178163677) true = box12109_7_gram2_right := by decide +kernel

private def box12109_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_7_gram2_left.bind (run row12109Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12109_7_gram3_run0 : Option (Grid 12) := box12109_7_gram3_run0Rows.map Grid.ofRows
private theorem box12109_7_gram3_run0_eq : (box12109_7_gram2_left.bind (run row12109Orientation.signs 1 0x7283)) = box12109_7_gram3_run0 := by decide +kernel

private theorem box12109_7_gram3_run : box12109_7_gram2_left.bind (run row12109Orientation.signs 1 0x7283) = box12109_7_gram3_run0 :=
  box12109_7_gram3_run0_eq

private def box12109_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_7_gram3_run0 0 0 2 3 (48120141256568) false).map Grid.toRows)
private def box12109_7_gram3_left : Option (Grid 12) := box12109_7_gram3_leftRows.map Grid.ofRows
private theorem box12109_7_gram3_left_eq : splitChild? row12109Orientation.signs box12109_7_gram3_run0 0 0 2 3 (48120141256568) false = box12109_7_gram3_left := by decide +kernel

private def box12109_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_7_gram3_run0 0 0 2 3 (48120141256568) true).map Grid.toRows)
private def box12109_7_gram3_right : Option (Grid 12) := box12109_7_gram3_rightRows.map Grid.ofRows
private theorem box12109_7_gram3_right_eq : splitChild? row12109Orientation.signs box12109_7_gram3_run0 0 0 2 3 (48120141256568) true = box12109_7_gram3_right := by decide +kernel

private def box12109_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_7_gram3_left.bind (run row12109Orientation.signs 7 0x4297b2767283a253917292712130))).map Grid.toRows)
private def box12109_7_gram4_run0 : Option (Grid 12) := box12109_7_gram4_run0Rows.map Grid.ofRows
private theorem box12109_7_gram4_run0_eq : (box12109_7_gram3_left.bind (run row12109Orientation.signs 7 0x4297b2767283a253917292712130)) = box12109_7_gram4_run0 := by decide +kernel

private theorem box12109_7_gram4_run : box12109_7_gram3_left.bind (run row12109Orientation.signs 7 0x4297b2767283a253917292712130) = box12109_7_gram4_run0 :=
  box12109_7_gram4_run0_eq

private def box12109_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_7_gram4_run0 0 0 2 8 (-183543774278827) false).map Grid.toRows)
private def box12109_7_gram4_left : Option (Grid 12) := box12109_7_gram4_leftRows.map Grid.ofRows
private theorem box12109_7_gram4_left_eq : splitChild? row12109Orientation.signs box12109_7_gram4_run0 0 0 2 8 (-183543774278827) false = box12109_7_gram4_left := by decide +kernel

private def box12109_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_7_gram4_run0 0 0 2 8 (-183543774278827) true).map Grid.toRows)
private def box12109_7_gram4_right : Option (Grid 12) := box12109_7_gram4_rightRows.map Grid.ofRows
private theorem box12109_7_gram4_right_eq : splitChild? row12109Orientation.signs box12109_7_gram4_run0 0 0 2 8 (-183543774278827) true = box12109_7_gram4_right := by decide +kernel

private def box12109_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_7_gram4_left.bind (run row12109Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12109_7_gram5_run0 : Option (Grid 12) := box12109_7_gram5_run0Rows.map Grid.ofRows
private theorem box12109_7_gram5_run0_eq : (box12109_7_gram4_left.bind (run row12109Orientation.signs 1 0x8120)) = box12109_7_gram5_run0 := by decide +kernel

private theorem box12109_7_gram5_run : box12109_7_gram4_left.bind (run row12109Orientation.signs 1 0x8120) = box12109_7_gram5_run0 :=
  box12109_7_gram5_run0_eq

def box12109_7_gram5 : Tree 12 := .close 1 0x8120
private theorem box12109_7_gram5_checked : box12109_7_gram5.checkToFrom row12109Orientation.signs (fun _ => false) box12109_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box12109_7_gram5_run (by decide +kernel)

private def box12109_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_7_gram4_right.bind (run row12109Orientation.signs 24 0x92b6b9719271b1202197b296b1a491a4a194a1329271a9b7a253b4a2a3729172b96292714271219792b672b6b285b082))).map Grid.toRows)
private def box12109_7_gram6_run0 : Option (Grid 12) := box12109_7_gram6_run0Rows.map Grid.ofRows
private theorem box12109_7_gram6_run0_eq : (box12109_7_gram4_right.bind (run row12109Orientation.signs 24 0x92b6b9719271b1202197b296b1a491a4a194a1329271a9b7a253b4a2a3729172b96292714271219792b672b6b285b082)) = box12109_7_gram6_run0 := by decide +kernel

private theorem box12109_7_gram6_run : box12109_7_gram4_right.bind (run row12109Orientation.signs 24 0x92b6b9719271b1202197b296b1a491a4a194a1329271a9b7a253b4a2a3729172b96292714271219792b672b6b285b082) = box12109_7_gram6_run0 :=
  box12109_7_gram6_run0_eq

def box12109_7_gram6 : Tree 12 := .close 24 0x92b6b9719271b1202197b296b1a491a4a194a1329271a9b7a253b4a2a3729172b96292714271219792b672b6b285b082
private theorem box12109_7_gram6_checked : box12109_7_gram6.checkToFrom row12109Orientation.signs (fun _ => false) box12109_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box12109_7_gram6_run (by decide +kernel)

def box12109_7_gram4 : Tree 12 := .split 7 0x4297b2767283a253917292712130 2 8 (-183543774278827) box12109_7_gram5 box12109_7_gram6
private theorem box12109_7_gram4_checked : box12109_7_gram4.checkToFrom row12109Orientation.signs (fun _ => false) box12109_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box12109_7_gram4_run box12109_7_gram4_left_eq box12109_7_gram4_right_eq box12109_7_gram5_checked box12109_7_gram6_checked

private def box12109_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_7_gram3_right.bind (run row12109Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12109_7_gram7_run0 : Option (Grid 12) := box12109_7_gram7_run0Rows.map Grid.ofRows
private theorem box12109_7_gram7_run0_eq : (box12109_7_gram3_right.bind (run row12109Orientation.signs 1 0x8032)) = box12109_7_gram7_run0 := by decide +kernel

private theorem box12109_7_gram7_run : box12109_7_gram3_right.bind (run row12109Orientation.signs 1 0x8032) = box12109_7_gram7_run0 :=
  box12109_7_gram7_run0_eq

def box12109_7_gram7 : Tree 12 := .close 1 0x8032
private theorem box12109_7_gram7_checked : box12109_7_gram7.checkToFrom row12109Orientation.signs (fun _ => false) box12109_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box12109_7_gram7_run (by decide +kernel)

def box12109_7_gram3 : Tree 12 := .split 1 0x7283 2 3 (48120141256568) box12109_7_gram4 box12109_7_gram7
private theorem box12109_7_gram3_checked : box12109_7_gram3.checkToFrom row12109Orientation.signs (fun _ => false) box12109_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box12109_7_gram3_run box12109_7_gram3_left_eq box12109_7_gram3_right_eq box12109_7_gram4_checked box12109_7_gram7_checked

private def box12109_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_7_gram2_right.bind (run row12109Orientation.signs 3 0x92b672b6b285))).map Grid.toRows)
private def box12109_7_gram8_run0 : Option (Grid 12) := box12109_7_gram8_run0Rows.map Grid.ofRows
private theorem box12109_7_gram8_run0_eq : (box12109_7_gram2_right.bind (run row12109Orientation.signs 3 0x92b672b6b285)) = box12109_7_gram8_run0 := by decide +kernel

private theorem box12109_7_gram8_run : box12109_7_gram2_right.bind (run row12109Orientation.signs 3 0x92b672b6b285) = box12109_7_gram8_run0 :=
  box12109_7_gram8_run0_eq

private def box12109_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_7_gram8_run0 0 0 2 3 (49593646603590) false).map Grid.toRows)
private def box12109_7_gram8_left : Option (Grid 12) := box12109_7_gram8_leftRows.map Grid.ofRows
private theorem box12109_7_gram8_left_eq : splitChild? row12109Orientation.signs box12109_7_gram8_run0 0 0 2 3 (49593646603590) false = box12109_7_gram8_left := by decide +kernel

private def box12109_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_7_gram8_run0 0 0 2 3 (49593646603590) true).map Grid.toRows)
private def box12109_7_gram8_right : Option (Grid 12) := box12109_7_gram8_rightRows.map Grid.ofRows
private theorem box12109_7_gram8_right_eq : splitChild? row12109Orientation.signs box12109_7_gram8_run0 0 0 2 3 (49593646603590) true = box12109_7_gram8_right := by decide +kernel

private def box12109_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_7_gram8_left.bind (run row12109Orientation.signs 4 0x92717283a2532130))).map Grid.toRows)
private def box12109_7_gram9_run0 : Option (Grid 12) := box12109_7_gram9_run0Rows.map Grid.ofRows
private theorem box12109_7_gram9_run0_eq : (box12109_7_gram8_left.bind (run row12109Orientation.signs 4 0x92717283a2532130)) = box12109_7_gram9_run0 := by decide +kernel

private theorem box12109_7_gram9_run : box12109_7_gram8_left.bind (run row12109Orientation.signs 4 0x92717283a2532130) = box12109_7_gram9_run0 :=
  box12109_7_gram9_run0_eq

private def box12109_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_7_gram9_run0 0 0 2 8 (-137144582048528) false).map Grid.toRows)
private def box12109_7_gram9_left : Option (Grid 12) := box12109_7_gram9_leftRows.map Grid.ofRows
private theorem box12109_7_gram9_left_eq : splitChild? row12109Orientation.signs box12109_7_gram9_run0 0 0 2 8 (-137144582048528) false = box12109_7_gram9_left := by decide +kernel

private def box12109_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_7_gram9_run0 0 0 2 8 (-137144582048528) true).map Grid.toRows)
private def box12109_7_gram9_right : Option (Grid 12) := box12109_7_gram9_rightRows.map Grid.ofRows
private theorem box12109_7_gram9_right_eq : splitChild? row12109Orientation.signs box12109_7_gram9_run0 0 0 2 8 (-137144582048528) true = box12109_7_gram9_right := by decide +kernel

private def box12109_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_7_gram9_left.bind (run row12109Orientation.signs 12 0xb296b9a4b4a24271a9b74297b962927192b672b6b2857283))).map Grid.toRows)
private def box12109_7_gram10_run0 : Option (Grid 12) := box12109_7_gram10_run0Rows.map Grid.ofRows
private theorem box12109_7_gram10_run0_eq : (box12109_7_gram9_left.bind (run row12109Orientation.signs 12 0xb296b9a4b4a24271a9b74297b962927192b672b6b2857283)) = box12109_7_gram10_run0 := by decide +kernel

private theorem box12109_7_gram10_run : box12109_7_gram9_left.bind (run row12109Orientation.signs 12 0xb296b9a4b4a24271a9b74297b962927192b672b6b2857283) = box12109_7_gram10_run0 :=
  box12109_7_gram10_run0_eq

def box12109_7_gram10 : Tree 12 := .close 12 0xb296b9a4b4a24271a9b74297b962927192b672b6b2857283
private theorem box12109_7_gram10_checked : box12109_7_gram10.checkToFrom row12109Orientation.signs (fun _ => false) box12109_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box12109_7_gram10_run (by decide +kernel)

private def box12109_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_7_gram9_right.bind (run row12109Orientation.signs 6 0x51a46582a132429772838692))).map Grid.toRows)
private def box12109_7_gram11_run0 : Option (Grid 12) := box12109_7_gram11_run0Rows.map Grid.ofRows
private theorem box12109_7_gram11_run0_eq : (box12109_7_gram9_right.bind (run row12109Orientation.signs 6 0x51a46582a132429772838692)) = box12109_7_gram11_run0 := by decide +kernel

private theorem box12109_7_gram11_run : box12109_7_gram9_right.bind (run row12109Orientation.signs 6 0x51a46582a132429772838692) = box12109_7_gram11_run0 :=
  box12109_7_gram11_run0_eq

private def box12109_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_7_gram11_run0 0 0 2 3 (35370124038185) false).map Grid.toRows)
private def box12109_7_gram11_left : Option (Grid 12) := box12109_7_gram11_leftRows.map Grid.ofRows
private theorem box12109_7_gram11_left_eq : splitChild? row12109Orientation.signs box12109_7_gram11_run0 0 0 2 3 (35370124038185) false = box12109_7_gram11_left := by decide +kernel

private def box12109_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_7_gram11_run0 0 0 2 3 (35370124038185) true).map Grid.toRows)
private def box12109_7_gram11_right : Option (Grid 12) := box12109_7_gram11_rightRows.map Grid.ofRows
private theorem box12109_7_gram11_right_eq : splitChild? row12109Orientation.signs box12109_7_gram11_run0 0 0 2 3 (35370124038185) true = box12109_7_gram11_right := by decide +kernel

private def box12109_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_7_gram11_left.bind (run row12109Orientation.signs 22 0x72b6769474a264828432427172414321429664824372427184a742a7728374a243a28692a832927142712130))).map Grid.toRows)
private def box12109_7_gram12_run0 : Option (Grid 12) := box12109_7_gram12_run0Rows.map Grid.ofRows
private theorem box12109_7_gram12_run0_eq : (box12109_7_gram11_left.bind (run row12109Orientation.signs 22 0x72b6769474a264828432427172414321429664824372427184a742a7728374a243a28692a832927142712130)) = box12109_7_gram12_run0 := by decide +kernel

private theorem box12109_7_gram12_run : box12109_7_gram11_left.bind (run row12109Orientation.signs 22 0x72b6769474a264828432427172414321429664824372427184a742a7728374a243a28692a832927142712130) = box12109_7_gram12_run0 :=
  box12109_7_gram12_run0_eq

def box12109_7_gram12 : Tree 12 := .close 22 0x72b6769474a264828432427172414321429664824372427184a742a7728374a243a28692a832927142712130
private theorem box12109_7_gram12_checked : box12109_7_gram12.checkToFrom row12109Orientation.signs (fun _ => false) box12109_7_gram11_left = true :=
  Tree.checkToFrom_close_eq box12109_7_gram12_run (by decide +kernel)

private def box12109_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_7_gram11_right.bind (run row12109Orientation.signs 18 0x21b6b296b286b1a46194a174b4a274a28692917264526152713251327291927142712130))).map Grid.toRows)
private def box12109_7_gram13_run0 : Option (Grid 12) := box12109_7_gram13_run0Rows.map Grid.ofRows
private theorem box12109_7_gram13_run0_eq : (box12109_7_gram11_right.bind (run row12109Orientation.signs 18 0x21b6b296b286b1a46194a174b4a274a28692917264526152713251327291927142712130)) = box12109_7_gram13_run0 := by decide +kernel

private theorem box12109_7_gram13_run : box12109_7_gram11_right.bind (run row12109Orientation.signs 18 0x21b6b296b286b1a46194a174b4a274a28692917264526152713251327291927142712130) = box12109_7_gram13_run0 :=
  box12109_7_gram13_run0_eq

def box12109_7_gram13 : Tree 12 := .close 18 0x21b6b296b286b1a46194a174b4a274a28692917264526152713251327291927142712130
private theorem box12109_7_gram13_checked : box12109_7_gram13.checkToFrom row12109Orientation.signs (fun _ => false) box12109_7_gram11_right = true :=
  Tree.checkToFrom_close_eq box12109_7_gram13_run (by decide +kernel)

def box12109_7_gram11 : Tree 12 := .split 6 0x51a46582a132429772838692 2 3 (35370124038185) box12109_7_gram12 box12109_7_gram13
private theorem box12109_7_gram11_checked : box12109_7_gram11.checkToFrom row12109Orientation.signs (fun _ => false) box12109_7_gram9_right = true :=
  Tree.checkToFrom_split_eq box12109_7_gram11_run box12109_7_gram11_left_eq box12109_7_gram11_right_eq box12109_7_gram12_checked box12109_7_gram13_checked

def box12109_7_gram9 : Tree 12 := .split 4 0x92717283a2532130 2 8 (-137144582048528) box12109_7_gram10 box12109_7_gram11
private theorem box12109_7_gram9_checked : box12109_7_gram9.checkToFrom row12109Orientation.signs (fun _ => false) box12109_7_gram8_left = true :=
  Tree.checkToFrom_split_eq box12109_7_gram9_run box12109_7_gram9_left_eq box12109_7_gram9_right_eq box12109_7_gram10_checked box12109_7_gram11_checked

private def box12109_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_7_gram8_right.bind (run row12109Orientation.signs 7 0x724142a742977283729192712130))).map Grid.toRows)
private def box12109_7_gram14_run0 : Option (Grid 12) := box12109_7_gram14_run0Rows.map Grid.ofRows
private theorem box12109_7_gram14_run0_eq : (box12109_7_gram8_right.bind (run row12109Orientation.signs 7 0x724142a742977283729192712130)) = box12109_7_gram14_run0 := by decide +kernel

private theorem box12109_7_gram14_run : box12109_7_gram8_right.bind (run row12109Orientation.signs 7 0x724142a742977283729192712130) = box12109_7_gram14_run0 :=
  box12109_7_gram14_run0_eq

def box12109_7_gram14 : Tree 12 := .close 7 0x724142a742977283729192712130
private theorem box12109_7_gram14_checked : box12109_7_gram14.checkToFrom row12109Orientation.signs (fun _ => false) box12109_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box12109_7_gram14_run (by decide +kernel)

def box12109_7_gram8 : Tree 12 := .split 3 0x92b672b6b285 2 3 (49593646603590) box12109_7_gram9 box12109_7_gram14
private theorem box12109_7_gram8_checked : box12109_7_gram8.checkToFrom row12109Orientation.signs (fun _ => false) box12109_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box12109_7_gram8_run box12109_7_gram8_left_eq box12109_7_gram8_right_eq box12109_7_gram9_checked box12109_7_gram14_checked

def box12109_7_gram2 : Tree 12 := .split 0 0x0 2 8 (-160344178163677) box12109_7_gram3 box12109_7_gram8
private theorem box12109_7_gram2_checked : box12109_7_gram2.checkToFrom row12109Orientation.signs (fun _ => false) box12109_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box12109_7_gram2_run box12109_7_gram2_left_eq box12109_7_gram2_right_eq box12109_7_gram3_checked box12109_7_gram8_checked

private def box12109_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_7_gram1_right.bind (run row12109Orientation.signs 15 0x714271327291427121303210429792b672b6b28572834253927182312130))).map Grid.toRows)
private def box12109_7_gram15_run0 : Option (Grid 12) := box12109_7_gram15_run0Rows.map Grid.ofRows
private theorem box12109_7_gram15_run0_eq : (box12109_7_gram1_right.bind (run row12109Orientation.signs 15 0x714271327291427121303210429792b672b6b28572834253927182312130)) = box12109_7_gram15_run0 := by decide +kernel

private theorem box12109_7_gram15_run : box12109_7_gram1_right.bind (run row12109Orientation.signs 15 0x714271327291427121303210429792b672b6b28572834253927182312130) = box12109_7_gram15_run0 :=
  box12109_7_gram15_run0_eq

def box12109_7_gram15 : Tree 12 := .close 15 0x714271327291427121303210429792b672b6b28572834253927182312130
private theorem box12109_7_gram15_checked : box12109_7_gram15.checkToFrom row12109Orientation.signs (fun _ => false) box12109_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box12109_7_gram15_run (by decide +kernel)

def box12109_7_gram1 : Tree 12 := .split 4 0x72b6b28572853280 2 3 (78040691734400) box12109_7_gram2 box12109_7_gram15
private theorem box12109_7_gram1_checked : box12109_7_gram1.checkToFrom row12109Orientation.signs (fun _ => false) box12109_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box12109_7_gram1_run box12109_7_gram1_left_eq box12109_7_gram1_right_eq box12109_7_gram2_checked box12109_7_gram15_checked

private theorem box12109_7_gram16_run : box12109_7_gram0_right.bind (run row12109Orientation.signs 0 0x0) = box12109_7_gram0_right :=
  run_from_zero row12109Orientation.signs 0 box12109_7_gram0_right

private def box12109_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_7_gram0_right 0 0 2 3 (86702369746827) false).map Grid.toRows)
private def box12109_7_gram16_left : Option (Grid 12) := box12109_7_gram16_leftRows.map Grid.ofRows
private theorem box12109_7_gram16_left_eq : splitChild? row12109Orientation.signs box12109_7_gram0_right 0 0 2 3 (86702369746827) false = box12109_7_gram16_left := by decide +kernel

private def box12109_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_7_gram0_right 0 0 2 3 (86702369746827) true).map Grid.toRows)
private def box12109_7_gram16_right : Option (Grid 12) := box12109_7_gram16_rightRows.map Grid.ofRows
private theorem box12109_7_gram16_right_eq : splitChild? row12109Orientation.signs box12109_7_gram0_right 0 0 2 3 (86702369746827) true = box12109_7_gram16_right := by decide +kernel

private def box12109_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_7_gram16_left.bind (run row12109Orientation.signs 1 0x72a3))).map Grid.toRows)
private def box12109_7_gram17_run0 : Option (Grid 12) := box12109_7_gram17_run0Rows.map Grid.ofRows
private theorem box12109_7_gram17_run0_eq : (box12109_7_gram16_left.bind (run row12109Orientation.signs 1 0x72a3)) = box12109_7_gram17_run0 := by decide +kernel

private theorem box12109_7_gram17_run : box12109_7_gram16_left.bind (run row12109Orientation.signs 1 0x72a3) = box12109_7_gram17_run0 :=
  box12109_7_gram17_run0_eq

private def box12109_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_7_gram17_run0 0 0 2 8 (-67545793703079) false).map Grid.toRows)
private def box12109_7_gram17_left : Option (Grid 12) := box12109_7_gram17_leftRows.map Grid.ofRows
private theorem box12109_7_gram17_left_eq : splitChild? row12109Orientation.signs box12109_7_gram17_run0 0 0 2 8 (-67545793703079) false = box12109_7_gram17_left := by decide +kernel

private def box12109_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_7_gram17_run0 0 0 2 8 (-67545793703079) true).map Grid.toRows)
private def box12109_7_gram17_right : Option (Grid 12) := box12109_7_gram17_rightRows.map Grid.ofRows
private theorem box12109_7_gram17_right_eq : splitChild? row12109Orientation.signs box12109_7_gram17_run0 0 0 2 8 (-67545793703079) true = box12109_7_gram17_right := by decide +kernel

private def box12109_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_7_gram17_left.bind (run row12109Orientation.signs 2 0xb2857285))).map Grid.toRows)
private def box12109_7_gram18_run0 : Option (Grid 12) := box12109_7_gram18_run0Rows.map Grid.ofRows
private theorem box12109_7_gram18_run0_eq : (box12109_7_gram17_left.bind (run row12109Orientation.signs 2 0xb2857285)) = box12109_7_gram18_run0 := by decide +kernel

private theorem box12109_7_gram18_run : box12109_7_gram17_left.bind (run row12109Orientation.signs 2 0xb2857285) = box12109_7_gram18_run0 :=
  box12109_7_gram18_run0_eq

private def box12109_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_7_gram18_run0 0 0 2 3 (53924485609803) false).map Grid.toRows)
private def box12109_7_gram18_left : Option (Grid 12) := box12109_7_gram18_leftRows.map Grid.ofRows
private theorem box12109_7_gram18_left_eq : splitChild? row12109Orientation.signs box12109_7_gram18_run0 0 0 2 3 (53924485609803) false = box12109_7_gram18_left := by decide +kernel

private def box12109_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_7_gram18_run0 0 0 2 3 (53924485609803) true).map Grid.toRows)
private def box12109_7_gram18_right : Option (Grid 12) := box12109_7_gram18_rightRows.map Grid.ofRows
private theorem box12109_7_gram18_right_eq : splitChild? row12109Orientation.signs box12109_7_gram18_run0 0 0 2 3 (53924485609803) true = box12109_7_gram18_right := by decide +kernel

private def box12109_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_7_gram18_left.bind (run row12109Orientation.signs 3 0x72a3a2532130))).map Grid.toRows)
private def box12109_7_gram19_run0 : Option (Grid 12) := box12109_7_gram19_run0Rows.map Grid.ofRows
private theorem box12109_7_gram19_run0_eq : (box12109_7_gram18_left.bind (run row12109Orientation.signs 3 0x72a3a2532130)) = box12109_7_gram19_run0 := by decide +kernel

private theorem box12109_7_gram19_run : box12109_7_gram18_left.bind (run row12109Orientation.signs 3 0x72a3a2532130) = box12109_7_gram19_run0 :=
  box12109_7_gram19_run0_eq

private def box12109_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_7_gram19_run0 0 0 2 8 (-90745389818229) false).map Grid.toRows)
private def box12109_7_gram19_left : Option (Grid 12) := box12109_7_gram19_leftRows.map Grid.ofRows
private theorem box12109_7_gram19_left_eq : splitChild? row12109Orientation.signs box12109_7_gram19_run0 0 0 2 8 (-90745389818229) false = box12109_7_gram19_left := by decide +kernel

private def box12109_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_7_gram19_run0 0 0 2 8 (-90745389818229) true).map Grid.toRows)
private def box12109_7_gram19_right : Option (Grid 12) := box12109_7_gram19_rightRows.map Grid.ofRows
private theorem box12109_7_gram19_right_eq : splitChild? row12109Orientation.signs box12109_7_gram19_run0 0 0 2 8 (-90745389818229) true = box12109_7_gram19_right := by decide +kernel

private def box12109_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_7_gram19_left.bind (run row12109Orientation.signs 7 0x4297a285a832927142a7b2857283))).map Grid.toRows)
private def box12109_7_gram20_run0 : Option (Grid 12) := box12109_7_gram20_run0Rows.map Grid.ofRows
private theorem box12109_7_gram20_run0_eq : (box12109_7_gram19_left.bind (run row12109Orientation.signs 7 0x4297a285a832927142a7b2857283)) = box12109_7_gram20_run0 := by decide +kernel

private theorem box12109_7_gram20_run : box12109_7_gram19_left.bind (run row12109Orientation.signs 7 0x4297a285a832927142a7b2857283) = box12109_7_gram20_run0 :=
  box12109_7_gram20_run0_eq

private def box12109_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_7_gram20_run0 0 0 2 3 (37535543541291) false).map Grid.toRows)
private def box12109_7_gram20_left : Option (Grid 12) := box12109_7_gram20_leftRows.map Grid.ofRows
private theorem box12109_7_gram20_left_eq : splitChild? row12109Orientation.signs box12109_7_gram20_run0 0 0 2 3 (37535543541291) false = box12109_7_gram20_left := by decide +kernel

private def box12109_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_7_gram20_run0 0 0 2 3 (37535543541291) true).map Grid.toRows)
private def box12109_7_gram20_right : Option (Grid 12) := box12109_7_gram20_rightRows.map Grid.ofRows
private theorem box12109_7_gram20_right_eq : splitChild? row12109Orientation.signs box12109_7_gram20_run0 0 0 2 3 (37535543541291) true = box12109_7_gram20_right := by decide +kernel

private def box12109_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_7_gram20_left.bind (run row12109Orientation.signs 12 0xb296b2a3a253b3729271b9a7a987a38772835382a8322130))).map Grid.toRows)
private def box12109_7_gram21_run0 : Option (Grid 12) := box12109_7_gram21_run0Rows.map Grid.ofRows
private theorem box12109_7_gram21_run0_eq : (box12109_7_gram20_left.bind (run row12109Orientation.signs 12 0xb296b2a3a253b3729271b9a7a987a38772835382a8322130)) = box12109_7_gram21_run0 := by decide +kernel

private theorem box12109_7_gram21_run : box12109_7_gram20_left.bind (run row12109Orientation.signs 12 0xb296b2a3a253b3729271b9a7a987a38772835382a8322130) = box12109_7_gram21_run0 :=
  box12109_7_gram21_run0_eq

def box12109_7_gram21 : Tree 12 := .close 12 0xb296b2a3a253b3729271b9a7a987a38772835382a8322130
private theorem box12109_7_gram21_checked : box12109_7_gram21.checkToFrom row12109Orientation.signs (fun _ => false) box12109_7_gram20_left = true :=
  Tree.checkToFrom_close_eq box12109_7_gram21_run (by decide +kernel)

private def box12109_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_7_gram20_right.bind (run row12109Orientation.signs 4 0x42a3427343212130))).map Grid.toRows)
private def box12109_7_gram22_run0 : Option (Grid 12) := box12109_7_gram22_run0Rows.map Grid.ofRows
private theorem box12109_7_gram22_run0_eq : (box12109_7_gram20_right.bind (run row12109Orientation.signs 4 0x42a3427343212130)) = box12109_7_gram22_run0 := by decide +kernel

private theorem box12109_7_gram22_run : box12109_7_gram20_right.bind (run row12109Orientation.signs 4 0x42a3427343212130) = box12109_7_gram22_run0 :=
  box12109_7_gram22_run0_eq

def box12109_7_gram22 : Tree 12 := .close 4 0x42a3427343212130
private theorem box12109_7_gram22_checked : box12109_7_gram22.checkToFrom row12109Orientation.signs (fun _ => false) box12109_7_gram20_right = true :=
  Tree.checkToFrom_close_eq box12109_7_gram22_run (by decide +kernel)

def box12109_7_gram20 : Tree 12 := .split 7 0x4297a285a832927142a7b2857283 2 3 (37535543541291) box12109_7_gram21 box12109_7_gram22
private theorem box12109_7_gram20_checked : box12109_7_gram20.checkToFrom row12109Orientation.signs (fun _ => false) box12109_7_gram19_left = true :=
  Tree.checkToFrom_split_eq box12109_7_gram20_run box12109_7_gram20_left_eq box12109_7_gram20_right_eq box12109_7_gram21_checked box12109_7_gram22_checked

private def box12109_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_7_gram19_right.bind (run row12109Orientation.signs 12 0x32b7b296b2839283b372927193a8b9a7a987b2857283a832))).map Grid.toRows)
private def box12109_7_gram23_run0 : Option (Grid 12) := box12109_7_gram23_run0Rows.map Grid.ofRows
private theorem box12109_7_gram23_run0_eq : (box12109_7_gram19_right.bind (run row12109Orientation.signs 12 0x32b7b296b2839283b372927193a8b9a7a987b2857283a832)) = box12109_7_gram23_run0 := by decide +kernel

private theorem box12109_7_gram23_run : box12109_7_gram19_right.bind (run row12109Orientation.signs 12 0x32b7b296b2839283b372927193a8b9a7a987b2857283a832) = box12109_7_gram23_run0 :=
  box12109_7_gram23_run0_eq

def box12109_7_gram23 : Tree 12 := .close 12 0x32b7b296b2839283b372927193a8b9a7a987b2857283a832
private theorem box12109_7_gram23_checked : box12109_7_gram23.checkToFrom row12109Orientation.signs (fun _ => false) box12109_7_gram19_right = true :=
  Tree.checkToFrom_close_eq box12109_7_gram23_run (by decide +kernel)

def box12109_7_gram19 : Tree 12 := .split 3 0x72a3a2532130 2 8 (-90745389818229) box12109_7_gram20 box12109_7_gram23
private theorem box12109_7_gram19_checked : box12109_7_gram19.checkToFrom row12109Orientation.signs (fun _ => false) box12109_7_gram18_left = true :=
  Tree.checkToFrom_split_eq box12109_7_gram19_run box12109_7_gram19_left_eq box12109_7_gram19_right_eq box12109_7_gram20_checked box12109_7_gram23_checked

private def box12109_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_7_gram18_right.bind (run row12109Orientation.signs 3 0x927172832130))).map Grid.toRows)
private def box12109_7_gram24_run0 : Option (Grid 12) := box12109_7_gram24_run0Rows.map Grid.ofRows
private theorem box12109_7_gram24_run0_eq : (box12109_7_gram18_right.bind (run row12109Orientation.signs 3 0x927172832130)) = box12109_7_gram24_run0 := by decide +kernel

private theorem box12109_7_gram24_run : box12109_7_gram18_right.bind (run row12109Orientation.signs 3 0x927172832130) = box12109_7_gram24_run0 :=
  box12109_7_gram24_run0_eq

private def box12109_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_7_gram24_run0 0 0 2 8 (-90745389818229) false).map Grid.toRows)
private def box12109_7_gram24_left : Option (Grid 12) := box12109_7_gram24_leftRows.map Grid.ofRows
private theorem box12109_7_gram24_left_eq : splitChild? row12109Orientation.signs box12109_7_gram24_run0 0 0 2 8 (-90745389818229) false = box12109_7_gram24_left := by decide +kernel

private def box12109_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_7_gram24_run0 0 0 2 8 (-90745389818229) true).map Grid.toRows)
private def box12109_7_gram24_right : Option (Grid 12) := box12109_7_gram24_rightRows.map Grid.ofRows
private theorem box12109_7_gram24_right_eq : splitChild? row12109Orientation.signs box12109_7_gram24_run0 0 0 2 8 (-90745389818229) true = box12109_7_gram24_right := by decide +kernel

private def box12109_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_7_gram24_left.bind (run row12109Orientation.signs 9 0x829686b2b296b9859582b9629271b2857283))).map Grid.toRows)
private def box12109_7_gram25_run0 : Option (Grid 12) := box12109_7_gram25_run0Rows.map Grid.ofRows
private theorem box12109_7_gram25_run0_eq : (box12109_7_gram24_left.bind (run row12109Orientation.signs 9 0x829686b2b296b9859582b9629271b2857283)) = box12109_7_gram25_run0 := by decide +kernel

private theorem box12109_7_gram25_run : box12109_7_gram24_left.bind (run row12109Orientation.signs 9 0x829686b2b296b9859582b9629271b2857283) = box12109_7_gram25_run0 :=
  box12109_7_gram25_run0_eq

def box12109_7_gram25 : Tree 12 := .close 9 0x829686b2b296b9859582b9629271b2857283
private theorem box12109_7_gram25_checked : box12109_7_gram25.checkToFrom row12109Orientation.signs (fun _ => false) box12109_7_gram24_left = true :=
  Tree.checkToFrom_close_eq box12109_7_gram25_run (by decide +kernel)

private def box12109_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_7_gram24_right.bind (run row12109Orientation.signs 13 0x21838192917272b892b6b296b982729192b6b296b98595828132))).map Grid.toRows)
private def box12109_7_gram26_run0 : Option (Grid 12) := box12109_7_gram26_run0Rows.map Grid.ofRows
private theorem box12109_7_gram26_run0_eq : (box12109_7_gram24_right.bind (run row12109Orientation.signs 13 0x21838192917272b892b6b296b982729192b6b296b98595828132)) = box12109_7_gram26_run0 := by decide +kernel

private theorem box12109_7_gram26_run : box12109_7_gram24_right.bind (run row12109Orientation.signs 13 0x21838192917272b892b6b296b982729192b6b296b98595828132) = box12109_7_gram26_run0 :=
  box12109_7_gram26_run0_eq

def box12109_7_gram26 : Tree 12 := .close 13 0x21838192917272b892b6b296b982729192b6b296b98595828132
private theorem box12109_7_gram26_checked : box12109_7_gram26.checkToFrom row12109Orientation.signs (fun _ => false) box12109_7_gram24_right = true :=
  Tree.checkToFrom_close_eq box12109_7_gram26_run (by decide +kernel)

def box12109_7_gram24 : Tree 12 := .split 3 0x927172832130 2 8 (-90745389818229) box12109_7_gram25 box12109_7_gram26
private theorem box12109_7_gram24_checked : box12109_7_gram24.checkToFrom row12109Orientation.signs (fun _ => false) box12109_7_gram18_right = true :=
  Tree.checkToFrom_split_eq box12109_7_gram24_run box12109_7_gram24_left_eq box12109_7_gram24_right_eq box12109_7_gram25_checked box12109_7_gram26_checked

def box12109_7_gram18 : Tree 12 := .split 2 0xb2857285 2 3 (53924485609803) box12109_7_gram19 box12109_7_gram24
private theorem box12109_7_gram18_checked : box12109_7_gram18.checkToFrom row12109Orientation.signs (fun _ => false) box12109_7_gram17_left = true :=
  Tree.checkToFrom_split_eq box12109_7_gram18_run box12109_7_gram18_left_eq box12109_7_gram18_right_eq box12109_7_gram19_checked box12109_7_gram24_checked

private def box12109_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_7_gram17_right.bind (run row12109Orientation.signs 2 0x72854285))).map Grid.toRows)
private def box12109_7_gram27_run0 : Option (Grid 12) := box12109_7_gram27_run0Rows.map Grid.ofRows
private theorem box12109_7_gram27_run0_eq : (box12109_7_gram17_right.bind (run row12109Orientation.signs 2 0x72854285)) = box12109_7_gram27_run0 := by decide +kernel

private theorem box12109_7_gram27_run : box12109_7_gram17_right.bind (run row12109Orientation.signs 2 0x72854285) = box12109_7_gram27_run0 :=
  box12109_7_gram27_run0_eq

private def box12109_7_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_7_gram27_run0 0 0 2 3 (53924485609803) false).map Grid.toRows)
private def box12109_7_gram27_left : Option (Grid 12) := box12109_7_gram27_leftRows.map Grid.ofRows
private theorem box12109_7_gram27_left_eq : splitChild? row12109Orientation.signs box12109_7_gram27_run0 0 0 2 3 (53924485609803) false = box12109_7_gram27_left := by decide +kernel

private def box12109_7_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_7_gram27_run0 0 0 2 3 (53924485609803) true).map Grid.toRows)
private def box12109_7_gram27_right : Option (Grid 12) := box12109_7_gram27_rightRows.map Grid.ofRows
private theorem box12109_7_gram27_right_eq : splitChild? row12109Orientation.signs box12109_7_gram27_run0 0 0 2 3 (53924485609803) true = box12109_7_gram27_right := by decide +kernel

private def box12109_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_7_gram27_left.bind (run row12109Orientation.signs 23 0x814281324231218081a942b8b4a8429884a74387b296b98584a2a9829582a832a1329271429872a3a25392712130))).map Grid.toRows)
private def box12109_7_gram28_run0 : Option (Grid 12) := box12109_7_gram28_run0Rows.map Grid.ofRows
private theorem box12109_7_gram28_run0_eq : (box12109_7_gram27_left.bind (run row12109Orientation.signs 23 0x814281324231218081a942b8b4a8429884a74387b296b98584a2a9829582a832a1329271429872a3a25392712130)) = box12109_7_gram28_run0 := by decide +kernel

private theorem box12109_7_gram28_run : box12109_7_gram27_left.bind (run row12109Orientation.signs 23 0x814281324231218081a942b8b4a8429884a74387b296b98584a2a9829582a832a1329271429872a3a25392712130) = box12109_7_gram28_run0 :=
  box12109_7_gram28_run0_eq

def box12109_7_gram28 : Tree 12 := .close 23 0x814281324231218081a942b8b4a8429884a74387b296b98584a2a9829582a832a1329271429872a3a25392712130
private theorem box12109_7_gram28_checked : box12109_7_gram28.checkToFrom row12109Orientation.signs (fun _ => false) box12109_7_gram27_left = true :=
  Tree.checkToFrom_close_eq box12109_7_gram28_run (by decide +kernel)

private def box12109_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_7_gram27_right.bind (run row12109Orientation.signs 11 0xb382b372b2817281b296b985b1839582813292712130))).map Grid.toRows)
private def box12109_7_gram29_run0 : Option (Grid 12) := box12109_7_gram29_run0Rows.map Grid.ofRows
private theorem box12109_7_gram29_run0_eq : (box12109_7_gram27_right.bind (run row12109Orientation.signs 11 0xb382b372b2817281b296b985b1839582813292712130)) = box12109_7_gram29_run0 := by decide +kernel

private theorem box12109_7_gram29_run : box12109_7_gram27_right.bind (run row12109Orientation.signs 11 0xb382b372b2817281b296b985b1839582813292712130) = box12109_7_gram29_run0 :=
  box12109_7_gram29_run0_eq

def box12109_7_gram29 : Tree 12 := .close 11 0xb382b372b2817281b296b985b1839582813292712130
private theorem box12109_7_gram29_checked : box12109_7_gram29.checkToFrom row12109Orientation.signs (fun _ => false) box12109_7_gram27_right = true :=
  Tree.checkToFrom_close_eq box12109_7_gram29_run (by decide +kernel)

def box12109_7_gram27 : Tree 12 := .split 2 0x72854285 2 3 (53924485609803) box12109_7_gram28 box12109_7_gram29
private theorem box12109_7_gram27_checked : box12109_7_gram27.checkToFrom row12109Orientation.signs (fun _ => false) box12109_7_gram17_right = true :=
  Tree.checkToFrom_split_eq box12109_7_gram27_run box12109_7_gram27_left_eq box12109_7_gram27_right_eq box12109_7_gram28_checked box12109_7_gram29_checked

def box12109_7_gram17 : Tree 12 := .split 1 0x72a3 2 8 (-67545793703079) box12109_7_gram18 box12109_7_gram27
private theorem box12109_7_gram17_checked : box12109_7_gram17.checkToFrom row12109Orientation.signs (fun _ => false) box12109_7_gram16_left = true :=
  Tree.checkToFrom_split_eq box12109_7_gram17_run box12109_7_gram17_left_eq box12109_7_gram17_right_eq box12109_7_gram18_checked box12109_7_gram27_checked

private def box12109_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_7_gram16_right.bind (run row12109Orientation.signs 23 0x4271724142a7429772a37132927172412130321042a7429772a3729192712130321072a372912130321072302130))).map Grid.toRows)
private def box12109_7_gram30_run0 : Option (Grid 12) := box12109_7_gram30_run0Rows.map Grid.ofRows
private theorem box12109_7_gram30_run0_eq : (box12109_7_gram16_right.bind (run row12109Orientation.signs 23 0x4271724142a7429772a37132927172412130321042a7429772a3729192712130321072a372912130321072302130)) = box12109_7_gram30_run0 := by decide +kernel

private theorem box12109_7_gram30_run : box12109_7_gram16_right.bind (run row12109Orientation.signs 23 0x4271724142a7429772a37132927172412130321042a7429772a3729192712130321072a372912130321072302130) = box12109_7_gram30_run0 :=
  box12109_7_gram30_run0_eq

def box12109_7_gram30 : Tree 12 := .close 23 0x4271724142a7429772a37132927172412130321042a7429772a3729192712130321072a372912130321072302130
private theorem box12109_7_gram30_checked : box12109_7_gram30.checkToFrom row12109Orientation.signs (fun _ => false) box12109_7_gram16_right = true :=
  Tree.checkToFrom_close_eq box12109_7_gram30_run (by decide +kernel)

def box12109_7_gram16 : Tree 12 := .split 0 0x0 2 3 (86702369746827) box12109_7_gram17 box12109_7_gram30
private theorem box12109_7_gram16_checked : box12109_7_gram16.checkToFrom row12109Orientation.signs (fun _ => false) box12109_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box12109_7_gram16_run box12109_7_gram16_left_eq box12109_7_gram16_right_eq box12109_7_gram17_checked box12109_7_gram30_checked

def box12109_7_gram0 : Tree 12 := .split 4 0x321075b891742130 2 8 (-113944985933378) box12109_7_gram1 box12109_7_gram16
private theorem box12109_7_gram0_checked : box12109_7_gram0.checkToFrom row12109Orientation.signs (fun _ => false) box12109_7_start = true :=
  Tree.checkToFrom_split_eq box12109_7_gram0_run box12109_7_gram0_left_eq box12109_7_gram0_right_eq box12109_7_gram1_checked box12109_7_gram16_checked

def box12109_7 : CoherenceTree 12 := .box box12109_7_gram0

theorem box12109_7_checked : box12109_7.withAngles row12109Pattern row12109Orientation.signs row12109Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12109Pattern) (s := row12109Orientation.signs) (cuts := row12109Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box12109_7_gram0)
    box12109_7_start_eq box12109_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
