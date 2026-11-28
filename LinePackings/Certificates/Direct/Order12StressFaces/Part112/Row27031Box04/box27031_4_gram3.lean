module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box04.Bounds

/-! # Gram checks for row 27031 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram2_left.bind (run row27031Orientation.signs 1 0x7120))).map Grid.toRows)
private def box27031_4_gram3_run0 : Option (Grid 12) := box27031_4_gram3_run0Rows.map Grid.ofRows
private theorem box27031_4_gram3_run0_eq : (box27031_4_gram2_left.bind (run row27031Orientation.signs 1 0x7120)) = box27031_4_gram3_run0 := by decide +kernel

private theorem box27031_4_gram3_run : box27031_4_gram2_left.bind (run row27031Orientation.signs 1 0x7120) = box27031_4_gram3_run0 :=
  box27031_4_gram3_run0_eq

private def box27031_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram3_run0 0 0 4 7 (-111770001300544) false).map Grid.toRows)
private def box27031_4_gram3_left : Option (Grid 12) := box27031_4_gram3_leftRows.map Grid.ofRows
private theorem box27031_4_gram3_left_eq : splitChild? row27031Orientation.signs box27031_4_gram3_run0 0 0 4 7 (-111770001300544) false = box27031_4_gram3_left := by decide +kernel

private def box27031_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram3_run0 0 0 4 7 (-111770001300544) true).map Grid.toRows)
private def box27031_4_gram3_right : Option (Grid 12) := box27031_4_gram3_rightRows.map Grid.ofRows
private theorem box27031_4_gram3_right_eq : splitChild? row27031Orientation.signs box27031_4_gram3_run0 0 0 4 7 (-111770001300544) true = box27031_4_gram3_right := by decide +kernel

private theorem box27031_4_gram4_run : box27031_4_gram3_left.bind (run row27031Orientation.signs 0 0x0) = box27031_4_gram3_left :=
  run_from_zero row27031Orientation.signs 0 box27031_4_gram3_left

private def box27031_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram3_left 0 0 0 10 (-158135183724394) false).map Grid.toRows)
private def box27031_4_gram4_left : Option (Grid 12) := box27031_4_gram4_leftRows.map Grid.ofRows
private theorem box27031_4_gram4_left_eq : splitChild? row27031Orientation.signs box27031_4_gram3_left 0 0 0 10 (-158135183724394) false = box27031_4_gram4_left := by decide +kernel

private def box27031_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram3_left 0 0 0 10 (-158135183724394) true).map Grid.toRows)
private def box27031_4_gram4_right : Option (Grid 12) := box27031_4_gram4_rightRows.map Grid.ofRows
private theorem box27031_4_gram4_right_eq : splitChild? row27031Orientation.signs box27031_4_gram3_left 0 0 0 10 (-158135183724394) true = box27031_4_gram4_right := by decide +kernel

private def box27031_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram4_left.bind (run row27031Orientation.signs 6 0x75a0541050a1a130a320a410))).map Grid.toRows)
private def box27031_4_gram5_run0 : Option (Grid 12) := box27031_4_gram5_run0Rows.map Grid.ofRows
private theorem box27031_4_gram5_run0_eq : (box27031_4_gram4_left.bind (run row27031Orientation.signs 6 0x75a0541050a1a130a320a410)) = box27031_4_gram5_run0 := by decide +kernel

private theorem box27031_4_gram5_run : box27031_4_gram4_left.bind (run row27031Orientation.signs 6 0x75a0541050a1a130a320a410) = box27031_4_gram5_run0 :=
  box27031_4_gram5_run0_eq

private def box27031_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram5_run0 0 0 0 7 (64837470614226) false).map Grid.toRows)
private def box27031_4_gram5_left : Option (Grid 12) := box27031_4_gram5_leftRows.map Grid.ofRows
private theorem box27031_4_gram5_left_eq : splitChild? row27031Orientation.signs box27031_4_gram5_run0 0 0 0 7 (64837470614226) false = box27031_4_gram5_left := by decide +kernel

private def box27031_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram5_run0 0 0 0 7 (64837470614226) true).map Grid.toRows)
private def box27031_4_gram5_right : Option (Grid 12) := box27031_4_gram5_rightRows.map Grid.ofRows
private theorem box27031_4_gram5_right_eq : splitChild? row27031Orientation.signs box27031_4_gram5_run0 0 0 0 7 (64837470614226) true = box27031_4_gram5_right := by decide +kernel

private def box27031_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram5_left.bind (run row27031Orientation.signs 7 0x21304250325052a775a0a2704270))).map Grid.toRows)
private def box27031_4_gram6_run0 : Option (Grid 12) := box27031_4_gram6_run0Rows.map Grid.ofRows
private theorem box27031_4_gram6_run0_eq : (box27031_4_gram5_left.bind (run row27031Orientation.signs 7 0x21304250325052a775a0a2704270)) = box27031_4_gram6_run0 := by decide +kernel

private theorem box27031_4_gram6_run : box27031_4_gram5_left.bind (run row27031Orientation.signs 7 0x21304250325052a775a0a2704270) = box27031_4_gram6_run0 :=
  box27031_4_gram6_run0_eq

private def box27031_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram6_run0 0 0 4 7 (-158702531986861) false).map Grid.toRows)
private def box27031_4_gram6_left : Option (Grid 12) := box27031_4_gram6_leftRows.map Grid.ofRows
private theorem box27031_4_gram6_left_eq : splitChild? row27031Orientation.signs box27031_4_gram6_run0 0 0 4 7 (-158702531986861) false = box27031_4_gram6_left := by decide +kernel

private def box27031_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram6_run0 0 0 4 7 (-158702531986861) true).map Grid.toRows)
private def box27031_4_gram6_right : Option (Grid 12) := box27031_4_gram6_rightRows.map Grid.ofRows
private theorem box27031_4_gram6_right_eq : splitChild? row27031Orientation.signs box27031_4_gram6_run0 0 0 4 7 (-158702531986861) true = box27031_4_gram6_right := by decide +kernel

private def box27031_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram6_left.bind (run row27031Orientation.signs 4 0x42312130325050a7))).map Grid.toRows)
private def box27031_4_gram7_run0 : Option (Grid 12) := box27031_4_gram7_run0Rows.map Grid.ofRows
private theorem box27031_4_gram7_run0_eq : (box27031_4_gram6_left.bind (run row27031Orientation.signs 4 0x42312130325050a7)) = box27031_4_gram7_run0 := by decide +kernel

private theorem box27031_4_gram7_run : box27031_4_gram6_left.bind (run row27031Orientation.signs 4 0x42312130325050a7) = box27031_4_gram7_run0 :=
  box27031_4_gram7_run0_eq

private def box27031_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram7_run0 0 0 0 10 (-181885123198786) false).map Grid.toRows)
private def box27031_4_gram7_left : Option (Grid 12) := box27031_4_gram7_leftRows.map Grid.ofRows
private theorem box27031_4_gram7_left_eq : splitChild? row27031Orientation.signs box27031_4_gram7_run0 0 0 0 10 (-181885123198786) false = box27031_4_gram7_left := by decide +kernel

private def box27031_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram7_run0 0 0 0 10 (-181885123198786) true).map Grid.toRows)
private def box27031_4_gram7_right : Option (Grid 12) := box27031_4_gram7_rightRows.map Grid.ofRows
private theorem box27031_4_gram7_right_eq : splitChild? row27031Orientation.signs box27031_4_gram7_run0 0 0 0 10 (-181885123198786) true = box27031_4_gram7_right := by decide +kernel

private def box27031_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram7_left.bind (run row27031Orientation.signs 1 0xa210))).map Grid.toRows)
private def box27031_4_gram8_run0 : Option (Grid 12) := box27031_4_gram8_run0Rows.map Grid.ofRows
private theorem box27031_4_gram8_run0_eq : (box27031_4_gram7_left.bind (run row27031Orientation.signs 1 0xa210)) = box27031_4_gram8_run0 := by decide +kernel

private theorem box27031_4_gram8_run : box27031_4_gram7_left.bind (run row27031Orientation.signs 1 0xa210) = box27031_4_gram8_run0 :=
  box27031_4_gram8_run0_eq

def box27031_4_gram8 : Tree 12 := .close 1 0xa210
private theorem box27031_4_gram8_checked : box27031_4_gram8.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram8_run (by decide +kernel)

private def box27031_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram7_right.bind (run row27031Orientation.signs 23 0x21402130321042a721402130a420421042a721433240a420421042a721433250a42052a742a750a1a270a130a410))).map Grid.toRows)
private def box27031_4_gram9_run0 : Option (Grid 12) := box27031_4_gram9_run0Rows.map Grid.ofRows
private theorem box27031_4_gram9_run0_eq : (box27031_4_gram7_right.bind (run row27031Orientation.signs 23 0x21402130321042a721402130a420421042a721433240a420421042a721433250a42052a742a750a1a270a130a410)) = box27031_4_gram9_run0 := by decide +kernel

private theorem box27031_4_gram9_run : box27031_4_gram7_right.bind (run row27031Orientation.signs 23 0x21402130321042a721402130a420421042a721433240a420421042a721433250a42052a742a750a1a270a130a410) = box27031_4_gram9_run0 :=
  box27031_4_gram9_run0_eq

def box27031_4_gram9 : Tree 12 := .close 23 0x21402130321042a721402130a420421042a721433240a420421042a721433250a42052a742a750a1a270a130a410
private theorem box27031_4_gram9_checked : box27031_4_gram9.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram7_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram9_run (by decide +kernel)

def box27031_4_gram7 : Tree 12 := .split 4 0x42312130325050a7 0 10 (-181885123198786) box27031_4_gram8 box27031_4_gram9
private theorem box27031_4_gram7_checked : box27031_4_gram7.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram6_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram7_run box27031_4_gram7_left_eq box27031_4_gram7_right_eq box27031_4_gram8_checked box27031_4_gram9_checked

private def box27031_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram6_right.bind (run row27031Orientation.signs 3 0x4321214042a7))).map Grid.toRows)
private def box27031_4_gram10_run0 : Option (Grid 12) := box27031_4_gram10_run0Rows.map Grid.ofRows
private theorem box27031_4_gram10_run0_eq : (box27031_4_gram6_right.bind (run row27031Orientation.signs 3 0x4321214042a7)) = box27031_4_gram10_run0 := by decide +kernel

private theorem box27031_4_gram10_run : box27031_4_gram6_right.bind (run row27031Orientation.signs 3 0x4321214042a7) = box27031_4_gram10_run0 :=
  box27031_4_gram10_run0_eq

def box27031_4_gram10 : Tree 12 := .close 3 0x4321214042a7
private theorem box27031_4_gram10_checked : box27031_4_gram10.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram10_run (by decide +kernel)

def box27031_4_gram6 : Tree 12 := .split 7 0x21304250325052a775a0a2704270 4 7 (-158702531986861) box27031_4_gram7 box27031_4_gram10
private theorem box27031_4_gram6_checked : box27031_4_gram6.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram5_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram6_run box27031_4_gram6_left_eq box27031_4_gram6_right_eq box27031_4_gram7_checked box27031_4_gram10_checked

private def box27031_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram5_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_4_gram11_run0 : Option (Grid 12) := box27031_4_gram11_run0Rows.map Grid.ofRows
private theorem box27031_4_gram11_run0_eq : (box27031_4_gram5_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_4_gram11_run0 := by decide +kernel

private theorem box27031_4_gram11_run : box27031_4_gram5_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_4_gram11_run0 :=
  box27031_4_gram11_run0_eq

private def box27031_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram11_run0 0 0 4 7 (-158702531986861) false).map Grid.toRows)
private def box27031_4_gram11_left : Option (Grid 12) := box27031_4_gram11_leftRows.map Grid.ofRows
private theorem box27031_4_gram11_left_eq : splitChild? row27031Orientation.signs box27031_4_gram11_run0 0 0 4 7 (-158702531986861) false = box27031_4_gram11_left := by decide +kernel

private def box27031_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram11_run0 0 0 4 7 (-158702531986861) true).map Grid.toRows)
private def box27031_4_gram11_right : Option (Grid 12) := box27031_4_gram11_rightRows.map Grid.ofRows
private theorem box27031_4_gram11_right_eq : splitChild? row27031Orientation.signs box27031_4_gram11_run0 0 0 4 7 (-158702531986861) true = box27031_4_gram11_right := by decide +kernel

private def box27031_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram11_left.bind (run row27031Orientation.signs 1 0x7194))).map Grid.toRows)
private def box27031_4_gram12_run0 : Option (Grid 12) := box27031_4_gram12_run0Rows.map Grid.ofRows
private theorem box27031_4_gram12_run0_eq : (box27031_4_gram11_left.bind (run row27031Orientation.signs 1 0x7194)) = box27031_4_gram12_run0 := by decide +kernel

private theorem box27031_4_gram12_run : box27031_4_gram11_left.bind (run row27031Orientation.signs 1 0x7194) = box27031_4_gram12_run0 :=
  box27031_4_gram12_run0_eq

private def box27031_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram12_run0 0 0 0 10 (-181885123198786) false).map Grid.toRows)
private def box27031_4_gram12_left : Option (Grid 12) := box27031_4_gram12_leftRows.map Grid.ofRows
private theorem box27031_4_gram12_left_eq : splitChild? row27031Orientation.signs box27031_4_gram12_run0 0 0 0 10 (-181885123198786) false = box27031_4_gram12_left := by decide +kernel

private def box27031_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram12_run0 0 0 0 10 (-181885123198786) true).map Grid.toRows)
private def box27031_4_gram12_right : Option (Grid 12) := box27031_4_gram12_rightRows.map Grid.ofRows
private theorem box27031_4_gram12_right_eq : splitChild? row27031Orientation.signs box27031_4_gram12_run0 0 0 0 10 (-181885123198786) true = box27031_4_gram12_right := by decide +kernel

private def box27031_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram12_left.bind (run row27031Orientation.signs 1 0xa210))).map Grid.toRows)
private def box27031_4_gram13_run0 : Option (Grid 12) := box27031_4_gram13_run0Rows.map Grid.ofRows
private theorem box27031_4_gram13_run0_eq : (box27031_4_gram12_left.bind (run row27031Orientation.signs 1 0xa210)) = box27031_4_gram13_run0 := by decide +kernel

private theorem box27031_4_gram13_run : box27031_4_gram12_left.bind (run row27031Orientation.signs 1 0xa210) = box27031_4_gram13_run0 :=
  box27031_4_gram13_run0_eq

def box27031_4_gram13 : Tree 12 := .close 1 0xa210
private theorem box27031_4_gram13_checked : box27031_4_gram13.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram12_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram13_run (by decide +kernel)

private def box27031_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram12_right.bind (run row27031Orientation.signs 4 0x50a1a130a410a310))).map Grid.toRows)
private def box27031_4_gram14_run0 : Option (Grid 12) := box27031_4_gram14_run0Rows.map Grid.ofRows
private theorem box27031_4_gram14_run0_eq : (box27031_4_gram12_right.bind (run row27031Orientation.signs 4 0x50a1a130a410a310)) = box27031_4_gram14_run0 := by decide +kernel

private theorem box27031_4_gram14_run : box27031_4_gram12_right.bind (run row27031Orientation.signs 4 0x50a1a130a410a310) = box27031_4_gram14_run0 :=
  box27031_4_gram14_run0_eq

private def box27031_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram14_run0 0 0 0 7 (88303735957384) false).map Grid.toRows)
private def box27031_4_gram14_left : Option (Grid 12) := box27031_4_gram14_leftRows.map Grid.ofRows
private theorem box27031_4_gram14_left_eq : splitChild? row27031Orientation.signs box27031_4_gram14_run0 0 0 0 7 (88303735957384) false = box27031_4_gram14_left := by decide +kernel

private def box27031_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram14_run0 0 0 0 7 (88303735957384) true).map Grid.toRows)
private def box27031_4_gram14_right : Option (Grid 12) := box27031_4_gram14_rightRows.map Grid.ofRows
private theorem box27031_4_gram14_right_eq : splitChild? row27031Orientation.signs box27031_4_gram14_run0 0 0 0 7 (88303735957384) true = box27031_4_gram14_right := by decide +kernel

private def box27031_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram14_left.bind (run row27031Orientation.signs 23 0x4270742042102143324021304210214342313240213042a7a43142313250a1302130a32052a742a775a032a0a270))).map Grid.toRows)
private def box27031_4_gram15_run0 : Option (Grid 12) := box27031_4_gram15_run0Rows.map Grid.ofRows
private theorem box27031_4_gram15_run0_eq : (box27031_4_gram14_left.bind (run row27031Orientation.signs 23 0x4270742042102143324021304210214342313240213042a7a43142313250a1302130a32052a742a775a032a0a270)) = box27031_4_gram15_run0 := by decide +kernel

private theorem box27031_4_gram15_run : box27031_4_gram14_left.bind (run row27031Orientation.signs 23 0x4270742042102143324021304210214342313240213042a7a43142313250a1302130a32052a742a775a032a0a270) = box27031_4_gram15_run0 :=
  box27031_4_gram15_run0_eq

def box27031_4_gram15 : Tree 12 := .close 23 0x4270742042102143324021304210214342313240213042a7a43142313250a1302130a32052a742a775a032a0a270
private theorem box27031_4_gram15_checked : box27031_4_gram15.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram14_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram15_run (by decide +kernel)

private def box27031_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram14_right.bind (run row27031Orientation.signs 11 0x32a0a430a1302130a320917432a0a370a27071407320))).map Grid.toRows)
private def box27031_4_gram16_run0 : Option (Grid 12) := box27031_4_gram16_run0Rows.map Grid.ofRows
private theorem box27031_4_gram16_run0_eq : (box27031_4_gram14_right.bind (run row27031Orientation.signs 11 0x32a0a430a1302130a320917432a0a370a27071407320)) = box27031_4_gram16_run0 := by decide +kernel

private theorem box27031_4_gram16_run : box27031_4_gram14_right.bind (run row27031Orientation.signs 11 0x32a0a430a1302130a320917432a0a370a27071407320) = box27031_4_gram16_run0 :=
  box27031_4_gram16_run0_eq

private def box27031_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram16_run0 0 0 4 7 (-182168797330019) false).map Grid.toRows)
private def box27031_4_gram16_left : Option (Grid 12) := box27031_4_gram16_leftRows.map Grid.ofRows
private theorem box27031_4_gram16_left_eq : splitChild? row27031Orientation.signs box27031_4_gram16_run0 0 0 4 7 (-182168797330019) false = box27031_4_gram16_left := by decide +kernel

private def box27031_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram16_run0 0 0 4 7 (-182168797330019) true).map Grid.toRows)
private def box27031_4_gram16_right : Option (Grid 12) := box27031_4_gram16_rightRows.map Grid.ofRows
private theorem box27031_4_gram16_right_eq : splitChild? row27031Orientation.signs box27031_4_gram16_run0 0 0 4 7 (-182168797330019) true = box27031_4_gram16_right := by decide +kernel

private def box27031_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram16_left.bind (run row27031Orientation.signs 18 0x1093914390439372907292a1a971a9419341734173a0714091a7a49771949174a9717140))).map Grid.toRows)
private def box27031_4_gram17_run0 : Option (Grid 12) := box27031_4_gram17_run0Rows.map Grid.ofRows
private theorem box27031_4_gram17_run0_eq : (box27031_4_gram16_left.bind (run row27031Orientation.signs 18 0x1093914390439372907292a1a971a9419341734173a0714091a7a49771949174a9717140)) = box27031_4_gram17_run0 := by decide +kernel

private theorem box27031_4_gram17_run : box27031_4_gram16_left.bind (run row27031Orientation.signs 18 0x1093914390439372907292a1a971a9419341734173a0714091a7a49771949174a9717140) = box27031_4_gram17_run0 :=
  box27031_4_gram17_run0_eq

def box27031_4_gram17 : Tree 12 := .close 18 0x1093914390439372907292a1a971a9419341734173a0714091a7a49771949174a9717140
private theorem box27031_4_gram17_checked : box27031_4_gram17.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram16_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram17_run (by decide +kernel)

private def box27031_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram16_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_4_gram18_run0 : Option (Grid 12) := box27031_4_gram18_run0Rows.map Grid.ofRows
private theorem box27031_4_gram18_run0_eq : (box27031_4_gram16_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_4_gram18_run0 := by decide +kernel

private theorem box27031_4_gram18_run : box27031_4_gram16_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_4_gram18_run0 :=
  box27031_4_gram18_run0_eq

def box27031_4_gram18 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_4_gram18_checked : box27031_4_gram18.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram16_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram18_run (by decide +kernel)

def box27031_4_gram16 : Tree 12 := .split 11 0x32a0a430a1302130a320917432a0a370a27071407320 4 7 (-182168797330019) box27031_4_gram17 box27031_4_gram18
private theorem box27031_4_gram16_checked : box27031_4_gram16.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram14_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram16_run box27031_4_gram16_left_eq box27031_4_gram16_right_eq box27031_4_gram17_checked box27031_4_gram18_checked

def box27031_4_gram14 : Tree 12 := .split 4 0x50a1a130a410a310 0 7 (88303735957384) box27031_4_gram15 box27031_4_gram16
private theorem box27031_4_gram14_checked : box27031_4_gram14.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram12_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram14_run box27031_4_gram14_left_eq box27031_4_gram14_right_eq box27031_4_gram15_checked box27031_4_gram16_checked

def box27031_4_gram12 : Tree 12 := .split 1 0x7194 0 10 (-181885123198786) box27031_4_gram13 box27031_4_gram14
private theorem box27031_4_gram12_checked : box27031_4_gram12.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram11_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram12_run box27031_4_gram12_left_eq box27031_4_gram12_right_eq box27031_4_gram13_checked box27031_4_gram14_checked

private def box27031_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram11_right.bind (run row27031Orientation.signs 11 0x7420421021433240423142302130325052a742a77540))).map Grid.toRows)
private def box27031_4_gram19_run0 : Option (Grid 12) := box27031_4_gram19_run0Rows.map Grid.ofRows
private theorem box27031_4_gram19_run0_eq : (box27031_4_gram11_right.bind (run row27031Orientation.signs 11 0x7420421021433240423142302130325052a742a77540)) = box27031_4_gram19_run0 := by decide +kernel

private theorem box27031_4_gram19_run : box27031_4_gram11_right.bind (run row27031Orientation.signs 11 0x7420421021433240423142302130325052a742a77540) = box27031_4_gram19_run0 :=
  box27031_4_gram19_run0_eq

def box27031_4_gram19 : Tree 12 := .close 11 0x7420421021433240423142302130325052a742a77540
private theorem box27031_4_gram19_checked : box27031_4_gram19.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram11_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram19_run (by decide +kernel)

def box27031_4_gram11 : Tree 12 := .split 1 0xa270 4 7 (-158702531986861) box27031_4_gram12 box27031_4_gram19
private theorem box27031_4_gram11_checked : box27031_4_gram11.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram5_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram11_run box27031_4_gram11_left_eq box27031_4_gram11_right_eq box27031_4_gram12_checked box27031_4_gram19_checked

def box27031_4_gram5 : Tree 12 := .split 6 0x75a0541050a1a130a320a410 0 7 (64837470614226) box27031_4_gram6 box27031_4_gram11
private theorem box27031_4_gram5_checked : box27031_4_gram5.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram4_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram5_run box27031_4_gram5_left_eq box27031_4_gram5_right_eq box27031_4_gram6_checked box27031_4_gram11_checked

private theorem box27031_4_gram20_run : box27031_4_gram4_right.bind (run row27031Orientation.signs 0 0x0) = box27031_4_gram4_right :=
  run_from_zero row27031Orientation.signs 0 box27031_4_gram4_right

private def box27031_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram4_right 0 0 0 7 (64837470614226) false).map Grid.toRows)
private def box27031_4_gram20_left : Option (Grid 12) := box27031_4_gram20_leftRows.map Grid.ofRows
private theorem box27031_4_gram20_left_eq : splitChild? row27031Orientation.signs box27031_4_gram4_right 0 0 0 7 (64837470614226) false = box27031_4_gram20_left := by decide +kernel

private def box27031_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram4_right 0 0 0 7 (64837470614226) true).map Grid.toRows)
private def box27031_4_gram20_right : Option (Grid 12) := box27031_4_gram20_rightRows.map Grid.ofRows
private theorem box27031_4_gram20_right_eq : splitChild? row27031Orientation.signs box27031_4_gram4_right 0 0 0 7 (64837470614226) true = box27031_4_gram20_right := by decide +kernel

private theorem box27031_4_gram21_run : box27031_4_gram20_left.bind (run row27031Orientation.signs 0 0x0) = box27031_4_gram20_left :=
  run_from_zero row27031Orientation.signs 0 box27031_4_gram20_left

private def box27031_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram20_left 0 0 4 7 (-158702531986861) false).map Grid.toRows)
private def box27031_4_gram21_left : Option (Grid 12) := box27031_4_gram21_leftRows.map Grid.ofRows
private theorem box27031_4_gram21_left_eq : splitChild? row27031Orientation.signs box27031_4_gram20_left 0 0 4 7 (-158702531986861) false = box27031_4_gram21_left := by decide +kernel

private def box27031_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram20_left 0 0 4 7 (-158702531986861) true).map Grid.toRows)
private def box27031_4_gram21_right : Option (Grid 12) := box27031_4_gram21_rightRows.map Grid.ofRows
private theorem box27031_4_gram21_right_eq : splitChild? row27031Orientation.signs box27031_4_gram20_left 0 0 4 7 (-158702531986861) true = box27031_4_gram21_right := by decide +kernel

private def box27031_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram21_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_4_gram22_run0 : Option (Grid 12) := box27031_4_gram22_run0Rows.map Grid.ofRows
private theorem box27031_4_gram22_run0_eq : (box27031_4_gram21_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_4_gram22_run0 := by decide +kernel

private theorem box27031_4_gram22_run : box27031_4_gram21_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_4_gram22_run0 :=
  box27031_4_gram22_run0_eq

private def box27031_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram22_run0 0 0 0 10 (-134385244250003) false).map Grid.toRows)
private def box27031_4_gram22_left : Option (Grid 12) := box27031_4_gram22_leftRows.map Grid.ofRows
private theorem box27031_4_gram22_left_eq : splitChild? row27031Orientation.signs box27031_4_gram22_run0 0 0 0 10 (-134385244250003) false = box27031_4_gram22_left := by decide +kernel

private def box27031_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram22_run0 0 0 0 10 (-134385244250003) true).map Grid.toRows)
private def box27031_4_gram22_right : Option (Grid 12) := box27031_4_gram22_rightRows.map Grid.ofRows
private theorem box27031_4_gram22_right_eq : splitChild? row27031Orientation.signs box27031_4_gram22_run0 0 0 0 10 (-134385244250003) true = box27031_4_gram22_right := by decide +kernel

private def box27031_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram22_left.bind (run row27031Orientation.signs 2 0x50a7a130))).map Grid.toRows)
private def box27031_4_gram23_run0 : Option (Grid 12) := box27031_4_gram23_run0Rows.map Grid.ofRows
private theorem box27031_4_gram23_run0_eq : (box27031_4_gram22_left.bind (run row27031Orientation.signs 2 0x50a7a130)) = box27031_4_gram23_run0 := by decide +kernel

private theorem box27031_4_gram23_run : box27031_4_gram22_left.bind (run row27031Orientation.signs 2 0x50a7a130) = box27031_4_gram23_run0 :=
  box27031_4_gram23_run0_eq

private def box27031_4_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram23_run0 0 0 0 7 (41371205271068) false).map Grid.toRows)
private def box27031_4_gram23_left : Option (Grid 12) := box27031_4_gram23_leftRows.map Grid.ofRows
private theorem box27031_4_gram23_left_eq : splitChild? row27031Orientation.signs box27031_4_gram23_run0 0 0 0 7 (41371205271068) false = box27031_4_gram23_left := by decide +kernel

private def box27031_4_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram23_run0 0 0 0 7 (41371205271068) true).map Grid.toRows)
private def box27031_4_gram23_right : Option (Grid 12) := box27031_4_gram23_rightRows.map Grid.ofRows
private theorem box27031_4_gram23_right_eq : splitChild? row27031Orientation.signs box27031_4_gram23_run0 0 0 0 7 (41371205271068) true = box27031_4_gram23_right := by decide +kernel

private def box27031_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram23_left.bind (run row27031Orientation.signs 30 0x20a5507275405420541052a742a750727540a430541050a75072a352325075407520541052a750a775407520541050a775407520541050a775a0a270))).map Grid.toRows)
private def box27031_4_gram24_run0 : Option (Grid 12) := box27031_4_gram24_run0Rows.map Grid.ofRows
private theorem box27031_4_gram24_run0_eq : (box27031_4_gram23_left.bind (run row27031Orientation.signs 30 0x20a5507275405420541052a742a750727540a430541050a75072a352325075407520541052a750a775407520541050a775407520541050a775a0a270)) = box27031_4_gram24_run0 := by decide +kernel

private theorem box27031_4_gram24_run : box27031_4_gram23_left.bind (run row27031Orientation.signs 30 0x20a5507275405420541052a742a750727540a430541050a75072a352325075407520541052a750a775407520541050a775407520541050a775a0a270) = box27031_4_gram24_run0 :=
  box27031_4_gram24_run0_eq

def box27031_4_gram24 : Tree 12 := .close 30 0x20a5507275405420541052a742a750727540a430541050a75072a352325075407520541052a750a775407520541050a775407520541050a775a0a270
private theorem box27031_4_gram24_checked : box27031_4_gram24.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram23_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram24_run (by decide +kernel)

private def box27031_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram23_right.bind (run row27031Orientation.signs 5 0x9072904192a79174a270))).map Grid.toRows)
private def box27031_4_gram25_run0 : Option (Grid 12) := box27031_4_gram25_run0Rows.map Grid.ofRows
private theorem box27031_4_gram25_run0_eq : (box27031_4_gram23_right.bind (run row27031Orientation.signs 5 0x9072904192a79174a270)) = box27031_4_gram25_run0 := by decide +kernel

private theorem box27031_4_gram25_run : box27031_4_gram23_right.bind (run row27031Orientation.signs 5 0x9072904192a79174a270) = box27031_4_gram25_run0 :=
  box27031_4_gram25_run0_eq

private def box27031_4_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram25_run0 0 0 4 7 (-182168797330019) false).map Grid.toRows)
private def box27031_4_gram25_left : Option (Grid 12) := box27031_4_gram25_leftRows.map Grid.ofRows
private theorem box27031_4_gram25_left_eq : splitChild? row27031Orientation.signs box27031_4_gram25_run0 0 0 4 7 (-182168797330019) false = box27031_4_gram25_left := by decide +kernel

private def box27031_4_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram25_run0 0 0 4 7 (-182168797330019) true).map Grid.toRows)
private def box27031_4_gram25_right : Option (Grid 12) := box27031_4_gram25_rightRows.map Grid.ofRows
private theorem box27031_4_gram25_right_eq : splitChild? row27031Orientation.signs box27031_4_gram25_run0 0 0 4 7 (-182168797330019) true = box27031_4_gram25_right := by decide +kernel

private def box27031_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram25_left.bind (run row27031Orientation.signs 7 0x9031917093407140719491749074))).map Grid.toRows)
private def box27031_4_gram26_run0 : Option (Grid 12) := box27031_4_gram26_run0Rows.map Grid.ofRows
private theorem box27031_4_gram26_run0_eq : (box27031_4_gram25_left.bind (run row27031Orientation.signs 7 0x9031917093407140719491749074)) = box27031_4_gram26_run0 := by decide +kernel

private theorem box27031_4_gram26_run : box27031_4_gram25_left.bind (run row27031Orientation.signs 7 0x9031917093407140719491749074) = box27031_4_gram26_run0 :=
  box27031_4_gram26_run0_eq

def box27031_4_gram26 : Tree 12 := .close 7 0x9031917093407140719491749074
private theorem box27031_4_gram26_checked : box27031_4_gram26.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram25_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram26_run (by decide +kernel)

private def box27031_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram25_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_4_gram27_run0 : Option (Grid 12) := box27031_4_gram27_run0Rows.map Grid.ofRows
private theorem box27031_4_gram27_run0_eq : (box27031_4_gram25_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_4_gram27_run0 := by decide +kernel

private theorem box27031_4_gram27_run : box27031_4_gram25_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_4_gram27_run0 :=
  box27031_4_gram27_run0_eq

def box27031_4_gram27 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_4_gram27_checked : box27031_4_gram27.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram25_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram27_run (by decide +kernel)

def box27031_4_gram25 : Tree 12 := .split 5 0x9072904192a79174a270 4 7 (-182168797330019) box27031_4_gram26 box27031_4_gram27
private theorem box27031_4_gram25_checked : box27031_4_gram25.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram23_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram25_run box27031_4_gram25_left_eq box27031_4_gram25_right_eq box27031_4_gram26_checked box27031_4_gram27_checked

def box27031_4_gram23 : Tree 12 := .split 2 0x50a7a130 0 7 (41371205271068) box27031_4_gram24 box27031_4_gram25
private theorem box27031_4_gram23_checked : box27031_4_gram23.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram22_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram23_run box27031_4_gram23_left_eq box27031_4_gram23_right_eq box27031_4_gram24_checked box27031_4_gram25_checked

private def box27031_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram22_right.bind (run row27031Orientation.signs 1 0xa130))).map Grid.toRows)
private def box27031_4_gram28_run0 : Option (Grid 12) := box27031_4_gram28_run0Rows.map Grid.ofRows
private theorem box27031_4_gram28_run0_eq : (box27031_4_gram22_right.bind (run row27031Orientation.signs 1 0xa130)) = box27031_4_gram28_run0 := by decide +kernel

private theorem box27031_4_gram28_run : box27031_4_gram22_right.bind (run row27031Orientation.signs 1 0xa130) = box27031_4_gram28_run0 :=
  box27031_4_gram28_run0_eq

private def box27031_4_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram28_run0 0 0 0 7 (41371205271068) false).map Grid.toRows)
private def box27031_4_gram28_left : Option (Grid 12) := box27031_4_gram28_leftRows.map Grid.ofRows
private theorem box27031_4_gram28_left_eq : splitChild? row27031Orientation.signs box27031_4_gram28_run0 0 0 0 7 (41371205271068) false = box27031_4_gram28_left := by decide +kernel

private def box27031_4_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram28_run0 0 0 0 7 (41371205271068) true).map Grid.toRows)
private def box27031_4_gram28_right : Option (Grid 12) := box27031_4_gram28_rightRows.map Grid.ofRows
private theorem box27031_4_gram28_right_eq : splitChild? row27031Orientation.signs box27031_4_gram28_run0 0 0 0 7 (41371205271068) true = box27031_4_gram28_right := by decide +kernel

private def box27031_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram28_left.bind (run row27031Orientation.signs 8 0x87a080a7907287a092a780a787a0a270))).map Grid.toRows)
private def box27031_4_gram29_run0 : Option (Grid 12) := box27031_4_gram29_run0Rows.map Grid.ofRows
private theorem box27031_4_gram29_run0_eq : (box27031_4_gram28_left.bind (run row27031Orientation.signs 8 0x87a080a7907287a092a780a787a0a270)) = box27031_4_gram29_run0 := by decide +kernel

private theorem box27031_4_gram29_run : box27031_4_gram28_left.bind (run row27031Orientation.signs 8 0x87a080a7907287a092a780a787a0a270) = box27031_4_gram29_run0 :=
  box27031_4_gram29_run0_eq

private def box27031_4_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram29_run0 0 0 4 7 (-182168797330019) false).map Grid.toRows)
private def box27031_4_gram29_left : Option (Grid 12) := box27031_4_gram29_leftRows.map Grid.ofRows
private theorem box27031_4_gram29_left_eq : splitChild? row27031Orientation.signs box27031_4_gram29_run0 0 0 4 7 (-182168797330019) false = box27031_4_gram29_left := by decide +kernel

private def box27031_4_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram29_run0 0 0 4 7 (-182168797330019) true).map Grid.toRows)
private def box27031_4_gram29_right : Option (Grid 12) := box27031_4_gram29_rightRows.map Grid.ofRows
private theorem box27031_4_gram29_right_eq : splitChild? row27031Orientation.signs box27031_4_gram29_run0 0 0 4 7 (-182168797330019) true = box27031_4_gram29_right := by decide +kernel

private def box27031_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram29_left.bind (run row27031Orientation.signs 7 0x9031917093407140719491749074))).map Grid.toRows)
private def box27031_4_gram30_run0 : Option (Grid 12) := box27031_4_gram30_run0Rows.map Grid.ofRows
private theorem box27031_4_gram30_run0_eq : (box27031_4_gram29_left.bind (run row27031Orientation.signs 7 0x9031917093407140719491749074)) = box27031_4_gram30_run0 := by decide +kernel

private theorem box27031_4_gram30_run : box27031_4_gram29_left.bind (run row27031Orientation.signs 7 0x9031917093407140719491749074) = box27031_4_gram30_run0 :=
  box27031_4_gram30_run0_eq

def box27031_4_gram30 : Tree 12 := .close 7 0x9031917093407140719491749074
private theorem box27031_4_gram30_checked : box27031_4_gram30.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram29_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram30_run (by decide +kernel)

private def box27031_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram29_right.bind (run row27031Orientation.signs 5 0x8074804384a0a4708470))).map Grid.toRows)
private def box27031_4_gram31_run0 : Option (Grid 12) := box27031_4_gram31_run0Rows.map Grid.ofRows
private theorem box27031_4_gram31_run0_eq : (box27031_4_gram29_right.bind (run row27031Orientation.signs 5 0x8074804384a0a4708470)) = box27031_4_gram31_run0 := by decide +kernel

private theorem box27031_4_gram31_run : box27031_4_gram29_right.bind (run row27031Orientation.signs 5 0x8074804384a0a4708470) = box27031_4_gram31_run0 :=
  box27031_4_gram31_run0_eq

def box27031_4_gram31 : Tree 12 := .close 5 0x8074804384a0a4708470
private theorem box27031_4_gram31_checked : box27031_4_gram31.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram29_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram31_run (by decide +kernel)

def box27031_4_gram29 : Tree 12 := .split 8 0x87a080a7907287a092a780a787a0a270 4 7 (-182168797330019) box27031_4_gram30 box27031_4_gram31
private theorem box27031_4_gram29_checked : box27031_4_gram29.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram28_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram29_run box27031_4_gram29_left_eq box27031_4_gram29_right_eq box27031_4_gram30_checked box27031_4_gram31_checked

private theorem box27031_4_gram32_run : box27031_4_gram28_right.bind (run row27031Orientation.signs 0 0x0) = box27031_4_gram28_right :=
  run_from_zero row27031Orientation.signs 0 box27031_4_gram28_right

private def box27031_4_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram28_right 0 0 4 7 (-182168797330019) false).map Grid.toRows)
private def box27031_4_gram32_left : Option (Grid 12) := box27031_4_gram32_leftRows.map Grid.ofRows
private theorem box27031_4_gram32_left_eq : splitChild? row27031Orientation.signs box27031_4_gram28_right 0 0 4 7 (-182168797330019) false = box27031_4_gram32_left := by decide +kernel

private def box27031_4_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram28_right 0 0 4 7 (-182168797330019) true).map Grid.toRows)
private def box27031_4_gram32_right : Option (Grid 12) := box27031_4_gram32_rightRows.map Grid.ofRows
private theorem box27031_4_gram32_right_eq : splitChild? row27031Orientation.signs box27031_4_gram28_right 0 0 4 7 (-182168797330019) true = box27031_4_gram32_right := by decide +kernel

private def box27031_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram32_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194))).map Grid.toRows)
private def box27031_4_gram33_run0 : Option (Grid 12) := box27031_4_gram33_run0Rows.map Grid.ofRows
private theorem box27031_4_gram33_run0_eq : (box27031_4_gram32_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194)) = box27031_4_gram33_run0 := by decide +kernel

private theorem box27031_4_gram33_run : box27031_4_gram32_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194) = box27031_4_gram33_run0 :=
  box27031_4_gram33_run0_eq

def box27031_4_gram33 : Tree 12 := .close 5 0xa471a4707140a4977194
private theorem box27031_4_gram33_checked : box27031_4_gram33.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram32_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram33_run (by decide +kernel)

private def box27031_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram32_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_4_gram34_run0 : Option (Grid 12) := box27031_4_gram34_run0Rows.map Grid.ofRows
private theorem box27031_4_gram34_run0_eq : (box27031_4_gram32_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_4_gram34_run0 := by decide +kernel

private theorem box27031_4_gram34_run : box27031_4_gram32_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_4_gram34_run0 :=
  box27031_4_gram34_run0_eq

def box27031_4_gram34 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_4_gram34_checked : box27031_4_gram34.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram32_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram34_run (by decide +kernel)

def box27031_4_gram32 : Tree 12 := .split 0 0x0 4 7 (-182168797330019) box27031_4_gram33 box27031_4_gram34
private theorem box27031_4_gram32_checked : box27031_4_gram32.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram28_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram32_run box27031_4_gram32_left_eq box27031_4_gram32_right_eq box27031_4_gram33_checked box27031_4_gram34_checked

def box27031_4_gram28 : Tree 12 := .split 1 0xa130 0 7 (41371205271068) box27031_4_gram29 box27031_4_gram32
private theorem box27031_4_gram28_checked : box27031_4_gram28.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram22_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram28_run box27031_4_gram28_left_eq box27031_4_gram28_right_eq box27031_4_gram29_checked box27031_4_gram32_checked

def box27031_4_gram22 : Tree 12 := .split 2 0xa4977194 0 10 (-134385244250003) box27031_4_gram23 box27031_4_gram28
private theorem box27031_4_gram22_checked : box27031_4_gram22.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram21_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram22_run box27031_4_gram22_left_eq box27031_4_gram22_right_eq box27031_4_gram23_checked box27031_4_gram28_checked

private def box27031_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram21_right.bind (run row27031Orientation.signs 1 0x4270))).map Grid.toRows)
private def box27031_4_gram35_run0 : Option (Grid 12) := box27031_4_gram35_run0Rows.map Grid.ofRows
private theorem box27031_4_gram35_run0_eq : (box27031_4_gram21_right.bind (run row27031Orientation.signs 1 0x4270)) = box27031_4_gram35_run0 := by decide +kernel

private theorem box27031_4_gram35_run : box27031_4_gram21_right.bind (run row27031Orientation.signs 1 0x4270) = box27031_4_gram35_run0 :=
  box27031_4_gram35_run0_eq

private def box27031_4_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram35_run0 0 0 0 10 (-134385244250003) false).map Grid.toRows)
private def box27031_4_gram35_left : Option (Grid 12) := box27031_4_gram35_leftRows.map Grid.ofRows
private theorem box27031_4_gram35_left_eq : splitChild? row27031Orientation.signs box27031_4_gram35_run0 0 0 0 10 (-134385244250003) false = box27031_4_gram35_left := by decide +kernel

private def box27031_4_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram35_run0 0 0 0 10 (-134385244250003) true).map Grid.toRows)
private def box27031_4_gram35_right : Option (Grid 12) := box27031_4_gram35_rightRows.map Grid.ofRows
private theorem box27031_4_gram35_right_eq : splitChild? row27031Orientation.signs box27031_4_gram35_run0 0 0 0 10 (-134385244250003) true = box27031_4_gram35_right := by decide +kernel

private def box27031_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram35_left.bind (run row27031Orientation.signs 17 0x432132402140213032102143423132a0a3402130a42042a7423132a0a270a410a310))).map Grid.toRows)
private def box27031_4_gram36_run0 : Option (Grid 12) := box27031_4_gram36_run0Rows.map Grid.ofRows
private theorem box27031_4_gram36_run0_eq : (box27031_4_gram35_left.bind (run row27031Orientation.signs 17 0x432132402140213032102143423132a0a3402130a42042a7423132a0a270a410a310)) = box27031_4_gram36_run0 := by decide +kernel

private theorem box27031_4_gram36_run : box27031_4_gram35_left.bind (run row27031Orientation.signs 17 0x432132402140213032102143423132a0a3402130a42042a7423132a0a270a410a310) = box27031_4_gram36_run0 :=
  box27031_4_gram36_run0_eq

def box27031_4_gram36 : Tree 12 := .close 17 0x432132402140213032102143423132a0a3402130a42042a7423132a0a270a410a310
private theorem box27031_4_gram36_checked : box27031_4_gram36.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram35_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram36_run (by decide +kernel)

private def box27031_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram35_right.bind (run row27031Orientation.signs 6 0x87a080a787a0a270a130a410))).map Grid.toRows)
private def box27031_4_gram37_run0 : Option (Grid 12) := box27031_4_gram37_run0Rows.map Grid.ofRows
private theorem box27031_4_gram37_run0_eq : (box27031_4_gram35_right.bind (run row27031Orientation.signs 6 0x87a080a787a0a270a130a410)) = box27031_4_gram37_run0 := by decide +kernel

private theorem box27031_4_gram37_run : box27031_4_gram35_right.bind (run row27031Orientation.signs 6 0x87a080a787a0a270a130a410) = box27031_4_gram37_run0 :=
  box27031_4_gram37_run0_eq

private def box27031_4_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram37_run0 0 0 4 7 (-135236266643703) false).map Grid.toRows)
private def box27031_4_gram37_left : Option (Grid 12) := box27031_4_gram37_leftRows.map Grid.ofRows
private theorem box27031_4_gram37_left_eq : splitChild? row27031Orientation.signs box27031_4_gram37_run0 0 0 4 7 (-135236266643703) false = box27031_4_gram37_left := by decide +kernel

private def box27031_4_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram37_run0 0 0 4 7 (-135236266643703) true).map Grid.toRows)
private def box27031_4_gram37_right : Option (Grid 12) := box27031_4_gram37_rightRows.map Grid.ofRows
private theorem box27031_4_gram37_right_eq : splitChild? row27031Orientation.signs box27031_4_gram37_run0 0 0 4 7 (-135236266643703) true = box27031_4_gram37_right := by decide +kernel

private def box27031_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram37_left.bind (run row27031Orientation.signs 11 0x7130731071a4a174734173a0a470a42042a7a4977194))).map Grid.toRows)
private def box27031_4_gram38_run0 : Option (Grid 12) := box27031_4_gram38_run0Rows.map Grid.ofRows
private theorem box27031_4_gram38_run0_eq : (box27031_4_gram37_left.bind (run row27031Orientation.signs 11 0x7130731071a4a174734173a0a470a42042a7a4977194)) = box27031_4_gram38_run0 := by decide +kernel

private theorem box27031_4_gram38_run : box27031_4_gram37_left.bind (run row27031Orientation.signs 11 0x7130731071a4a174734173a0a470a42042a7a4977194) = box27031_4_gram38_run0 :=
  box27031_4_gram38_run0_eq

def box27031_4_gram38 : Tree 12 := .close 11 0x7130731071a4a174734173a0a470a42042a7a4977194
private theorem box27031_4_gram38_checked : box27031_4_gram38.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram37_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram38_run (by decide +kernel)

private def box27031_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram37_right.bind (run row27031Orientation.signs 6 0x70848074804384a0a4708470))).map Grid.toRows)
private def box27031_4_gram39_run0 : Option (Grid 12) := box27031_4_gram39_run0Rows.map Grid.ofRows
private theorem box27031_4_gram39_run0_eq : (box27031_4_gram37_right.bind (run row27031Orientation.signs 6 0x70848074804384a0a4708470)) = box27031_4_gram39_run0 := by decide +kernel

private theorem box27031_4_gram39_run : box27031_4_gram37_right.bind (run row27031Orientation.signs 6 0x70848074804384a0a4708470) = box27031_4_gram39_run0 :=
  box27031_4_gram39_run0_eq

def box27031_4_gram39 : Tree 12 := .close 6 0x70848074804384a0a4708470
private theorem box27031_4_gram39_checked : box27031_4_gram39.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram37_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram39_run (by decide +kernel)

def box27031_4_gram37 : Tree 12 := .split 6 0x87a080a787a0a270a130a410 4 7 (-135236266643703) box27031_4_gram38 box27031_4_gram39
private theorem box27031_4_gram37_checked : box27031_4_gram37.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram35_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram37_run box27031_4_gram37_left_eq box27031_4_gram37_right_eq box27031_4_gram38_checked box27031_4_gram39_checked

def box27031_4_gram35 : Tree 12 := .split 1 0x4270 0 10 (-134385244250003) box27031_4_gram36 box27031_4_gram37
private theorem box27031_4_gram35_checked : box27031_4_gram35.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram21_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram35_run box27031_4_gram35_left_eq box27031_4_gram35_right_eq box27031_4_gram36_checked box27031_4_gram37_checked

def box27031_4_gram21 : Tree 12 := .split 0 0x0 4 7 (-158702531986861) box27031_4_gram22 box27031_4_gram35
private theorem box27031_4_gram21_checked : box27031_4_gram21.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram20_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram21_run box27031_4_gram21_left_eq box27031_4_gram21_right_eq box27031_4_gram22_checked box27031_4_gram35_checked

private def box27031_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram20_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_4_gram40_run0 : Option (Grid 12) := box27031_4_gram40_run0Rows.map Grid.ofRows
private theorem box27031_4_gram40_run0_eq : (box27031_4_gram20_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_4_gram40_run0 := by decide +kernel

private theorem box27031_4_gram40_run : box27031_4_gram20_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_4_gram40_run0 :=
  box27031_4_gram40_run0_eq

private def box27031_4_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram40_run0 0 0 4 7 (-158702531986861) false).map Grid.toRows)
private def box27031_4_gram40_left : Option (Grid 12) := box27031_4_gram40_leftRows.map Grid.ofRows
private theorem box27031_4_gram40_left_eq : splitChild? row27031Orientation.signs box27031_4_gram40_run0 0 0 4 7 (-158702531986861) false = box27031_4_gram40_left := by decide +kernel

private def box27031_4_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram40_run0 0 0 4 7 (-158702531986861) true).map Grid.toRows)
private def box27031_4_gram40_right : Option (Grid 12) := box27031_4_gram40_rightRows.map Grid.ofRows
private theorem box27031_4_gram40_right_eq : splitChild? row27031Orientation.signs box27031_4_gram40_run0 0 0 4 7 (-158702531986861) true = box27031_4_gram40_right := by decide +kernel

private def box27031_4_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram40_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_4_gram41_run0 : Option (Grid 12) := box27031_4_gram41_run0Rows.map Grid.ofRows
private theorem box27031_4_gram41_run0_eq : (box27031_4_gram40_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_4_gram41_run0 := by decide +kernel

private theorem box27031_4_gram41_run : box27031_4_gram40_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_4_gram41_run0 :=
  box27031_4_gram41_run0_eq

private def box27031_4_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram41_run0 0 0 0 10 (-134385244250003) false).map Grid.toRows)
private def box27031_4_gram41_left : Option (Grid 12) := box27031_4_gram41_leftRows.map Grid.ofRows
private theorem box27031_4_gram41_left_eq : splitChild? row27031Orientation.signs box27031_4_gram41_run0 0 0 0 10 (-134385244250003) false = box27031_4_gram41_left := by decide +kernel

private def box27031_4_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram41_run0 0 0 0 10 (-134385244250003) true).map Grid.toRows)
private def box27031_4_gram41_right : Option (Grid 12) := box27031_4_gram41_rightRows.map Grid.ofRows
private theorem box27031_4_gram41_right_eq : splitChild? row27031Orientation.signs box27031_4_gram41_run0 0 0 0 10 (-134385244250003) true = box27031_4_gram41_right := by decide +kernel

private def box27031_4_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram41_left.bind (run row27031Orientation.signs 1 0xa340))).map Grid.toRows)
private def box27031_4_gram42_run0 : Option (Grid 12) := box27031_4_gram42_run0Rows.map Grid.ofRows
private theorem box27031_4_gram42_run0_eq : (box27031_4_gram41_left.bind (run row27031Orientation.signs 1 0xa340)) = box27031_4_gram42_run0 := by decide +kernel

private theorem box27031_4_gram42_run : box27031_4_gram41_left.bind (run row27031Orientation.signs 1 0xa340) = box27031_4_gram42_run0 :=
  box27031_4_gram42_run0_eq

private def box27031_4_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram42_run0 0 0 0 7 (88303735957384) false).map Grid.toRows)
private def box27031_4_gram42_left : Option (Grid 12) := box27031_4_gram42_leftRows.map Grid.ofRows
private theorem box27031_4_gram42_left_eq : splitChild? row27031Orientation.signs box27031_4_gram42_run0 0 0 0 7 (88303735957384) false = box27031_4_gram42_left := by decide +kernel

private def box27031_4_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram42_run0 0 0 0 7 (88303735957384) true).map Grid.toRows)
private def box27031_4_gram42_right : Option (Grid 12) := box27031_4_gram42_rightRows.map Grid.ofRows
private theorem box27031_4_gram42_right_eq : splitChild? row27031Orientation.signs box27031_4_gram42_run0 0 0 0 7 (88303735957384) true = box27031_4_gram42_right := by decide +kernel

private def box27031_4_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram42_left.bind (run row27031Orientation.signs 6 0x4231213032a0a13042a7a270))).map Grid.toRows)
private def box27031_4_gram43_run0 : Option (Grid 12) := box27031_4_gram43_run0Rows.map Grid.ofRows
private theorem box27031_4_gram43_run0_eq : (box27031_4_gram42_left.bind (run row27031Orientation.signs 6 0x4231213032a0a13042a7a270)) = box27031_4_gram43_run0 := by decide +kernel

private theorem box27031_4_gram43_run : box27031_4_gram42_left.bind (run row27031Orientation.signs 6 0x4231213032a0a13042a7a270) = box27031_4_gram43_run0 :=
  box27031_4_gram43_run0_eq

private def box27031_4_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram43_run0 0 0 4 7 (-182168797330019) false).map Grid.toRows)
private def box27031_4_gram43_left : Option (Grid 12) := box27031_4_gram43_leftRows.map Grid.ofRows
private theorem box27031_4_gram43_left_eq : splitChild? row27031Orientation.signs box27031_4_gram43_run0 0 0 4 7 (-182168797330019) false = box27031_4_gram43_left := by decide +kernel

private def box27031_4_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram43_run0 0 0 4 7 (-182168797330019) true).map Grid.toRows)
private def box27031_4_gram43_right : Option (Grid 12) := box27031_4_gram43_rightRows.map Grid.ofRows
private theorem box27031_4_gram43_right_eq : splitChild? row27031Orientation.signs box27031_4_gram43_run0 0 0 4 7 (-182168797330019) true = box27031_4_gram43_right := by decide +kernel

private def box27031_4_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram43_left.bind (run row27031Orientation.signs 6 0x314232414270324042a7a497))).map Grid.toRows)
private def box27031_4_gram44_run0 : Option (Grid 12) := box27031_4_gram44_run0Rows.map Grid.ofRows
private theorem box27031_4_gram44_run0_eq : (box27031_4_gram43_left.bind (run row27031Orientation.signs 6 0x314232414270324042a7a497)) = box27031_4_gram44_run0 := by decide +kernel

private theorem box27031_4_gram44_run : box27031_4_gram43_left.bind (run row27031Orientation.signs 6 0x314232414270324042a7a497) = box27031_4_gram44_run0 :=
  box27031_4_gram44_run0_eq

def box27031_4_gram44 : Tree 12 := .close 6 0x314232414270324042a7a497
private theorem box27031_4_gram44_checked : box27031_4_gram44.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram43_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram44_run (by decide +kernel)

private def box27031_4_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram43_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_4_gram45_run0 : Option (Grid 12) := box27031_4_gram45_run0Rows.map Grid.ofRows
private theorem box27031_4_gram45_run0_eq : (box27031_4_gram43_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_4_gram45_run0 := by decide +kernel

private theorem box27031_4_gram45_run : box27031_4_gram43_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_4_gram45_run0 :=
  box27031_4_gram45_run0_eq

def box27031_4_gram45 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_4_gram45_checked : box27031_4_gram45.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram43_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram45_run (by decide +kernel)

def box27031_4_gram43 : Tree 12 := .split 6 0x4231213032a0a13042a7a270 4 7 (-182168797330019) box27031_4_gram44 box27031_4_gram45
private theorem box27031_4_gram43_checked : box27031_4_gram43.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram42_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram43_run box27031_4_gram43_left_eq box27031_4_gram43_right_eq box27031_4_gram44_checked box27031_4_gram45_checked

private def box27031_4_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram42_right.bind (run row27031Orientation.signs 5 0x213032a0a130a320a270))).map Grid.toRows)
private def box27031_4_gram46_run0 : Option (Grid 12) := box27031_4_gram46_run0Rows.map Grid.ofRows
private theorem box27031_4_gram46_run0_eq : (box27031_4_gram42_right.bind (run row27031Orientation.signs 5 0x213032a0a130a320a270)) = box27031_4_gram46_run0 := by decide +kernel

private theorem box27031_4_gram46_run : box27031_4_gram42_right.bind (run row27031Orientation.signs 5 0x213032a0a130a320a270) = box27031_4_gram46_run0 :=
  box27031_4_gram46_run0_eq

private def box27031_4_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram46_run0 0 0 4 7 (-182168797330019) false).map Grid.toRows)
private def box27031_4_gram46_left : Option (Grid 12) := box27031_4_gram46_leftRows.map Grid.ofRows
private theorem box27031_4_gram46_left_eq : splitChild? row27031Orientation.signs box27031_4_gram46_run0 0 0 4 7 (-182168797330019) false = box27031_4_gram46_left := by decide +kernel

private def box27031_4_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram46_run0 0 0 4 7 (-182168797330019) true).map Grid.toRows)
private def box27031_4_gram46_right : Option (Grid 12) := box27031_4_gram46_rightRows.map Grid.ofRows
private theorem box27031_4_gram46_right_eq : splitChild? row27031Orientation.signs box27031_4_gram46_run0 0 0 4 7 (-182168797330019) true = box27031_4_gram46_right := by decide +kernel

private def box27031_4_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram46_left.bind (run row27031Orientation.signs 13 0x9430931091749074907292a1a971907193417140719491747140))).map Grid.toRows)
private def box27031_4_gram47_run0 : Option (Grid 12) := box27031_4_gram47_run0Rows.map Grid.ofRows
private theorem box27031_4_gram47_run0_eq : (box27031_4_gram46_left.bind (run row27031Orientation.signs 13 0x9430931091749074907292a1a971907193417140719491747140)) = box27031_4_gram47_run0 := by decide +kernel

private theorem box27031_4_gram47_run : box27031_4_gram46_left.bind (run row27031Orientation.signs 13 0x9430931091749074907292a1a971907193417140719491747140) = box27031_4_gram47_run0 :=
  box27031_4_gram47_run0_eq

def box27031_4_gram47 : Tree 12 := .close 13 0x9430931091749074907292a1a971907193417140719491747140
private theorem box27031_4_gram47_checked : box27031_4_gram47.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram46_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram47_run (by decide +kernel)

private def box27031_4_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram46_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_4_gram48_run0 : Option (Grid 12) := box27031_4_gram48_run0Rows.map Grid.ofRows
private theorem box27031_4_gram48_run0_eq : (box27031_4_gram46_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_4_gram48_run0 := by decide +kernel

private theorem box27031_4_gram48_run : box27031_4_gram46_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_4_gram48_run0 :=
  box27031_4_gram48_run0_eq

def box27031_4_gram48 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_4_gram48_checked : box27031_4_gram48.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram46_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram48_run (by decide +kernel)

def box27031_4_gram46 : Tree 12 := .split 5 0x213032a0a130a320a270 4 7 (-182168797330019) box27031_4_gram47 box27031_4_gram48
private theorem box27031_4_gram46_checked : box27031_4_gram46.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram42_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram46_run box27031_4_gram46_left_eq box27031_4_gram46_right_eq box27031_4_gram47_checked box27031_4_gram48_checked

def box27031_4_gram42 : Tree 12 := .split 1 0xa340 0 7 (88303735957384) box27031_4_gram43 box27031_4_gram46
private theorem box27031_4_gram42_checked : box27031_4_gram42.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram41_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram42_run box27031_4_gram42_left_eq box27031_4_gram42_right_eq box27031_4_gram43_checked box27031_4_gram46_checked

private def box27031_4_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram41_right.bind (run row27031Orientation.signs 1 0xa130))).map Grid.toRows)
private def box27031_4_gram49_run0 : Option (Grid 12) := box27031_4_gram49_run0Rows.map Grid.ofRows
private theorem box27031_4_gram49_run0_eq : (box27031_4_gram41_right.bind (run row27031Orientation.signs 1 0xa130)) = box27031_4_gram49_run0 := by decide +kernel

private theorem box27031_4_gram49_run : box27031_4_gram41_right.bind (run row27031Orientation.signs 1 0xa130) = box27031_4_gram49_run0 :=
  box27031_4_gram49_run0_eq

private def box27031_4_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram49_run0 0 0 0 7 (88303735957384) false).map Grid.toRows)
private def box27031_4_gram49_left : Option (Grid 12) := box27031_4_gram49_leftRows.map Grid.ofRows
private theorem box27031_4_gram49_left_eq : splitChild? row27031Orientation.signs box27031_4_gram49_run0 0 0 0 7 (88303735957384) false = box27031_4_gram49_left := by decide +kernel

private def box27031_4_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram49_run0 0 0 0 7 (88303735957384) true).map Grid.toRows)
private def box27031_4_gram49_right : Option (Grid 12) := box27031_4_gram49_rightRows.map Grid.ofRows
private theorem box27031_4_gram49_right_eq : splitChild? row27031Orientation.signs box27031_4_gram49_run0 0 0 0 7 (88303735957384) true = box27031_4_gram49_right := by decide +kernel

private theorem box27031_4_gram50_run : box27031_4_gram49_left.bind (run row27031Orientation.signs 0 0x0) = box27031_4_gram49_left :=
  run_from_zero row27031Orientation.signs 0 box27031_4_gram49_left

private def box27031_4_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram49_left 0 0 4 7 (-182168797330019) false).map Grid.toRows)
private def box27031_4_gram50_left : Option (Grid 12) := box27031_4_gram50_leftRows.map Grid.ofRows
private theorem box27031_4_gram50_left_eq : splitChild? row27031Orientation.signs box27031_4_gram49_left 0 0 4 7 (-182168797330019) false = box27031_4_gram50_left := by decide +kernel

private def box27031_4_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram49_left 0 0 4 7 (-182168797330019) true).map Grid.toRows)
private def box27031_4_gram50_right : Option (Grid 12) := box27031_4_gram50_rightRows.map Grid.ofRows
private theorem box27031_4_gram50_right_eq : splitChild? row27031Orientation.signs box27031_4_gram49_left 0 0 4 7 (-182168797330019) true = box27031_4_gram50_right := by decide +kernel

private def box27031_4_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram50_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194))).map Grid.toRows)
private def box27031_4_gram51_run0 : Option (Grid 12) := box27031_4_gram51_run0Rows.map Grid.ofRows
private theorem box27031_4_gram51_run0_eq : (box27031_4_gram50_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194)) = box27031_4_gram51_run0 := by decide +kernel

private theorem box27031_4_gram51_run : box27031_4_gram50_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194) = box27031_4_gram51_run0 :=
  box27031_4_gram51_run0_eq

def box27031_4_gram51 : Tree 12 := .close 5 0xa471a4707140a4977194
private theorem box27031_4_gram51_checked : box27031_4_gram51.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram50_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram51_run (by decide +kernel)

private def box27031_4_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram50_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_4_gram52_run0 : Option (Grid 12) := box27031_4_gram52_run0Rows.map Grid.ofRows
private theorem box27031_4_gram52_run0_eq : (box27031_4_gram50_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_4_gram52_run0 := by decide +kernel

private theorem box27031_4_gram52_run : box27031_4_gram50_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_4_gram52_run0 :=
  box27031_4_gram52_run0_eq

def box27031_4_gram52 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_4_gram52_checked : box27031_4_gram52.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram50_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram52_run (by decide +kernel)

def box27031_4_gram50 : Tree 12 := .split 0 0x0 4 7 (-182168797330019) box27031_4_gram51 box27031_4_gram52
private theorem box27031_4_gram50_checked : box27031_4_gram50.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram49_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram50_run box27031_4_gram50_left_eq box27031_4_gram50_right_eq box27031_4_gram51_checked box27031_4_gram52_checked

private def box27031_4_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram49_right.bind (run row27031Orientation.signs 3 0xa130a320a270))).map Grid.toRows)
private def box27031_4_gram53_run0 : Option (Grid 12) := box27031_4_gram53_run0Rows.map Grid.ofRows
private theorem box27031_4_gram53_run0_eq : (box27031_4_gram49_right.bind (run row27031Orientation.signs 3 0xa130a320a270)) = box27031_4_gram53_run0 := by decide +kernel

private theorem box27031_4_gram53_run : box27031_4_gram49_right.bind (run row27031Orientation.signs 3 0xa130a320a270) = box27031_4_gram53_run0 :=
  box27031_4_gram53_run0_eq

private def box27031_4_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram53_run0 0 0 4 7 (-182168797330019) false).map Grid.toRows)
private def box27031_4_gram53_left : Option (Grid 12) := box27031_4_gram53_leftRows.map Grid.ofRows
private theorem box27031_4_gram53_left_eq : splitChild? row27031Orientation.signs box27031_4_gram53_run0 0 0 4 7 (-182168797330019) false = box27031_4_gram53_left := by decide +kernel

private def box27031_4_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram53_run0 0 0 4 7 (-182168797330019) true).map Grid.toRows)
private def box27031_4_gram53_right : Option (Grid 12) := box27031_4_gram53_rightRows.map Grid.ofRows
private theorem box27031_4_gram53_right_eq : splitChild? row27031Orientation.signs box27031_4_gram53_run0 0 0 4 7 (-182168797330019) true = box27031_4_gram53_right := by decide +kernel

private def box27031_4_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram53_left.bind (run row27031Orientation.signs 21 0x90439372907292a1a971934173a032a0a3707340213091749071734132a0a3407140a497719491747140))).map Grid.toRows)
private def box27031_4_gram54_run0 : Option (Grid 12) := box27031_4_gram54_run0Rows.map Grid.ofRows
private theorem box27031_4_gram54_run0_eq : (box27031_4_gram53_left.bind (run row27031Orientation.signs 21 0x90439372907292a1a971934173a032a0a3707340213091749071734132a0a3407140a497719491747140)) = box27031_4_gram54_run0 := by decide +kernel

private theorem box27031_4_gram54_run : box27031_4_gram53_left.bind (run row27031Orientation.signs 21 0x90439372907292a1a971934173a032a0a3707340213091749071734132a0a3407140a497719491747140) = box27031_4_gram54_run0 :=
  box27031_4_gram54_run0_eq

def box27031_4_gram54 : Tree 12 := .close 21 0x90439372907292a1a971934173a032a0a3707340213091749071734132a0a3407140a497719491747140
private theorem box27031_4_gram54_checked : box27031_4_gram54.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram53_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram54_run (by decide +kernel)

private def box27031_4_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram53_right.bind (run row27031Orientation.signs 4 0xa470a074a4717140))).map Grid.toRows)
private def box27031_4_gram55_run0 : Option (Grid 12) := box27031_4_gram55_run0Rows.map Grid.ofRows
private theorem box27031_4_gram55_run0_eq : (box27031_4_gram53_right.bind (run row27031Orientation.signs 4 0xa470a074a4717140)) = box27031_4_gram55_run0 := by decide +kernel

private theorem box27031_4_gram55_run : box27031_4_gram53_right.bind (run row27031Orientation.signs 4 0xa470a074a4717140) = box27031_4_gram55_run0 :=
  box27031_4_gram55_run0_eq

def box27031_4_gram55 : Tree 12 := .close 4 0xa470a074a4717140
private theorem box27031_4_gram55_checked : box27031_4_gram55.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram53_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram55_run (by decide +kernel)

def box27031_4_gram53 : Tree 12 := .split 3 0xa130a320a270 4 7 (-182168797330019) box27031_4_gram54 box27031_4_gram55
private theorem box27031_4_gram53_checked : box27031_4_gram53.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram49_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram53_run box27031_4_gram53_left_eq box27031_4_gram53_right_eq box27031_4_gram54_checked box27031_4_gram55_checked

def box27031_4_gram49 : Tree 12 := .split 1 0xa130 0 7 (88303735957384) box27031_4_gram50 box27031_4_gram53
private theorem box27031_4_gram49_checked : box27031_4_gram49.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram41_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram49_run box27031_4_gram49_left_eq box27031_4_gram49_right_eq box27031_4_gram50_checked box27031_4_gram53_checked

def box27031_4_gram41 : Tree 12 := .split 2 0xa4977194 0 10 (-134385244250003) box27031_4_gram42 box27031_4_gram49
private theorem box27031_4_gram41_checked : box27031_4_gram41.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram40_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram41_run box27031_4_gram41_left_eq box27031_4_gram41_right_eq box27031_4_gram42_checked box27031_4_gram49_checked

private theorem box27031_4_gram56_run : box27031_4_gram40_right.bind (run row27031Orientation.signs 0 0x0) = box27031_4_gram40_right :=
  run_from_zero row27031Orientation.signs 0 box27031_4_gram40_right

private def box27031_4_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram40_right 0 0 0 10 (-134385244250003) false).map Grid.toRows)
private def box27031_4_gram56_left : Option (Grid 12) := box27031_4_gram56_leftRows.map Grid.ofRows
private theorem box27031_4_gram56_left_eq : splitChild? row27031Orientation.signs box27031_4_gram40_right 0 0 0 10 (-134385244250003) false = box27031_4_gram56_left := by decide +kernel

private def box27031_4_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram40_right 0 0 0 10 (-134385244250003) true).map Grid.toRows)
private def box27031_4_gram56_right : Option (Grid 12) := box27031_4_gram56_rightRows.map Grid.ofRows
private theorem box27031_4_gram56_right_eq : splitChild? row27031Orientation.signs box27031_4_gram40_right 0 0 0 10 (-134385244250003) true = box27031_4_gram56_right := by decide +kernel

private def box27031_4_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram56_left.bind (run row27031Orientation.signs 8 0x4230213073a032a0a270a130a410a310))).map Grid.toRows)
private def box27031_4_gram57_run0 : Option (Grid 12) := box27031_4_gram57_run0Rows.map Grid.ofRows
private theorem box27031_4_gram57_run0_eq : (box27031_4_gram56_left.bind (run row27031Orientation.signs 8 0x4230213073a032a0a270a130a410a310)) = box27031_4_gram57_run0 := by decide +kernel

private theorem box27031_4_gram57_run : box27031_4_gram56_left.bind (run row27031Orientation.signs 8 0x4230213073a032a0a270a130a410a310) = box27031_4_gram57_run0 :=
  box27031_4_gram57_run0_eq

private def box27031_4_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram57_run0 0 0 0 7 (88303735957384) false).map Grid.toRows)
private def box27031_4_gram57_left : Option (Grid 12) := box27031_4_gram57_leftRows.map Grid.ofRows
private theorem box27031_4_gram57_left_eq : splitChild? row27031Orientation.signs box27031_4_gram57_run0 0 0 0 7 (88303735957384) false = box27031_4_gram57_left := by decide +kernel

private def box27031_4_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram57_run0 0 0 0 7 (88303735957384) true).map Grid.toRows)
private def box27031_4_gram57_right : Option (Grid 12) := box27031_4_gram57_rightRows.map Grid.ofRows
private theorem box27031_4_gram57_right_eq : splitChild? row27031Orientation.signs box27031_4_gram57_run0 0 0 0 7 (88303735957384) true = box27031_4_gram57_right := by decide +kernel

private def box27031_4_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram57_left.bind (run row27031Orientation.signs 12 0x71407420712042a721a771a4a174423132a0a470a2707130))).map Grid.toRows)
private def box27031_4_gram58_run0 : Option (Grid 12) := box27031_4_gram58_run0Rows.map Grid.ofRows
private theorem box27031_4_gram58_run0_eq : (box27031_4_gram57_left.bind (run row27031Orientation.signs 12 0x71407420712042a721a771a4a174423132a0a470a2707130)) = box27031_4_gram58_run0 := by decide +kernel

private theorem box27031_4_gram58_run : box27031_4_gram57_left.bind (run row27031Orientation.signs 12 0x71407420712042a721a771a4a174423132a0a470a2707130) = box27031_4_gram58_run0 :=
  box27031_4_gram58_run0_eq

def box27031_4_gram58 : Tree 12 := .close 12 0x71407420712042a721a771a4a174423132a0a470a2707130
private theorem box27031_4_gram58_checked : box27031_4_gram58.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram57_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram58_run (by decide +kernel)

private def box27031_4_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram57_right.bind (run row27031Orientation.signs 5 0xa471a470714071307320))).map Grid.toRows)
private def box27031_4_gram59_run0 : Option (Grid 12) := box27031_4_gram59_run0Rows.map Grid.ofRows
private theorem box27031_4_gram59_run0_eq : (box27031_4_gram57_right.bind (run row27031Orientation.signs 5 0xa471a470714071307320)) = box27031_4_gram59_run0 := by decide +kernel

private theorem box27031_4_gram59_run : box27031_4_gram57_right.bind (run row27031Orientation.signs 5 0xa471a470714071307320) = box27031_4_gram59_run0 :=
  box27031_4_gram59_run0_eq

def box27031_4_gram59 : Tree 12 := .close 5 0xa471a470714071307320
private theorem box27031_4_gram59_checked : box27031_4_gram59.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram57_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram59_run (by decide +kernel)

def box27031_4_gram57 : Tree 12 := .split 8 0x4230213073a032a0a270a130a410a310 0 7 (88303735957384) box27031_4_gram58 box27031_4_gram59
private theorem box27031_4_gram57_checked : box27031_4_gram57.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram56_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram57_run box27031_4_gram57_left_eq box27031_4_gram57_right_eq box27031_4_gram58_checked box27031_4_gram59_checked

private def box27031_4_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram56_right.bind (run row27031Orientation.signs 2 0xa410a310))).map Grid.toRows)
private def box27031_4_gram60_run0 : Option (Grid 12) := box27031_4_gram60_run0Rows.map Grid.ofRows
private theorem box27031_4_gram60_run0_eq : (box27031_4_gram56_right.bind (run row27031Orientation.signs 2 0xa410a310)) = box27031_4_gram60_run0 := by decide +kernel

private theorem box27031_4_gram60_run : box27031_4_gram56_right.bind (run row27031Orientation.signs 2 0xa410a310) = box27031_4_gram60_run0 :=
  box27031_4_gram60_run0_eq

private def box27031_4_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram60_run0 0 0 0 7 (88303735957384) false).map Grid.toRows)
private def box27031_4_gram60_left : Option (Grid 12) := box27031_4_gram60_leftRows.map Grid.ofRows
private theorem box27031_4_gram60_left_eq : splitChild? row27031Orientation.signs box27031_4_gram60_run0 0 0 0 7 (88303735957384) false = box27031_4_gram60_left := by decide +kernel

private def box27031_4_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram60_run0 0 0 0 7 (88303735957384) true).map Grid.toRows)
private def box27031_4_gram60_right : Option (Grid 12) := box27031_4_gram60_rightRows.map Grid.ofRows
private theorem box27031_4_gram60_right_eq : splitChild? row27031Orientation.signs box27031_4_gram60_run0 0 0 0 7 (88303735957384) true = box27031_4_gram60_right := by decide +kernel

private def box27031_4_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram60_left.bind (run row27031Orientation.signs 9 0x87a042317130213042a773a032a0a2704270))).map Grid.toRows)
private def box27031_4_gram61_run0 : Option (Grid 12) := box27031_4_gram61_run0Rows.map Grid.ofRows
private theorem box27031_4_gram61_run0_eq : (box27031_4_gram60_left.bind (run row27031Orientation.signs 9 0x87a042317130213042a773a032a0a2704270)) = box27031_4_gram61_run0 := by decide +kernel

private theorem box27031_4_gram61_run : box27031_4_gram60_left.bind (run row27031Orientation.signs 9 0x87a042317130213042a773a032a0a2704270) = box27031_4_gram61_run0 :=
  box27031_4_gram61_run0_eq

private def box27031_4_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram61_run0 0 0 4 7 (-135236266643703) false).map Grid.toRows)
private def box27031_4_gram61_left : Option (Grid 12) := box27031_4_gram61_leftRows.map Grid.ofRows
private theorem box27031_4_gram61_left_eq : splitChild? row27031Orientation.signs box27031_4_gram61_run0 0 0 4 7 (-135236266643703) false = box27031_4_gram61_left := by decide +kernel

private def box27031_4_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram61_run0 0 0 4 7 (-135236266643703) true).map Grid.toRows)
private def box27031_4_gram61_right : Option (Grid 12) := box27031_4_gram61_rightRows.map Grid.ofRows
private theorem box27031_4_gram61_right_eq : splitChild? row27031Orientation.signs box27031_4_gram61_run0 0 0 4 7 (-135236266643703) true = box27031_4_gram61_right := by decide +kernel

private def box27031_4_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram61_left.bind (run row27031Orientation.signs 3 0x429792744270))).map Grid.toRows)
private def box27031_4_gram62_run0 : Option (Grid 12) := box27031_4_gram62_run0Rows.map Grid.ofRows
private theorem box27031_4_gram62_run0_eq : (box27031_4_gram61_left.bind (run row27031Orientation.signs 3 0x429792744270)) = box27031_4_gram62_run0 := by decide +kernel

private theorem box27031_4_gram62_run : box27031_4_gram61_left.bind (run row27031Orientation.signs 3 0x429792744270) = box27031_4_gram62_run0 :=
  box27031_4_gram62_run0_eq

def box27031_4_gram62 : Tree 12 := .close 3 0x429792744270
private theorem box27031_4_gram62_checked : box27031_4_gram62.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram61_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram62_run (by decide +kernel)

private def box27031_4_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram61_right.bind (run row27031Orientation.signs 4 0x874184a0a4707140))).map Grid.toRows)
private def box27031_4_gram63_run0 : Option (Grid 12) := box27031_4_gram63_run0Rows.map Grid.ofRows
private theorem box27031_4_gram63_run0_eq : (box27031_4_gram61_right.bind (run row27031Orientation.signs 4 0x874184a0a4707140)) = box27031_4_gram63_run0 := by decide +kernel

private theorem box27031_4_gram63_run : box27031_4_gram61_right.bind (run row27031Orientation.signs 4 0x874184a0a4707140) = box27031_4_gram63_run0 :=
  box27031_4_gram63_run0_eq

def box27031_4_gram63 : Tree 12 := .close 4 0x874184a0a4707140
private theorem box27031_4_gram63_checked : box27031_4_gram63.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram61_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram63_run (by decide +kernel)

def box27031_4_gram61 : Tree 12 := .split 9 0x87a042317130213042a773a032a0a2704270 4 7 (-135236266643703) box27031_4_gram62 box27031_4_gram63
private theorem box27031_4_gram61_checked : box27031_4_gram61.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram60_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram61_run box27031_4_gram61_left_eq box27031_4_gram61_right_eq box27031_4_gram62_checked box27031_4_gram63_checked

private def box27031_4_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram60_right.bind (run row27031Orientation.signs 18 0x109491749074907292a1a97174a0a4709174a4717140a1307130213073a032a0a2707320))).map Grid.toRows)
private def box27031_4_gram64_run0 : Option (Grid 12) := box27031_4_gram64_run0Rows.map Grid.ofRows
private theorem box27031_4_gram64_run0_eq : (box27031_4_gram60_right.bind (run row27031Orientation.signs 18 0x109491749074907292a1a97174a0a4709174a4717140a1307130213073a032a0a2707320)) = box27031_4_gram64_run0 := by decide +kernel

private theorem box27031_4_gram64_run : box27031_4_gram60_right.bind (run row27031Orientation.signs 18 0x109491749074907292a1a97174a0a4709174a4717140a1307130213073a032a0a2707320) = box27031_4_gram64_run0 :=
  box27031_4_gram64_run0_eq

def box27031_4_gram64 : Tree 12 := .close 18 0x109491749074907292a1a97174a0a4709174a4717140a1307130213073a032a0a2707320
private theorem box27031_4_gram64_checked : box27031_4_gram64.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram60_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram64_run (by decide +kernel)

def box27031_4_gram60 : Tree 12 := .split 2 0xa410a310 0 7 (88303735957384) box27031_4_gram61 box27031_4_gram64
private theorem box27031_4_gram60_checked : box27031_4_gram60.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram56_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram60_run box27031_4_gram60_left_eq box27031_4_gram60_right_eq box27031_4_gram61_checked box27031_4_gram64_checked

def box27031_4_gram56 : Tree 12 := .split 0 0x0 0 10 (-134385244250003) box27031_4_gram57 box27031_4_gram60
private theorem box27031_4_gram56_checked : box27031_4_gram56.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram40_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram56_run box27031_4_gram56_left_eq box27031_4_gram56_right_eq box27031_4_gram57_checked box27031_4_gram60_checked

def box27031_4_gram40 : Tree 12 := .split 1 0x7320 4 7 (-158702531986861) box27031_4_gram41 box27031_4_gram56
private theorem box27031_4_gram40_checked : box27031_4_gram40.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram20_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram40_run box27031_4_gram40_left_eq box27031_4_gram40_right_eq box27031_4_gram41_checked box27031_4_gram56_checked

def box27031_4_gram20 : Tree 12 := .split 0 0x0 0 7 (64837470614226) box27031_4_gram21 box27031_4_gram40
private theorem box27031_4_gram20_checked : box27031_4_gram20.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram20_run box27031_4_gram20_left_eq box27031_4_gram20_right_eq box27031_4_gram21_checked box27031_4_gram40_checked

def box27031_4_gram4 : Tree 12 := .split 0 0x0 0 10 (-158135183724394) box27031_4_gram5 box27031_4_gram20
private theorem box27031_4_gram4_checked : box27031_4_gram4.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram3_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram4_run box27031_4_gram4_left_eq box27031_4_gram4_right_eq box27031_4_gram5_checked box27031_4_gram20_checked

private theorem box27031_4_gram65_run : box27031_4_gram3_right.bind (run row27031Orientation.signs 0 0x0) = box27031_4_gram3_right :=
  run_from_zero row27031Orientation.signs 0 box27031_4_gram3_right

private def box27031_4_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram3_right 0 0 0 10 (-158135183724394) false).map Grid.toRows)
private def box27031_4_gram65_left : Option (Grid 12) := box27031_4_gram65_leftRows.map Grid.ofRows
private theorem box27031_4_gram65_left_eq : splitChild? row27031Orientation.signs box27031_4_gram3_right 0 0 0 10 (-158135183724394) false = box27031_4_gram65_left := by decide +kernel

private def box27031_4_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram3_right 0 0 0 10 (-158135183724394) true).map Grid.toRows)
private def box27031_4_gram65_right : Option (Grid 12) := box27031_4_gram65_rightRows.map Grid.ofRows
private theorem box27031_4_gram65_right_eq : splitChild? row27031Orientation.signs box27031_4_gram3_right 0 0 0 10 (-158135183724394) true = box27031_4_gram65_right := by decide +kernel

private def box27031_4_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram65_left.bind (run row27031Orientation.signs 12 0x7120423142302130325052a77540541050a1a270a130a410))).map Grid.toRows)
private def box27031_4_gram66_run0 : Option (Grid 12) := box27031_4_gram66_run0Rows.map Grid.ofRows
private theorem box27031_4_gram66_run0_eq : (box27031_4_gram65_left.bind (run row27031Orientation.signs 12 0x7120423142302130325052a77540541050a1a270a130a410)) = box27031_4_gram66_run0 := by decide +kernel

private theorem box27031_4_gram66_run : box27031_4_gram65_left.bind (run row27031Orientation.signs 12 0x7120423142302130325052a77540541050a1a270a130a410) = box27031_4_gram66_run0 :=
  box27031_4_gram66_run0_eq

private def box27031_4_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram66_run0 0 0 4 7 (-64837470614227) false).map Grid.toRows)
private def box27031_4_gram66_left : Option (Grid 12) := box27031_4_gram66_leftRows.map Grid.ofRows
private theorem box27031_4_gram66_left_eq : splitChild? row27031Orientation.signs box27031_4_gram66_run0 0 0 4 7 (-64837470614227) false = box27031_4_gram66_left := by decide +kernel

private def box27031_4_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram66_run0 0 0 4 7 (-64837470614227) true).map Grid.toRows)
private def box27031_4_gram66_right : Option (Grid 12) := box27031_4_gram66_rightRows.map Grid.ofRows
private theorem box27031_4_gram66_right_eq : splitChild? row27031Orientation.signs box27031_4_gram66_run0 0 0 4 7 (-64837470614227) true = box27031_4_gram66_right := by decide +kernel

private def box27031_4_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram66_left.bind (run row27031Orientation.signs 4 0x43213240214042a7))).map Grid.toRows)
private def box27031_4_gram67_run0 : Option (Grid 12) := box27031_4_gram67_run0Rows.map Grid.ofRows
private theorem box27031_4_gram67_run0_eq : (box27031_4_gram66_left.bind (run row27031Orientation.signs 4 0x43213240214042a7)) = box27031_4_gram67_run0 := by decide +kernel

private theorem box27031_4_gram67_run : box27031_4_gram66_left.bind (run row27031Orientation.signs 4 0x43213240214042a7) = box27031_4_gram67_run0 :=
  box27031_4_gram67_run0_eq

def box27031_4_gram67 : Tree 12 := .close 4 0x43213240214042a7
private theorem box27031_4_gram67_checked : box27031_4_gram67.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram66_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram67_run (by decide +kernel)

private def box27031_4_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram66_right.bind (run row27031Orientation.signs 3 0x42a7a4717140))).map Grid.toRows)
private def box27031_4_gram68_run0 : Option (Grid 12) := box27031_4_gram68_run0Rows.map Grid.ofRows
private theorem box27031_4_gram68_run0_eq : (box27031_4_gram66_right.bind (run row27031Orientation.signs 3 0x42a7a4717140)) = box27031_4_gram68_run0 := by decide +kernel

private theorem box27031_4_gram68_run : box27031_4_gram66_right.bind (run row27031Orientation.signs 3 0x42a7a4717140) = box27031_4_gram68_run0 :=
  box27031_4_gram68_run0_eq

def box27031_4_gram68 : Tree 12 := .close 3 0x42a7a4717140
private theorem box27031_4_gram68_checked : box27031_4_gram68.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram66_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram68_run (by decide +kernel)

def box27031_4_gram66 : Tree 12 := .split 12 0x7120423142302130325052a77540541050a1a270a130a410 4 7 (-64837470614227) box27031_4_gram67 box27031_4_gram68
private theorem box27031_4_gram66_checked : box27031_4_gram66.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram65_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram66_run box27031_4_gram66_left_eq box27031_4_gram66_right_eq box27031_4_gram67_checked box27031_4_gram68_checked

private def box27031_4_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram65_right.bind (run row27031Orientation.signs 2 0x73a0a410))).map Grid.toRows)
private def box27031_4_gram69_run0 : Option (Grid 12) := box27031_4_gram69_run0Rows.map Grid.ofRows
private theorem box27031_4_gram69_run0_eq : (box27031_4_gram65_right.bind (run row27031Orientation.signs 2 0x73a0a410)) = box27031_4_gram69_run0 := by decide +kernel

private theorem box27031_4_gram69_run : box27031_4_gram65_right.bind (run row27031Orientation.signs 2 0x73a0a410) = box27031_4_gram69_run0 :=
  box27031_4_gram69_run0_eq

private def box27031_4_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram69_run0 0 0 4 7 (-64837470614227) false).map Grid.toRows)
private def box27031_4_gram69_left : Option (Grid 12) := box27031_4_gram69_leftRows.map Grid.ofRows
private theorem box27031_4_gram69_left_eq : splitChild? row27031Orientation.signs box27031_4_gram69_run0 0 0 4 7 (-64837470614227) false = box27031_4_gram69_left := by decide +kernel

private def box27031_4_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram69_run0 0 0 4 7 (-64837470614227) true).map Grid.toRows)
private def box27031_4_gram69_right : Option (Grid 12) := box27031_4_gram69_rightRows.map Grid.ofRows
private theorem box27031_4_gram69_right_eq : splitChild? row27031Orientation.signs box27031_4_gram69_run0 0 0 4 7 (-64837470614227) true = box27031_4_gram69_right := by decide +kernel

private theorem box27031_4_gram70_run : box27031_4_gram69_left.bind (run row27031Orientation.signs 0 0x0) = box27031_4_gram69_left :=
  run_from_zero row27031Orientation.signs 0 box27031_4_gram69_left

private def box27031_4_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram69_left 0 0 0 7 (64837470614226) false).map Grid.toRows)
private def box27031_4_gram70_left : Option (Grid 12) := box27031_4_gram70_leftRows.map Grid.ofRows
private theorem box27031_4_gram70_left_eq : splitChild? row27031Orientation.signs box27031_4_gram69_left 0 0 0 7 (64837470614226) false = box27031_4_gram70_left := by decide +kernel

private def box27031_4_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram69_left 0 0 0 7 (64837470614226) true).map Grid.toRows)
private def box27031_4_gram70_right : Option (Grid 12) := box27031_4_gram70_rightRows.map Grid.ofRows
private theorem box27031_4_gram70_right_eq : splitChild? row27031Orientation.signs box27031_4_gram69_left 0 0 0 7 (64837470614226) true = box27031_4_gram70_right := by decide +kernel

private def box27031_4_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram70_left.bind (run row27031Orientation.signs 7 0xa370a34073407341a47071407120))).map Grid.toRows)
private def box27031_4_gram71_run0 : Option (Grid 12) := box27031_4_gram71_run0Rows.map Grid.ofRows
private theorem box27031_4_gram71_run0_eq : (box27031_4_gram70_left.bind (run row27031Orientation.signs 7 0xa370a34073407341a47071407120)) = box27031_4_gram71_run0 := by decide +kernel

private theorem box27031_4_gram71_run : box27031_4_gram70_left.bind (run row27031Orientation.signs 7 0xa370a34073407341a47071407120) = box27031_4_gram71_run0 :=
  box27031_4_gram71_run0_eq

def box27031_4_gram71 : Tree 12 := .close 7 0xa370a34073407341a47071407120
private theorem box27031_4_gram71_checked : box27031_4_gram71.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram70_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram71_run (by decide +kernel)

private def box27031_4_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram70_right.bind (run row27031Orientation.signs 12 0x312021a7a173714373417340a230713073a0a340a4707140))).map Grid.toRows)
private def box27031_4_gram72_run0 : Option (Grid 12) := box27031_4_gram72_run0Rows.map Grid.ofRows
private theorem box27031_4_gram72_run0_eq : (box27031_4_gram70_right.bind (run row27031Orientation.signs 12 0x312021a7a173714373417340a230713073a0a340a4707140)) = box27031_4_gram72_run0 := by decide +kernel

private theorem box27031_4_gram72_run : box27031_4_gram70_right.bind (run row27031Orientation.signs 12 0x312021a7a173714373417340a230713073a0a340a4707140) = box27031_4_gram72_run0 :=
  box27031_4_gram72_run0_eq

def box27031_4_gram72 : Tree 12 := .close 12 0x312021a7a173714373417340a230713073a0a340a4707140
private theorem box27031_4_gram72_checked : box27031_4_gram72.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram70_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram72_run (by decide +kernel)

def box27031_4_gram70 : Tree 12 := .split 0 0x0 0 7 (64837470614226) box27031_4_gram71 box27031_4_gram72
private theorem box27031_4_gram70_checked : box27031_4_gram70.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram69_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram70_run box27031_4_gram70_left_eq box27031_4_gram70_right_eq box27031_4_gram71_checked box27031_4_gram72_checked

private def box27031_4_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram69_right.bind (run row27031Orientation.signs 11 0xa0737043734173a0a370a340714071307341a4707140))).map Grid.toRows)
private def box27031_4_gram73_run0 : Option (Grid 12) := box27031_4_gram73_run0Rows.map Grid.ofRows
private theorem box27031_4_gram73_run0_eq : (box27031_4_gram69_right.bind (run row27031Orientation.signs 11 0xa0737043734173a0a370a340714071307341a4707140)) = box27031_4_gram73_run0 := by decide +kernel

private theorem box27031_4_gram73_run : box27031_4_gram69_right.bind (run row27031Orientation.signs 11 0xa0737043734173a0a370a340714071307341a4707140) = box27031_4_gram73_run0 :=
  box27031_4_gram73_run0_eq

def box27031_4_gram73 : Tree 12 := .close 11 0xa0737043734173a0a370a340714071307341a4707140
private theorem box27031_4_gram73_checked : box27031_4_gram73.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram69_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram73_run (by decide +kernel)

def box27031_4_gram69 : Tree 12 := .split 2 0x73a0a410 4 7 (-64837470614227) box27031_4_gram70 box27031_4_gram73
private theorem box27031_4_gram69_checked : box27031_4_gram69.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram65_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram69_run box27031_4_gram69_left_eq box27031_4_gram69_right_eq box27031_4_gram70_checked box27031_4_gram73_checked

def box27031_4_gram65 : Tree 12 := .split 0 0x0 0 10 (-158135183724394) box27031_4_gram66 box27031_4_gram69
private theorem box27031_4_gram65_checked : box27031_4_gram65.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram65_run box27031_4_gram65_left_eq box27031_4_gram65_right_eq box27031_4_gram66_checked box27031_4_gram69_checked

def box27031_4_gram3 : Tree 12 := .split 1 0x7120 4 7 (-111770001300544) box27031_4_gram4 box27031_4_gram65
theorem box27031_4_gram3_checked : box27031_4_gram3.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram3_run box27031_4_gram3_left_eq box27031_4_gram3_right_eq box27031_4_gram4_checked box27031_4_gram65_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
