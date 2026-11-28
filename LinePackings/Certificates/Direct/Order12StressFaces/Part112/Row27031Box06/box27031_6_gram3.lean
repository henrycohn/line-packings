module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box06.Bounds

/-! # Gram checks for row 27031 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram2_left.bind (run row27031Orientation.signs 1 0x7120))).map Grid.toRows)
private def box27031_6_gram3_run0 : Option (Grid 12) := box27031_6_gram3_run0Rows.map Grid.ofRows
private theorem box27031_6_gram3_run0_eq : (box27031_6_gram2_left.bind (run row27031Orientation.signs 1 0x7120)) = box27031_6_gram3_run0 := by decide +kernel

private theorem box27031_6_gram3_run : box27031_6_gram2_left.bind (run row27031Orientation.signs 1 0x7120) = box27031_6_gram3_run0 :=
  box27031_6_gram3_run0_eq

private def box27031_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram3_run0 0 0 4 7 (-113219021286511) false).map Grid.toRows)
private def box27031_6_gram3_left : Option (Grid 12) := box27031_6_gram3_leftRows.map Grid.ofRows
private theorem box27031_6_gram3_left_eq : splitChild? row27031Orientation.signs box27031_6_gram3_run0 0 0 4 7 (-113219021286511) false = box27031_6_gram3_left := by decide +kernel

private def box27031_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram3_run0 0 0 4 7 (-113219021286511) true).map Grid.toRows)
private def box27031_6_gram3_right : Option (Grid 12) := box27031_6_gram3_rightRows.map Grid.ofRows
private theorem box27031_6_gram3_right_eq : splitChild? row27031Orientation.signs box27031_6_gram3_run0 0 0 4 7 (-113219021286511) true = box27031_6_gram3_right := by decide +kernel

private theorem box27031_6_gram4_run : box27031_6_gram3_left.bind (run row27031Orientation.signs 0 0x0) = box27031_6_gram3_left :=
  run_from_zero row27031Orientation.signs 0 box27031_6_gram3_left

private def box27031_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram3_left 0 0 0 10 (-159072697795019) false).map Grid.toRows)
private def box27031_6_gram4_left : Option (Grid 12) := box27031_6_gram4_leftRows.map Grid.ofRows
private theorem box27031_6_gram4_left_eq : splitChild? row27031Orientation.signs box27031_6_gram3_left 0 0 0 10 (-159072697795019) false = box27031_6_gram4_left := by decide +kernel

private def box27031_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram3_left 0 0 0 10 (-159072697795019) true).map Grid.toRows)
private def box27031_6_gram4_right : Option (Grid 12) := box27031_6_gram4_rightRows.map Grid.ofRows
private theorem box27031_6_gram4_right_eq : splitChild? row27031Orientation.signs box27031_6_gram3_left 0 0 0 10 (-159072697795019) true = box27031_6_gram4_right := by decide +kernel

private def box27031_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram4_left.bind (run row27031Orientation.signs 6 0x75a0541050a1a130a320a410))).map Grid.toRows)
private def box27031_6_gram5_run0 : Option (Grid 12) := box27031_6_gram5_run0Rows.map Grid.ofRows
private theorem box27031_6_gram5_run0_eq : (box27031_6_gram4_left.bind (run row27031Orientation.signs 6 0x75a0541050a1a130a320a410)) = box27031_6_gram5_run0 := by decide +kernel

private theorem box27031_6_gram5_run : box27031_6_gram4_left.bind (run row27031Orientation.signs 6 0x75a0541050a1a130a320a410) = box27031_6_gram5_run0 :=
  box27031_6_gram5_run0_eq

private def box27031_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram5_run0 0 0 0 7 (66641564686244) false).map Grid.toRows)
private def box27031_6_gram5_left : Option (Grid 12) := box27031_6_gram5_leftRows.map Grid.ofRows
private theorem box27031_6_gram5_left_eq : splitChild? row27031Orientation.signs box27031_6_gram5_run0 0 0 0 7 (66641564686244) false = box27031_6_gram5_left := by decide +kernel

private def box27031_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram5_run0 0 0 0 7 (66641564686244) true).map Grid.toRows)
private def box27031_6_gram5_right : Option (Grid 12) := box27031_6_gram5_rightRows.map Grid.ofRows
private theorem box27031_6_gram5_right_eq : splitChild? row27031Orientation.signs box27031_6_gram5_run0 0 0 0 7 (66641564686244) true = box27031_6_gram5_right := by decide +kernel

private def box27031_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram5_left.bind (run row27031Orientation.signs 7 0x42312130325052a742a775a0a270))).map Grid.toRows)
private def box27031_6_gram6_run0 : Option (Grid 12) := box27031_6_gram6_run0Rows.map Grid.ofRows
private theorem box27031_6_gram6_run0_eq : (box27031_6_gram5_left.bind (run row27031Orientation.signs 7 0x42312130325052a742a775a0a270)) = box27031_6_gram6_run0 := by decide +kernel

private theorem box27031_6_gram6_run : box27031_6_gram5_left.bind (run row27031Orientation.signs 7 0x42312130325052a742a775a0a270) = box27031_6_gram6_run0 :=
  box27031_6_gram6_run0_eq

private def box27031_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram6_run0 0 0 4 7 (-159796477886777) false).map Grid.toRows)
private def box27031_6_gram6_left : Option (Grid 12) := box27031_6_gram6_leftRows.map Grid.ofRows
private theorem box27031_6_gram6_left_eq : splitChild? row27031Orientation.signs box27031_6_gram6_run0 0 0 4 7 (-159796477886777) false = box27031_6_gram6_left := by decide +kernel

private def box27031_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram6_run0 0 0 4 7 (-159796477886777) true).map Grid.toRows)
private def box27031_6_gram6_right : Option (Grid 12) := box27031_6_gram6_rightRows.map Grid.ofRows
private theorem box27031_6_gram6_right_eq : splitChild? row27031Orientation.signs box27031_6_gram6_run0 0 0 4 7 (-159796477886777) true = box27031_6_gram6_right := by decide +kernel

private def box27031_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram6_left.bind (run row27031Orientation.signs 5 0x5432532152a742a77540))).map Grid.toRows)
private def box27031_6_gram7_run0 : Option (Grid 12) := box27031_6_gram7_run0Rows.map Grid.ofRows
private theorem box27031_6_gram7_run0_eq : (box27031_6_gram6_left.bind (run row27031Orientation.signs 5 0x5432532152a742a77540)) = box27031_6_gram7_run0 := by decide +kernel

private theorem box27031_6_gram7_run : box27031_6_gram6_left.bind (run row27031Orientation.signs 5 0x5432532152a742a77540) = box27031_6_gram7_run0 :=
  box27031_6_gram7_run0_eq

private def box27031_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram7_run0 0 0 0 10 (-182723316141031) false).map Grid.toRows)
private def box27031_6_gram7_left : Option (Grid 12) := box27031_6_gram7_leftRows.map Grid.ofRows
private theorem box27031_6_gram7_left_eq : splitChild? row27031Orientation.signs box27031_6_gram7_run0 0 0 0 10 (-182723316141031) false = box27031_6_gram7_left := by decide +kernel

private def box27031_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram7_run0 0 0 0 10 (-182723316141031) true).map Grid.toRows)
private def box27031_6_gram7_right : Option (Grid 12) := box27031_6_gram7_rightRows.map Grid.ofRows
private theorem box27031_6_gram7_right_eq : splitChild? row27031Orientation.signs box27031_6_gram7_run0 0 0 0 10 (-182723316141031) true = box27031_6_gram7_right := by decide +kernel

private def box27031_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram7_left.bind (run row27031Orientation.signs 1 0xa210))).map Grid.toRows)
private def box27031_6_gram8_run0 : Option (Grid 12) := box27031_6_gram8_run0Rows.map Grid.ofRows
private theorem box27031_6_gram8_run0_eq : (box27031_6_gram7_left.bind (run row27031Orientation.signs 1 0xa210)) = box27031_6_gram8_run0 := by decide +kernel

private theorem box27031_6_gram8_run : box27031_6_gram7_left.bind (run row27031Orientation.signs 1 0xa210) = box27031_6_gram8_run0 :=
  box27031_6_gram8_run0_eq

def box27031_6_gram8 : Tree 12 := .close 1 0xa210
private theorem box27031_6_gram8_checked : box27031_6_gram8.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram8_run (by decide +kernel)

private def box27031_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram7_right.bind (run row27031Orientation.signs 32 0x54315321547075402140213075205410321042a7a253a3525431532150213240214021304210321052a7214332507540542052a742a750a1a2707540a130a410))).map Grid.toRows)
private def box27031_6_gram9_run0 : Option (Grid 12) := box27031_6_gram9_run0Rows.map Grid.ofRows
private theorem box27031_6_gram9_run0_eq : (box27031_6_gram7_right.bind (run row27031Orientation.signs 32 0x54315321547075402140213075205410321042a7a253a3525431532150213240214021304210321052a7214332507540542052a742a750a1a2707540a130a410)) = box27031_6_gram9_run0 := by decide +kernel

private theorem box27031_6_gram9_run : box27031_6_gram7_right.bind (run row27031Orientation.signs 32 0x54315321547075402140213075205410321042a7a253a3525431532150213240214021304210321052a7214332507540542052a742a750a1a2707540a130a410) = box27031_6_gram9_run0 :=
  box27031_6_gram9_run0_eq

def box27031_6_gram9 : Tree 12 := .close 32 0x54315321547075402140213075205410321042a7a253a3525431532150213240214021304210321052a7214332507540542052a742a750a1a2707540a130a410
private theorem box27031_6_gram9_checked : box27031_6_gram9.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram7_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram9_run (by decide +kernel)

def box27031_6_gram7 : Tree 12 := .split 5 0x5432532152a742a77540 0 10 (-182723316141031) box27031_6_gram8 box27031_6_gram9
private theorem box27031_6_gram7_checked : box27031_6_gram7.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram6_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram7_run box27031_6_gram7_left_eq box27031_6_gram7_right_eq box27031_6_gram8_checked box27031_6_gram9_checked

private def box27031_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram6_right.bind (run row27031Orientation.signs 3 0x4321214042a7))).map Grid.toRows)
private def box27031_6_gram10_run0 : Option (Grid 12) := box27031_6_gram10_run0Rows.map Grid.ofRows
private theorem box27031_6_gram10_run0_eq : (box27031_6_gram6_right.bind (run row27031Orientation.signs 3 0x4321214042a7)) = box27031_6_gram10_run0 := by decide +kernel

private theorem box27031_6_gram10_run : box27031_6_gram6_right.bind (run row27031Orientation.signs 3 0x4321214042a7) = box27031_6_gram10_run0 :=
  box27031_6_gram10_run0_eq

def box27031_6_gram10 : Tree 12 := .close 3 0x4321214042a7
private theorem box27031_6_gram10_checked : box27031_6_gram10.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram10_run (by decide +kernel)

def box27031_6_gram6 : Tree 12 := .split 7 0x42312130325052a742a775a0a270 4 7 (-159796477886777) box27031_6_gram7 box27031_6_gram10
private theorem box27031_6_gram6_checked : box27031_6_gram6.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram5_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram6_run box27031_6_gram6_left_eq box27031_6_gram6_right_eq box27031_6_gram7_checked box27031_6_gram10_checked

private def box27031_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram5_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_6_gram11_run0 : Option (Grid 12) := box27031_6_gram11_run0Rows.map Grid.ofRows
private theorem box27031_6_gram11_run0_eq : (box27031_6_gram5_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_6_gram11_run0 := by decide +kernel

private theorem box27031_6_gram11_run : box27031_6_gram5_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_6_gram11_run0 :=
  box27031_6_gram11_run0_eq

private def box27031_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram11_run0 0 0 4 7 (-159796477886777) false).map Grid.toRows)
private def box27031_6_gram11_left : Option (Grid 12) := box27031_6_gram11_leftRows.map Grid.ofRows
private theorem box27031_6_gram11_left_eq : splitChild? row27031Orientation.signs box27031_6_gram11_run0 0 0 4 7 (-159796477886777) false = box27031_6_gram11_left := by decide +kernel

private def box27031_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram11_run0 0 0 4 7 (-159796477886777) true).map Grid.toRows)
private def box27031_6_gram11_right : Option (Grid 12) := box27031_6_gram11_rightRows.map Grid.ofRows
private theorem box27031_6_gram11_right_eq : splitChild? row27031Orientation.signs box27031_6_gram11_run0 0 0 4 7 (-159796477886777) true = box27031_6_gram11_right := by decide +kernel

private def box27031_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram11_left.bind (run row27031Orientation.signs 3 0x917471947140))).map Grid.toRows)
private def box27031_6_gram12_run0 : Option (Grid 12) := box27031_6_gram12_run0Rows.map Grid.ofRows
private theorem box27031_6_gram12_run0_eq : (box27031_6_gram11_left.bind (run row27031Orientation.signs 3 0x917471947140)) = box27031_6_gram12_run0 := by decide +kernel

private theorem box27031_6_gram12_run : box27031_6_gram11_left.bind (run row27031Orientation.signs 3 0x917471947140) = box27031_6_gram12_run0 :=
  box27031_6_gram12_run0_eq

private def box27031_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram12_run0 0 0 0 10 (-182723316141031) false).map Grid.toRows)
private def box27031_6_gram12_left : Option (Grid 12) := box27031_6_gram12_leftRows.map Grid.ofRows
private theorem box27031_6_gram12_left_eq : splitChild? row27031Orientation.signs box27031_6_gram12_run0 0 0 0 10 (-182723316141031) false = box27031_6_gram12_left := by decide +kernel

private def box27031_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram12_run0 0 0 0 10 (-182723316141031) true).map Grid.toRows)
private def box27031_6_gram12_right : Option (Grid 12) := box27031_6_gram12_rightRows.map Grid.ofRows
private theorem box27031_6_gram12_right_eq : splitChild? row27031Orientation.signs box27031_6_gram12_run0 0 0 0 10 (-182723316141031) true = box27031_6_gram12_right := by decide +kernel

private def box27031_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram12_left.bind (run row27031Orientation.signs 1 0xa210))).map Grid.toRows)
private def box27031_6_gram13_run0 : Option (Grid 12) := box27031_6_gram13_run0Rows.map Grid.ofRows
private theorem box27031_6_gram13_run0_eq : (box27031_6_gram12_left.bind (run row27031Orientation.signs 1 0xa210)) = box27031_6_gram13_run0 := by decide +kernel

private theorem box27031_6_gram13_run : box27031_6_gram12_left.bind (run row27031Orientation.signs 1 0xa210) = box27031_6_gram13_run0 :=
  box27031_6_gram13_run0_eq

def box27031_6_gram13 : Tree 12 := .close 1 0xa210
private theorem box27031_6_gram13_checked : box27031_6_gram13.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram12_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram13_run (by decide +kernel)

private def box27031_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram12_right.bind (run row27031Orientation.signs 4 0x50a1a130a410a310))).map Grid.toRows)
private def box27031_6_gram14_run0 : Option (Grid 12) := box27031_6_gram14_run0Rows.map Grid.ofRows
private theorem box27031_6_gram14_run0_eq : (box27031_6_gram12_right.bind (run row27031Orientation.signs 4 0x50a1a130a410a310)) = box27031_6_gram14_run0 := by decide +kernel

private theorem box27031_6_gram14_run : box27031_6_gram12_right.bind (run row27031Orientation.signs 4 0x50a1a130a410a310) = box27031_6_gram14_run0 :=
  box27031_6_gram14_run0_eq

private def box27031_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram14_run0 0 0 0 7 (89930292986377) false).map Grid.toRows)
private def box27031_6_gram14_left : Option (Grid 12) := box27031_6_gram14_leftRows.map Grid.ofRows
private theorem box27031_6_gram14_left_eq : splitChild? row27031Orientation.signs box27031_6_gram14_run0 0 0 0 7 (89930292986377) false = box27031_6_gram14_left := by decide +kernel

private def box27031_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram14_run0 0 0 0 7 (89930292986377) true).map Grid.toRows)
private def box27031_6_gram14_right : Option (Grid 12) := box27031_6_gram14_rightRows.map Grid.ofRows
private theorem box27031_6_gram14_right_eq : splitChild? row27031Orientation.signs box27031_6_gram14_run0 0 0 0 7 (89930292986377) true = box27031_6_gram14_right := by decide +kernel

private def box27031_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram14_left.bind (run row27031Orientation.signs 23 0x5094907490439072934295329541934142313250213092a752a742a791a771a4a941504175a054a032a0a470a270))).map Grid.toRows)
private def box27031_6_gram15_run0 : Option (Grid 12) := box27031_6_gram15_run0Rows.map Grid.ofRows
private theorem box27031_6_gram15_run0_eq : (box27031_6_gram14_left.bind (run row27031Orientation.signs 23 0x5094907490439072934295329541934142313250213092a752a742a791a771a4a941504175a054a032a0a470a270)) = box27031_6_gram15_run0 := by decide +kernel

private theorem box27031_6_gram15_run : box27031_6_gram14_left.bind (run row27031Orientation.signs 23 0x5094907490439072934295329541934142313250213092a752a742a791a771a4a941504175a054a032a0a470a270) = box27031_6_gram15_run0 :=
  box27031_6_gram15_run0_eq

def box27031_6_gram15 : Tree 12 := .close 23 0x5094907490439072934295329541934142313250213092a752a742a791a771a4a941504175a054a032a0a470a270
private theorem box27031_6_gram15_checked : box27031_6_gram15.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram14_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram15_run (by decide +kernel)

private def box27031_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram14_right.bind (run row27031Orientation.signs 17 0x423121503240213050a1423173a032a0a430a1302130a32042a732a0a370a2707320))).map Grid.toRows)
private def box27031_6_gram16_run0 : Option (Grid 12) := box27031_6_gram16_run0Rows.map Grid.ofRows
private theorem box27031_6_gram16_run0_eq : (box27031_6_gram14_right.bind (run row27031Orientation.signs 17 0x423121503240213050a1423173a032a0a430a1302130a32042a732a0a370a2707320)) = box27031_6_gram16_run0 := by decide +kernel

private theorem box27031_6_gram16_run : box27031_6_gram14_right.bind (run row27031Orientation.signs 17 0x423121503240213050a1423173a032a0a430a1302130a32042a732a0a370a2707320) = box27031_6_gram16_run0 :=
  box27031_6_gram16_run0_eq

private def box27031_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram16_run0 0 0 4 7 (-183085206186910) false).map Grid.toRows)
private def box27031_6_gram16_left : Option (Grid 12) := box27031_6_gram16_leftRows.map Grid.ofRows
private theorem box27031_6_gram16_left_eq : splitChild? row27031Orientation.signs box27031_6_gram16_run0 0 0 4 7 (-183085206186910) false = box27031_6_gram16_left := by decide +kernel

private def box27031_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram16_run0 0 0 4 7 (-183085206186910) true).map Grid.toRows)
private def box27031_6_gram16_right : Option (Grid 12) := box27031_6_gram16_rightRows.map Grid.ofRows
private theorem box27031_6_gram16_right_eq : splitChild? row27031Orientation.signs box27031_6_gram16_run0 0 0 4 7 (-183085206186910) true = box27031_6_gram16_right := by decide +kernel

private def box27031_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram16_left.bind (run row27031Orientation.signs 24 0x905390439372907292a1a9719571a94195419341734132407140213042a791a7a4977194a97491744231324071402130))).map Grid.toRows)
private def box27031_6_gram17_run0 : Option (Grid 12) := box27031_6_gram17_run0Rows.map Grid.ofRows
private theorem box27031_6_gram17_run0_eq : (box27031_6_gram16_left.bind (run row27031Orientation.signs 24 0x905390439372907292a1a9719571a94195419341734132407140213042a791a7a4977194a97491744231324071402130)) = box27031_6_gram17_run0 := by decide +kernel

private theorem box27031_6_gram17_run : box27031_6_gram16_left.bind (run row27031Orientation.signs 24 0x905390439372907292a1a9719571a94195419341734132407140213042a791a7a4977194a97491744231324071402130) = box27031_6_gram17_run0 :=
  box27031_6_gram17_run0_eq

def box27031_6_gram17 : Tree 12 := .close 24 0x905390439372907292a1a9719571a94195419341734132407140213042a791a7a4977194a97491744231324071402130
private theorem box27031_6_gram17_checked : box27031_6_gram17.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram16_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram17_run (by decide +kernel)

private def box27031_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram16_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_6_gram18_run0 : Option (Grid 12) := box27031_6_gram18_run0Rows.map Grid.ofRows
private theorem box27031_6_gram18_run0_eq : (box27031_6_gram16_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_6_gram18_run0 := by decide +kernel

private theorem box27031_6_gram18_run : box27031_6_gram16_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_6_gram18_run0 :=
  box27031_6_gram18_run0_eq

def box27031_6_gram18 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_6_gram18_checked : box27031_6_gram18.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram16_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram18_run (by decide +kernel)

def box27031_6_gram16 : Tree 12 := .split 17 0x423121503240213050a1423173a032a0a430a1302130a32042a732a0a370a2707320 4 7 (-183085206186910) box27031_6_gram17 box27031_6_gram18
private theorem box27031_6_gram16_checked : box27031_6_gram16.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram14_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram16_run box27031_6_gram16_left_eq box27031_6_gram16_right_eq box27031_6_gram17_checked box27031_6_gram18_checked

def box27031_6_gram14 : Tree 12 := .split 4 0x50a1a130a410a310 0 7 (89930292986377) box27031_6_gram15 box27031_6_gram16
private theorem box27031_6_gram14_checked : box27031_6_gram14.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram12_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram14_run box27031_6_gram14_left_eq box27031_6_gram14_right_eq box27031_6_gram15_checked box27031_6_gram16_checked

def box27031_6_gram12 : Tree 12 := .split 3 0x917471947140 0 10 (-182723316141031) box27031_6_gram13 box27031_6_gram14
private theorem box27031_6_gram12_checked : box27031_6_gram12.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram11_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram12_run box27031_6_gram12_left_eq box27031_6_gram12_right_eq box27031_6_gram13_checked box27031_6_gram14_checked

private def box27031_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram11_right.bind (run row27031Orientation.signs 10 0x427074207042423121304251325052a742a77540))).map Grid.toRows)
private def box27031_6_gram19_run0 : Option (Grid 12) := box27031_6_gram19_run0Rows.map Grid.ofRows
private theorem box27031_6_gram19_run0_eq : (box27031_6_gram11_right.bind (run row27031Orientation.signs 10 0x427074207042423121304251325052a742a77540)) = box27031_6_gram19_run0 := by decide +kernel

private theorem box27031_6_gram19_run : box27031_6_gram11_right.bind (run row27031Orientation.signs 10 0x427074207042423121304251325052a742a77540) = box27031_6_gram19_run0 :=
  box27031_6_gram19_run0_eq

def box27031_6_gram19 : Tree 12 := .close 10 0x427074207042423121304251325052a742a77540
private theorem box27031_6_gram19_checked : box27031_6_gram19.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram11_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram19_run (by decide +kernel)

def box27031_6_gram11 : Tree 12 := .split 1 0xa270 4 7 (-159796477886777) box27031_6_gram12 box27031_6_gram19
private theorem box27031_6_gram11_checked : box27031_6_gram11.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram5_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram11_run box27031_6_gram11_left_eq box27031_6_gram11_right_eq box27031_6_gram12_checked box27031_6_gram19_checked

def box27031_6_gram5 : Tree 12 := .split 6 0x75a0541050a1a130a320a410 0 7 (66641564686244) box27031_6_gram6 box27031_6_gram11
private theorem box27031_6_gram5_checked : box27031_6_gram5.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram5_run box27031_6_gram5_left_eq box27031_6_gram5_right_eq box27031_6_gram6_checked box27031_6_gram11_checked

private theorem box27031_6_gram20_run : box27031_6_gram4_right.bind (run row27031Orientation.signs 0 0x0) = box27031_6_gram4_right :=
  run_from_zero row27031Orientation.signs 0 box27031_6_gram4_right

private def box27031_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram4_right 0 0 0 7 (66641564686244) false).map Grid.toRows)
private def box27031_6_gram20_left : Option (Grid 12) := box27031_6_gram20_leftRows.map Grid.ofRows
private theorem box27031_6_gram20_left_eq : splitChild? row27031Orientation.signs box27031_6_gram4_right 0 0 0 7 (66641564686244) false = box27031_6_gram20_left := by decide +kernel

private def box27031_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram4_right 0 0 0 7 (66641564686244) true).map Grid.toRows)
private def box27031_6_gram20_right : Option (Grid 12) := box27031_6_gram20_rightRows.map Grid.ofRows
private theorem box27031_6_gram20_right_eq : splitChild? row27031Orientation.signs box27031_6_gram4_right 0 0 0 7 (66641564686244) true = box27031_6_gram20_right := by decide +kernel

private theorem box27031_6_gram21_run : box27031_6_gram20_left.bind (run row27031Orientation.signs 0 0x0) = box27031_6_gram20_left :=
  run_from_zero row27031Orientation.signs 0 box27031_6_gram20_left

private def box27031_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram20_left 0 0 4 7 (-159796477886777) false).map Grid.toRows)
private def box27031_6_gram21_left : Option (Grid 12) := box27031_6_gram21_leftRows.map Grid.ofRows
private theorem box27031_6_gram21_left_eq : splitChild? row27031Orientation.signs box27031_6_gram20_left 0 0 4 7 (-159796477886777) false = box27031_6_gram21_left := by decide +kernel

private def box27031_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram20_left 0 0 4 7 (-159796477886777) true).map Grid.toRows)
private def box27031_6_gram21_right : Option (Grid 12) := box27031_6_gram21_rightRows.map Grid.ofRows
private theorem box27031_6_gram21_right_eq : splitChild? row27031Orientation.signs box27031_6_gram20_left 0 0 4 7 (-159796477886777) true = box27031_6_gram21_right := by decide +kernel

private def box27031_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram21_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_6_gram22_run0 : Option (Grid 12) := box27031_6_gram22_run0Rows.map Grid.ofRows
private theorem box27031_6_gram22_run0_eq : (box27031_6_gram21_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_6_gram22_run0 := by decide +kernel

private theorem box27031_6_gram22_run : box27031_6_gram21_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_6_gram22_run0 :=
  box27031_6_gram22_run0_eq

private def box27031_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram22_run0 0 0 0 10 (-135422079449007) false).map Grid.toRows)
private def box27031_6_gram22_left : Option (Grid 12) := box27031_6_gram22_leftRows.map Grid.ofRows
private theorem box27031_6_gram22_left_eq : splitChild? row27031Orientation.signs box27031_6_gram22_run0 0 0 0 10 (-135422079449007) false = box27031_6_gram22_left := by decide +kernel

private def box27031_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram22_run0 0 0 0 10 (-135422079449007) true).map Grid.toRows)
private def box27031_6_gram22_right : Option (Grid 12) := box27031_6_gram22_rightRows.map Grid.ofRows
private theorem box27031_6_gram22_right_eq : splitChild? row27031Orientation.signs box27031_6_gram22_run0 0 0 0 10 (-135422079449007) true = box27031_6_gram22_right := by decide +kernel

private def box27031_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram22_left.bind (run row27031Orientation.signs 2 0x50a7a130))).map Grid.toRows)
private def box27031_6_gram23_run0 : Option (Grid 12) := box27031_6_gram23_run0Rows.map Grid.ofRows
private theorem box27031_6_gram23_run0_eq : (box27031_6_gram22_left.bind (run row27031Orientation.signs 2 0x50a7a130)) = box27031_6_gram23_run0 := by decide +kernel

private theorem box27031_6_gram23_run : box27031_6_gram22_left.bind (run row27031Orientation.signs 2 0x50a7a130) = box27031_6_gram23_run0 :=
  box27031_6_gram23_run0_eq

private def box27031_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram23_run0 0 0 0 7 (43352836386111) false).map Grid.toRows)
private def box27031_6_gram23_left : Option (Grid 12) := box27031_6_gram23_leftRows.map Grid.ofRows
private theorem box27031_6_gram23_left_eq : splitChild? row27031Orientation.signs box27031_6_gram23_run0 0 0 0 7 (43352836386111) false = box27031_6_gram23_left := by decide +kernel

private def box27031_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram23_run0 0 0 0 7 (43352836386111) true).map Grid.toRows)
private def box27031_6_gram23_right : Option (Grid 12) := box27031_6_gram23_rightRows.map Grid.ofRows
private theorem box27031_6_gram23_right_eq : splitChild? row27031Orientation.signs box27031_6_gram23_run0 0 0 0 7 (43352836386111) true = box27031_6_gram23_right := by decide +kernel

private def box27031_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram23_left.bind (run row27031Orientation.signs 16 0x20a550727540541050a7507275407520541050a775407520541050a775a0a270))).map Grid.toRows)
private def box27031_6_gram24_run0 : Option (Grid 12) := box27031_6_gram24_run0Rows.map Grid.ofRows
private theorem box27031_6_gram24_run0_eq : (box27031_6_gram23_left.bind (run row27031Orientation.signs 16 0x20a550727540541050a7507275407520541050a775407520541050a775a0a270)) = box27031_6_gram24_run0 := by decide +kernel

private theorem box27031_6_gram24_run : box27031_6_gram23_left.bind (run row27031Orientation.signs 16 0x20a550727540541050a7507275407520541050a775407520541050a775a0a270) = box27031_6_gram24_run0 :=
  box27031_6_gram24_run0_eq

def box27031_6_gram24 : Tree 12 := .close 16 0x20a550727540541050a7507275407520541050a775407520541050a775a0a270
private theorem box27031_6_gram24_checked : box27031_6_gram24.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram23_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram24_run (by decide +kernel)

private theorem box27031_6_gram25_run : box27031_6_gram23_right.bind (run row27031Orientation.signs 0 0x0) = box27031_6_gram23_right :=
  run_from_zero row27031Orientation.signs 0 box27031_6_gram23_right

private def box27031_6_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram23_right 0 0 4 7 (-183085206186910) false).map Grid.toRows)
private def box27031_6_gram25_left : Option (Grid 12) := box27031_6_gram25_leftRows.map Grid.ofRows
private theorem box27031_6_gram25_left_eq : splitChild? row27031Orientation.signs box27031_6_gram23_right 0 0 4 7 (-183085206186910) false = box27031_6_gram25_left := by decide +kernel

private def box27031_6_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram23_right 0 0 4 7 (-183085206186910) true).map Grid.toRows)
private def box27031_6_gram25_right : Option (Grid 12) := box27031_6_gram25_rightRows.map Grid.ofRows
private theorem box27031_6_gram25_right_eq : splitChild? row27031Orientation.signs box27031_6_gram23_right 0 0 4 7 (-183085206186910) true = box27031_6_gram25_right := by decide +kernel

private def box27031_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram25_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194))).map Grid.toRows)
private def box27031_6_gram26_run0 : Option (Grid 12) := box27031_6_gram26_run0Rows.map Grid.ofRows
private theorem box27031_6_gram26_run0_eq : (box27031_6_gram25_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194)) = box27031_6_gram26_run0 := by decide +kernel

private theorem box27031_6_gram26_run : box27031_6_gram25_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194) = box27031_6_gram26_run0 :=
  box27031_6_gram26_run0_eq

def box27031_6_gram26 : Tree 12 := .close 5 0xa471a4707140a4977194
private theorem box27031_6_gram26_checked : box27031_6_gram26.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram25_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram26_run (by decide +kernel)

private def box27031_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram25_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_6_gram27_run0 : Option (Grid 12) := box27031_6_gram27_run0Rows.map Grid.ofRows
private theorem box27031_6_gram27_run0_eq : (box27031_6_gram25_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_6_gram27_run0 := by decide +kernel

private theorem box27031_6_gram27_run : box27031_6_gram25_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_6_gram27_run0 :=
  box27031_6_gram27_run0_eq

def box27031_6_gram27 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_6_gram27_checked : box27031_6_gram27.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram25_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram27_run (by decide +kernel)

def box27031_6_gram25 : Tree 12 := .split 0 0x0 4 7 (-183085206186910) box27031_6_gram26 box27031_6_gram27
private theorem box27031_6_gram25_checked : box27031_6_gram25.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram23_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram25_run box27031_6_gram25_left_eq box27031_6_gram25_right_eq box27031_6_gram26_checked box27031_6_gram27_checked

def box27031_6_gram23 : Tree 12 := .split 2 0x50a7a130 0 7 (43352836386111) box27031_6_gram24 box27031_6_gram25
private theorem box27031_6_gram23_checked : box27031_6_gram23.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram22_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram23_run box27031_6_gram23_left_eq box27031_6_gram23_right_eq box27031_6_gram24_checked box27031_6_gram25_checked

private def box27031_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram22_right.bind (run row27031Orientation.signs 1 0xa130))).map Grid.toRows)
private def box27031_6_gram28_run0 : Option (Grid 12) := box27031_6_gram28_run0Rows.map Grid.ofRows
private theorem box27031_6_gram28_run0_eq : (box27031_6_gram22_right.bind (run row27031Orientation.signs 1 0xa130)) = box27031_6_gram28_run0 := by decide +kernel

private theorem box27031_6_gram28_run : box27031_6_gram22_right.bind (run row27031Orientation.signs 1 0xa130) = box27031_6_gram28_run0 :=
  box27031_6_gram28_run0_eq

private def box27031_6_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram28_run0 0 0 0 7 (43352836386111) false).map Grid.toRows)
private def box27031_6_gram28_left : Option (Grid 12) := box27031_6_gram28_leftRows.map Grid.ofRows
private theorem box27031_6_gram28_left_eq : splitChild? row27031Orientation.signs box27031_6_gram28_run0 0 0 0 7 (43352836386111) false = box27031_6_gram28_left := by decide +kernel

private def box27031_6_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram28_run0 0 0 0 7 (43352836386111) true).map Grid.toRows)
private def box27031_6_gram28_right : Option (Grid 12) := box27031_6_gram28_rightRows.map Grid.ofRows
private theorem box27031_6_gram28_right_eq : splitChild? row27031Orientation.signs box27031_6_gram28_run0 0 0 0 7 (43352836386111) true = box27031_6_gram28_right := by decide +kernel

private def box27031_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram28_left.bind (run row27031Orientation.signs 3 0x907292a7a270))).map Grid.toRows)
private def box27031_6_gram29_run0 : Option (Grid 12) := box27031_6_gram29_run0Rows.map Grid.ofRows
private theorem box27031_6_gram29_run0_eq : (box27031_6_gram28_left.bind (run row27031Orientation.signs 3 0x907292a7a270)) = box27031_6_gram29_run0 := by decide +kernel

private theorem box27031_6_gram29_run : box27031_6_gram28_left.bind (run row27031Orientation.signs 3 0x907292a7a270) = box27031_6_gram29_run0 :=
  box27031_6_gram29_run0_eq

private def box27031_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram29_run0 0 0 4 7 (-183085206186910) false).map Grid.toRows)
private def box27031_6_gram29_left : Option (Grid 12) := box27031_6_gram29_leftRows.map Grid.ofRows
private theorem box27031_6_gram29_left_eq : splitChild? row27031Orientation.signs box27031_6_gram29_run0 0 0 4 7 (-183085206186910) false = box27031_6_gram29_left := by decide +kernel

private def box27031_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram29_run0 0 0 4 7 (-183085206186910) true).map Grid.toRows)
private def box27031_6_gram29_right : Option (Grid 12) := box27031_6_gram29_rightRows.map Grid.ofRows
private theorem box27031_6_gram29_right_eq : splitChild? row27031Orientation.signs box27031_6_gram29_run0 0 0 4 7 (-183085206186910) true = box27031_6_gram29_right := by decide +kernel

private def box27031_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram29_left.bind (run row27031Orientation.signs 7 0x9031917093407140719491749074))).map Grid.toRows)
private def box27031_6_gram30_run0 : Option (Grid 12) := box27031_6_gram30_run0Rows.map Grid.ofRows
private theorem box27031_6_gram30_run0_eq : (box27031_6_gram29_left.bind (run row27031Orientation.signs 7 0x9031917093407140719491749074)) = box27031_6_gram30_run0 := by decide +kernel

private theorem box27031_6_gram30_run : box27031_6_gram29_left.bind (run row27031Orientation.signs 7 0x9031917093407140719491749074) = box27031_6_gram30_run0 :=
  box27031_6_gram30_run0_eq

def box27031_6_gram30 : Tree 12 := .close 7 0x9031917093407140719491749074
private theorem box27031_6_gram30_checked : box27031_6_gram30.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram29_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram30_run (by decide +kernel)

private def box27031_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram29_right.bind (run row27031Orientation.signs 2 0xa174a470))).map Grid.toRows)
private def box27031_6_gram31_run0 : Option (Grid 12) := box27031_6_gram31_run0Rows.map Grid.ofRows
private theorem box27031_6_gram31_run0_eq : (box27031_6_gram29_right.bind (run row27031Orientation.signs 2 0xa174a470)) = box27031_6_gram31_run0 := by decide +kernel

private theorem box27031_6_gram31_run : box27031_6_gram29_right.bind (run row27031Orientation.signs 2 0xa174a470) = box27031_6_gram31_run0 :=
  box27031_6_gram31_run0_eq

def box27031_6_gram31 : Tree 12 := .close 2 0xa174a470
private theorem box27031_6_gram31_checked : box27031_6_gram31.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram29_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram31_run (by decide +kernel)

def box27031_6_gram29 : Tree 12 := .split 3 0x907292a7a270 4 7 (-183085206186910) box27031_6_gram30 box27031_6_gram31
private theorem box27031_6_gram29_checked : box27031_6_gram29.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram28_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram29_run box27031_6_gram29_left_eq box27031_6_gram29_right_eq box27031_6_gram30_checked box27031_6_gram31_checked

private theorem box27031_6_gram32_run : box27031_6_gram28_right.bind (run row27031Orientation.signs 0 0x0) = box27031_6_gram28_right :=
  run_from_zero row27031Orientation.signs 0 box27031_6_gram28_right

private def box27031_6_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram28_right 0 0 4 7 (-183085206186910) false).map Grid.toRows)
private def box27031_6_gram32_left : Option (Grid 12) := box27031_6_gram32_leftRows.map Grid.ofRows
private theorem box27031_6_gram32_left_eq : splitChild? row27031Orientation.signs box27031_6_gram28_right 0 0 4 7 (-183085206186910) false = box27031_6_gram32_left := by decide +kernel

private def box27031_6_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram28_right 0 0 4 7 (-183085206186910) true).map Grid.toRows)
private def box27031_6_gram32_right : Option (Grid 12) := box27031_6_gram32_rightRows.map Grid.ofRows
private theorem box27031_6_gram32_right_eq : splitChild? row27031Orientation.signs box27031_6_gram28_right 0 0 4 7 (-183085206186910) true = box27031_6_gram32_right := by decide +kernel

private def box27031_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram32_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194))).map Grid.toRows)
private def box27031_6_gram33_run0 : Option (Grid 12) := box27031_6_gram33_run0Rows.map Grid.ofRows
private theorem box27031_6_gram33_run0_eq : (box27031_6_gram32_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194)) = box27031_6_gram33_run0 := by decide +kernel

private theorem box27031_6_gram33_run : box27031_6_gram32_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194) = box27031_6_gram33_run0 :=
  box27031_6_gram33_run0_eq

def box27031_6_gram33 : Tree 12 := .close 5 0xa471a4707140a4977194
private theorem box27031_6_gram33_checked : box27031_6_gram33.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram32_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram33_run (by decide +kernel)

private def box27031_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram32_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_6_gram34_run0 : Option (Grid 12) := box27031_6_gram34_run0Rows.map Grid.ofRows
private theorem box27031_6_gram34_run0_eq : (box27031_6_gram32_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_6_gram34_run0 := by decide +kernel

private theorem box27031_6_gram34_run : box27031_6_gram32_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_6_gram34_run0 :=
  box27031_6_gram34_run0_eq

def box27031_6_gram34 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_6_gram34_checked : box27031_6_gram34.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram32_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram34_run (by decide +kernel)

def box27031_6_gram32 : Tree 12 := .split 0 0x0 4 7 (-183085206186910) box27031_6_gram33 box27031_6_gram34
private theorem box27031_6_gram32_checked : box27031_6_gram32.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram28_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram32_run box27031_6_gram32_left_eq box27031_6_gram32_right_eq box27031_6_gram33_checked box27031_6_gram34_checked

def box27031_6_gram28 : Tree 12 := .split 1 0xa130 0 7 (43352836386111) box27031_6_gram29 box27031_6_gram32
private theorem box27031_6_gram28_checked : box27031_6_gram28.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram22_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram28_run box27031_6_gram28_left_eq box27031_6_gram28_right_eq box27031_6_gram29_checked box27031_6_gram32_checked

def box27031_6_gram22 : Tree 12 := .split 2 0xa4977194 0 10 (-135422079449007) box27031_6_gram23 box27031_6_gram28
private theorem box27031_6_gram22_checked : box27031_6_gram22.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram21_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram22_run box27031_6_gram22_left_eq box27031_6_gram22_right_eq box27031_6_gram23_checked box27031_6_gram28_checked

private def box27031_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram21_right.bind (run row27031Orientation.signs 1 0x4270))).map Grid.toRows)
private def box27031_6_gram35_run0 : Option (Grid 12) := box27031_6_gram35_run0Rows.map Grid.ofRows
private theorem box27031_6_gram35_run0_eq : (box27031_6_gram21_right.bind (run row27031Orientation.signs 1 0x4270)) = box27031_6_gram35_run0 := by decide +kernel

private theorem box27031_6_gram35_run : box27031_6_gram21_right.bind (run row27031Orientation.signs 1 0x4270) = box27031_6_gram35_run0 :=
  box27031_6_gram35_run0_eq

private def box27031_6_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram35_run0 0 0 0 10 (-135422079449007) false).map Grid.toRows)
private def box27031_6_gram35_left : Option (Grid 12) := box27031_6_gram35_leftRows.map Grid.ofRows
private theorem box27031_6_gram35_left_eq : splitChild? row27031Orientation.signs box27031_6_gram35_run0 0 0 0 10 (-135422079449007) false = box27031_6_gram35_left := by decide +kernel

private def box27031_6_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram35_run0 0 0 0 10 (-135422079449007) true).map Grid.toRows)
private def box27031_6_gram35_right : Option (Grid 12) := box27031_6_gram35_rightRows.map Grid.ofRows
private theorem box27031_6_gram35_right_eq : splitChild? row27031Orientation.signs box27031_6_gram35_run0 0 0 0 10 (-135422079449007) true = box27031_6_gram35_right := by decide +kernel

private def box27031_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram35_left.bind (run row27031Orientation.signs 13 0x2140213042102143423132a0a340213042a732a0a470a270a410))).map Grid.toRows)
private def box27031_6_gram36_run0 : Option (Grid 12) := box27031_6_gram36_run0Rows.map Grid.ofRows
private theorem box27031_6_gram36_run0_eq : (box27031_6_gram35_left.bind (run row27031Orientation.signs 13 0x2140213042102143423132a0a340213042a732a0a470a270a410)) = box27031_6_gram36_run0 := by decide +kernel

private theorem box27031_6_gram36_run : box27031_6_gram35_left.bind (run row27031Orientation.signs 13 0x2140213042102143423132a0a340213042a732a0a470a270a410) = box27031_6_gram36_run0 :=
  box27031_6_gram36_run0_eq

def box27031_6_gram36 : Tree 12 := .close 13 0x2140213042102143423132a0a340213042a732a0a470a270a410
private theorem box27031_6_gram36_checked : box27031_6_gram36.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram35_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram36_run (by decide +kernel)

private def box27031_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram35_right.bind (run row27031Orientation.signs 7 0x80a787a080a787a0a130a410a310))).map Grid.toRows)
private def box27031_6_gram37_run0 : Option (Grid 12) := box27031_6_gram37_run0Rows.map Grid.ofRows
private theorem box27031_6_gram37_run0_eq : (box27031_6_gram35_right.bind (run row27031Orientation.signs 7 0x80a787a080a787a0a130a410a310)) = box27031_6_gram37_run0 := by decide +kernel

private theorem box27031_6_gram37_run : box27031_6_gram35_right.bind (run row27031Orientation.signs 7 0x80a787a080a787a0a130a410a310) = box27031_6_gram37_run0 :=
  box27031_6_gram37_run0_eq

private def box27031_6_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram37_run0 0 0 0 7 (43352836386111) false).map Grid.toRows)
private def box27031_6_gram37_left : Option (Grid 12) := box27031_6_gram37_leftRows.map Grid.ofRows
private theorem box27031_6_gram37_left_eq : splitChild? row27031Orientation.signs box27031_6_gram37_run0 0 0 0 7 (43352836386111) false = box27031_6_gram37_left := by decide +kernel

private def box27031_6_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram37_run0 0 0 0 7 (43352836386111) true).map Grid.toRows)
private def box27031_6_gram37_right : Option (Grid 12) := box27031_6_gram37_rightRows.map Grid.ofRows
private theorem box27031_6_gram37_right_eq : splitChild? row27031Orientation.signs box27031_6_gram37_run0 0 0 0 7 (43352836386111) true = box27031_6_gram37_right := by decide +kernel

private def box27031_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram37_left.bind (run row27031Orientation.signs 12 0x8740843080a78043804187a08470804187a0847080a787a0))).map Grid.toRows)
private def box27031_6_gram38_run0 : Option (Grid 12) := box27031_6_gram38_run0Rows.map Grid.ofRows
private theorem box27031_6_gram38_run0_eq : (box27031_6_gram37_left.bind (run row27031Orientation.signs 12 0x8740843080a78043804187a08470804187a0847080a787a0)) = box27031_6_gram38_run0 := by decide +kernel

private theorem box27031_6_gram38_run : box27031_6_gram37_left.bind (run row27031Orientation.signs 12 0x8740843080a78043804187a08470804187a0847080a787a0) = box27031_6_gram38_run0 :=
  box27031_6_gram38_run0_eq

def box27031_6_gram38 : Tree 12 := .close 12 0x8740843080a78043804187a08470804187a0847080a787a0
private theorem box27031_6_gram38_checked : box27031_6_gram38.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram37_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram38_run (by decide +kernel)

private def box27031_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram37_right.bind (run row27031Orientation.signs 26 0x743074207320731042a771a4a184708480748043423187a084a073a032a0a4708470a3402130a42042a780a787a032a0a2707140))).map Grid.toRows)
private def box27031_6_gram39_run0 : Option (Grid 12) := box27031_6_gram39_run0Rows.map Grid.ofRows
private theorem box27031_6_gram39_run0_eq : (box27031_6_gram37_right.bind (run row27031Orientation.signs 26 0x743074207320731042a771a4a184708480748043423187a084a073a032a0a4708470a3402130a42042a780a787a032a0a2707140)) = box27031_6_gram39_run0 := by decide +kernel

private theorem box27031_6_gram39_run : box27031_6_gram37_right.bind (run row27031Orientation.signs 26 0x743074207320731042a771a4a184708480748043423187a084a073a032a0a4708470a3402130a42042a780a787a032a0a2707140) = box27031_6_gram39_run0 :=
  box27031_6_gram39_run0_eq

def box27031_6_gram39 : Tree 12 := .close 26 0x743074207320731042a771a4a184708480748043423187a084a073a032a0a4708470a3402130a42042a780a787a032a0a2707140
private theorem box27031_6_gram39_checked : box27031_6_gram39.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram37_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram39_run (by decide +kernel)

def box27031_6_gram37 : Tree 12 := .split 7 0x80a787a080a787a0a130a410a310 0 7 (43352836386111) box27031_6_gram38 box27031_6_gram39
private theorem box27031_6_gram37_checked : box27031_6_gram37.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram35_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram37_run box27031_6_gram37_left_eq box27031_6_gram37_right_eq box27031_6_gram38_checked box27031_6_gram39_checked

def box27031_6_gram35 : Tree 12 := .split 1 0x4270 0 10 (-135422079449007) box27031_6_gram36 box27031_6_gram37
private theorem box27031_6_gram35_checked : box27031_6_gram35.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram21_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram35_run box27031_6_gram35_left_eq box27031_6_gram35_right_eq box27031_6_gram36_checked box27031_6_gram37_checked

def box27031_6_gram21 : Tree 12 := .split 0 0x0 4 7 (-159796477886777) box27031_6_gram22 box27031_6_gram35
private theorem box27031_6_gram21_checked : box27031_6_gram21.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram20_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram21_run box27031_6_gram21_left_eq box27031_6_gram21_right_eq box27031_6_gram22_checked box27031_6_gram35_checked

private theorem box27031_6_gram40_run : box27031_6_gram20_right.bind (run row27031Orientation.signs 0 0x0) = box27031_6_gram20_right :=
  run_from_zero row27031Orientation.signs 0 box27031_6_gram20_right

private def box27031_6_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram20_right 0 0 4 7 (-159796477886777) false).map Grid.toRows)
private def box27031_6_gram40_left : Option (Grid 12) := box27031_6_gram40_leftRows.map Grid.ofRows
private theorem box27031_6_gram40_left_eq : splitChild? row27031Orientation.signs box27031_6_gram20_right 0 0 4 7 (-159796477886777) false = box27031_6_gram40_left := by decide +kernel

private def box27031_6_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram20_right 0 0 4 7 (-159796477886777) true).map Grid.toRows)
private def box27031_6_gram40_right : Option (Grid 12) := box27031_6_gram40_rightRows.map Grid.ofRows
private theorem box27031_6_gram40_right_eq : splitChild? row27031Orientation.signs box27031_6_gram20_right 0 0 4 7 (-159796477886777) true = box27031_6_gram40_right := by decide +kernel

private def box27031_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram40_left.bind (run row27031Orientation.signs 3 0xa49742977194))).map Grid.toRows)
private def box27031_6_gram41_run0 : Option (Grid 12) := box27031_6_gram41_run0Rows.map Grid.ofRows
private theorem box27031_6_gram41_run0_eq : (box27031_6_gram40_left.bind (run row27031Orientation.signs 3 0xa49742977194)) = box27031_6_gram41_run0 := by decide +kernel

private theorem box27031_6_gram41_run : box27031_6_gram40_left.bind (run row27031Orientation.signs 3 0xa49742977194) = box27031_6_gram41_run0 :=
  box27031_6_gram41_run0_eq

private def box27031_6_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram41_run0 0 0 0 10 (-135422079449007) false).map Grid.toRows)
private def box27031_6_gram41_left : Option (Grid 12) := box27031_6_gram41_leftRows.map Grid.ofRows
private theorem box27031_6_gram41_left_eq : splitChild? row27031Orientation.signs box27031_6_gram41_run0 0 0 0 10 (-135422079449007) false = box27031_6_gram41_left := by decide +kernel

private def box27031_6_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram41_run0 0 0 0 10 (-135422079449007) true).map Grid.toRows)
private def box27031_6_gram41_right : Option (Grid 12) := box27031_6_gram41_rightRows.map Grid.ofRows
private theorem box27031_6_gram41_right_eq : splitChild? row27031Orientation.signs box27031_6_gram41_run0 0 0 0 10 (-135422079449007) true = box27031_6_gram41_right := by decide +kernel

private def box27031_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram41_left.bind (run row27031Orientation.signs 1 0xa340))).map Grid.toRows)
private def box27031_6_gram42_run0 : Option (Grid 12) := box27031_6_gram42_run0Rows.map Grid.ofRows
private theorem box27031_6_gram42_run0_eq : (box27031_6_gram41_left.bind (run row27031Orientation.signs 1 0xa340)) = box27031_6_gram42_run0 := by decide +kernel

private theorem box27031_6_gram42_run : box27031_6_gram41_left.bind (run row27031Orientation.signs 1 0xa340) = box27031_6_gram42_run0 :=
  box27031_6_gram42_run0_eq

private def box27031_6_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram42_run0 0 0 0 7 (89930292986377) false).map Grid.toRows)
private def box27031_6_gram42_left : Option (Grid 12) := box27031_6_gram42_leftRows.map Grid.ofRows
private theorem box27031_6_gram42_left_eq : splitChild? row27031Orientation.signs box27031_6_gram42_run0 0 0 0 7 (89930292986377) false = box27031_6_gram42_left := by decide +kernel

private def box27031_6_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram42_run0 0 0 0 7 (89930292986377) true).map Grid.toRows)
private def box27031_6_gram42_right : Option (Grid 12) := box27031_6_gram42_rightRows.map Grid.ofRows
private theorem box27031_6_gram42_right_eq : splitChild? row27031Orientation.signs box27031_6_gram42_run0 0 0 0 7 (89930292986377) true = box27031_6_gram42_right := by decide +kernel

private def box27031_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram42_left.bind (run row27031Orientation.signs 1 0xa130))).map Grid.toRows)
private def box27031_6_gram43_run0 : Option (Grid 12) := box27031_6_gram43_run0Rows.map Grid.ofRows
private theorem box27031_6_gram43_run0_eq : (box27031_6_gram42_left.bind (run row27031Orientation.signs 1 0xa130)) = box27031_6_gram43_run0 := by decide +kernel

private theorem box27031_6_gram43_run : box27031_6_gram42_left.bind (run row27031Orientation.signs 1 0xa130) = box27031_6_gram43_run0 :=
  box27031_6_gram43_run0_eq

private def box27031_6_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram43_run0 0 0 4 7 (-183085206186910) false).map Grid.toRows)
private def box27031_6_gram43_left : Option (Grid 12) := box27031_6_gram43_leftRows.map Grid.ofRows
private theorem box27031_6_gram43_left_eq : splitChild? row27031Orientation.signs box27031_6_gram43_run0 0 0 4 7 (-183085206186910) false = box27031_6_gram43_left := by decide +kernel

private def box27031_6_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram43_run0 0 0 4 7 (-183085206186910) true).map Grid.toRows)
private def box27031_6_gram43_right : Option (Grid 12) := box27031_6_gram43_rightRows.map Grid.ofRows
private theorem box27031_6_gram43_right_eq : splitChild? row27031Orientation.signs box27031_6_gram43_run0 0 0 4 7 (-183085206186910) true = box27031_6_gram43_right := by decide +kernel

private def box27031_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram43_left.bind (run row27031Orientation.signs 4 0xa174a470a4977194))).map Grid.toRows)
private def box27031_6_gram44_run0 : Option (Grid 12) := box27031_6_gram44_run0Rows.map Grid.ofRows
private theorem box27031_6_gram44_run0_eq : (box27031_6_gram43_left.bind (run row27031Orientation.signs 4 0xa174a470a4977194)) = box27031_6_gram44_run0 := by decide +kernel

private theorem box27031_6_gram44_run : box27031_6_gram43_left.bind (run row27031Orientation.signs 4 0xa174a470a4977194) = box27031_6_gram44_run0 :=
  box27031_6_gram44_run0_eq

def box27031_6_gram44 : Tree 12 := .close 4 0xa174a470a4977194
private theorem box27031_6_gram44_checked : box27031_6_gram44.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram43_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram44_run (by decide +kernel)

private def box27031_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram43_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_6_gram45_run0 : Option (Grid 12) := box27031_6_gram45_run0Rows.map Grid.ofRows
private theorem box27031_6_gram45_run0_eq : (box27031_6_gram43_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_6_gram45_run0 := by decide +kernel

private theorem box27031_6_gram45_run : box27031_6_gram43_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_6_gram45_run0 :=
  box27031_6_gram45_run0_eq

def box27031_6_gram45 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_6_gram45_checked : box27031_6_gram45.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram43_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram45_run (by decide +kernel)

def box27031_6_gram43 : Tree 12 := .split 1 0xa130 4 7 (-183085206186910) box27031_6_gram44 box27031_6_gram45
private theorem box27031_6_gram43_checked : box27031_6_gram43.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram42_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram43_run box27031_6_gram43_left_eq box27031_6_gram43_right_eq box27031_6_gram44_checked box27031_6_gram45_checked

private def box27031_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram42_right.bind (run row27031Orientation.signs 8 0x4231213032a0a130a3209174a2707140))).map Grid.toRows)
private def box27031_6_gram46_run0 : Option (Grid 12) := box27031_6_gram46_run0Rows.map Grid.ofRows
private theorem box27031_6_gram46_run0_eq : (box27031_6_gram42_right.bind (run row27031Orientation.signs 8 0x4231213032a0a130a3209174a2707140)) = box27031_6_gram46_run0 := by decide +kernel

private theorem box27031_6_gram46_run : box27031_6_gram42_right.bind (run row27031Orientation.signs 8 0x4231213032a0a130a3209174a2707140) = box27031_6_gram46_run0 :=
  box27031_6_gram46_run0_eq

private def box27031_6_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram46_run0 0 0 4 7 (-183085206186910) false).map Grid.toRows)
private def box27031_6_gram46_left : Option (Grid 12) := box27031_6_gram46_leftRows.map Grid.ofRows
private theorem box27031_6_gram46_left_eq : splitChild? row27031Orientation.signs box27031_6_gram46_run0 0 0 4 7 (-183085206186910) false = box27031_6_gram46_left := by decide +kernel

private def box27031_6_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram46_run0 0 0 4 7 (-183085206186910) true).map Grid.toRows)
private def box27031_6_gram46_right : Option (Grid 12) := box27031_6_gram46_rightRows.map Grid.ofRows
private theorem box27031_6_gram46_right_eq : splitChild? row27031Orientation.signs box27031_6_gram46_run0 0 0 4 7 (-183085206186910) true = box27031_6_gram46_right := by decide +kernel

private def box27031_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram46_left.bind (run row27031Orientation.signs 21 0x90439372907292a1934190313240931042979174907292a1a97190719341734171407194917473407140))).map Grid.toRows)
private def box27031_6_gram47_run0 : Option (Grid 12) := box27031_6_gram47_run0Rows.map Grid.ofRows
private theorem box27031_6_gram47_run0_eq : (box27031_6_gram46_left.bind (run row27031Orientation.signs 21 0x90439372907292a1934190313240931042979174907292a1a97190719341734171407194917473407140)) = box27031_6_gram47_run0 := by decide +kernel

private theorem box27031_6_gram47_run : box27031_6_gram46_left.bind (run row27031Orientation.signs 21 0x90439372907292a1934190313240931042979174907292a1a97190719341734171407194917473407140) = box27031_6_gram47_run0 :=
  box27031_6_gram47_run0_eq

def box27031_6_gram47 : Tree 12 := .close 21 0x90439372907292a1934190313240931042979174907292a1a97190719341734171407194917473407140
private theorem box27031_6_gram47_checked : box27031_6_gram47.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram46_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram47_run (by decide +kernel)

private def box27031_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram46_right.bind (run row27031Orientation.signs 6 0x7420429792a1a97142707140))).map Grid.toRows)
private def box27031_6_gram48_run0 : Option (Grid 12) := box27031_6_gram48_run0Rows.map Grid.ofRows
private theorem box27031_6_gram48_run0_eq : (box27031_6_gram46_right.bind (run row27031Orientation.signs 6 0x7420429792a1a97142707140)) = box27031_6_gram48_run0 := by decide +kernel

private theorem box27031_6_gram48_run : box27031_6_gram46_right.bind (run row27031Orientation.signs 6 0x7420429792a1a97142707140) = box27031_6_gram48_run0 :=
  box27031_6_gram48_run0_eq

def box27031_6_gram48 : Tree 12 := .close 6 0x7420429792a1a97142707140
private theorem box27031_6_gram48_checked : box27031_6_gram48.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram46_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram48_run (by decide +kernel)

def box27031_6_gram46 : Tree 12 := .split 8 0x4231213032a0a130a3209174a2707140 4 7 (-183085206186910) box27031_6_gram47 box27031_6_gram48
private theorem box27031_6_gram46_checked : box27031_6_gram46.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram42_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram46_run box27031_6_gram46_left_eq box27031_6_gram46_right_eq box27031_6_gram47_checked box27031_6_gram48_checked

def box27031_6_gram42 : Tree 12 := .split 1 0xa340 0 7 (89930292986377) box27031_6_gram43 box27031_6_gram46
private theorem box27031_6_gram42_checked : box27031_6_gram42.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram41_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram42_run box27031_6_gram42_left_eq box27031_6_gram42_right_eq box27031_6_gram43_checked box27031_6_gram46_checked

private def box27031_6_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram41_right.bind (run row27031Orientation.signs 1 0xa130))).map Grid.toRows)
private def box27031_6_gram49_run0 : Option (Grid 12) := box27031_6_gram49_run0Rows.map Grid.ofRows
private theorem box27031_6_gram49_run0_eq : (box27031_6_gram41_right.bind (run row27031Orientation.signs 1 0xa130)) = box27031_6_gram49_run0 := by decide +kernel

private theorem box27031_6_gram49_run : box27031_6_gram41_right.bind (run row27031Orientation.signs 1 0xa130) = box27031_6_gram49_run0 :=
  box27031_6_gram49_run0_eq

private def box27031_6_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram49_run0 0 0 0 7 (89930292986377) false).map Grid.toRows)
private def box27031_6_gram49_left : Option (Grid 12) := box27031_6_gram49_leftRows.map Grid.ofRows
private theorem box27031_6_gram49_left_eq : splitChild? row27031Orientation.signs box27031_6_gram49_run0 0 0 0 7 (89930292986377) false = box27031_6_gram49_left := by decide +kernel

private def box27031_6_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram49_run0 0 0 0 7 (89930292986377) true).map Grid.toRows)
private def box27031_6_gram49_right : Option (Grid 12) := box27031_6_gram49_rightRows.map Grid.ofRows
private theorem box27031_6_gram49_right_eq : splitChild? row27031Orientation.signs box27031_6_gram49_run0 0 0 0 7 (89930292986377) true = box27031_6_gram49_right := by decide +kernel

private theorem box27031_6_gram50_run : box27031_6_gram49_left.bind (run row27031Orientation.signs 0 0x0) = box27031_6_gram49_left :=
  run_from_zero row27031Orientation.signs 0 box27031_6_gram49_left

private def box27031_6_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram49_left 0 0 4 7 (-183085206186910) false).map Grid.toRows)
private def box27031_6_gram50_left : Option (Grid 12) := box27031_6_gram50_leftRows.map Grid.ofRows
private theorem box27031_6_gram50_left_eq : splitChild? row27031Orientation.signs box27031_6_gram49_left 0 0 4 7 (-183085206186910) false = box27031_6_gram50_left := by decide +kernel

private def box27031_6_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram49_left 0 0 4 7 (-183085206186910) true).map Grid.toRows)
private def box27031_6_gram50_right : Option (Grid 12) := box27031_6_gram50_rightRows.map Grid.ofRows
private theorem box27031_6_gram50_right_eq : splitChild? row27031Orientation.signs box27031_6_gram49_left 0 0 4 7 (-183085206186910) true = box27031_6_gram50_right := by decide +kernel

private def box27031_6_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram50_left.bind (run row27031Orientation.signs 4 0xa174a470a4977194))).map Grid.toRows)
private def box27031_6_gram51_run0 : Option (Grid 12) := box27031_6_gram51_run0Rows.map Grid.ofRows
private theorem box27031_6_gram51_run0_eq : (box27031_6_gram50_left.bind (run row27031Orientation.signs 4 0xa174a470a4977194)) = box27031_6_gram51_run0 := by decide +kernel

private theorem box27031_6_gram51_run : box27031_6_gram50_left.bind (run row27031Orientation.signs 4 0xa174a470a4977194) = box27031_6_gram51_run0 :=
  box27031_6_gram51_run0_eq

def box27031_6_gram51 : Tree 12 := .close 4 0xa174a470a4977194
private theorem box27031_6_gram51_checked : box27031_6_gram51.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram50_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram51_run (by decide +kernel)

private def box27031_6_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram50_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_6_gram52_run0 : Option (Grid 12) := box27031_6_gram52_run0Rows.map Grid.ofRows
private theorem box27031_6_gram52_run0_eq : (box27031_6_gram50_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_6_gram52_run0 := by decide +kernel

private theorem box27031_6_gram52_run : box27031_6_gram50_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_6_gram52_run0 :=
  box27031_6_gram52_run0_eq

def box27031_6_gram52 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_6_gram52_checked : box27031_6_gram52.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram50_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram52_run (by decide +kernel)

def box27031_6_gram50 : Tree 12 := .split 0 0x0 4 7 (-183085206186910) box27031_6_gram51 box27031_6_gram52
private theorem box27031_6_gram50_checked : box27031_6_gram50.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram49_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram50_run box27031_6_gram50_left_eq box27031_6_gram50_right_eq box27031_6_gram51_checked box27031_6_gram52_checked

private def box27031_6_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram49_right.bind (run row27031Orientation.signs 3 0xa130a320a270))).map Grid.toRows)
private def box27031_6_gram53_run0 : Option (Grid 12) := box27031_6_gram53_run0Rows.map Grid.ofRows
private theorem box27031_6_gram53_run0_eq : (box27031_6_gram49_right.bind (run row27031Orientation.signs 3 0xa130a320a270)) = box27031_6_gram53_run0 := by decide +kernel

private theorem box27031_6_gram53_run : box27031_6_gram49_right.bind (run row27031Orientation.signs 3 0xa130a320a270) = box27031_6_gram53_run0 :=
  box27031_6_gram53_run0_eq

private def box27031_6_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram53_run0 0 0 4 7 (-183085206186910) false).map Grid.toRows)
private def box27031_6_gram53_left : Option (Grid 12) := box27031_6_gram53_leftRows.map Grid.ofRows
private theorem box27031_6_gram53_left_eq : splitChild? row27031Orientation.signs box27031_6_gram53_run0 0 0 4 7 (-183085206186910) false = box27031_6_gram53_left := by decide +kernel

private def box27031_6_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram53_run0 0 0 4 7 (-183085206186910) true).map Grid.toRows)
private def box27031_6_gram53_right : Option (Grid 12) := box27031_6_gram53_rightRows.map Grid.ofRows
private theorem box27031_6_gram53_right_eq : splitChild? row27031Orientation.signs box27031_6_gram53_run0 0 0 4 7 (-183085206186910) true = box27031_6_gram53_right := by decide +kernel

private def box27031_6_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram53_left.bind (run row27031Orientation.signs 16 0x90439372907292a1a9719341904121309174734173a032a0a3407140a4977194))).map Grid.toRows)
private def box27031_6_gram54_run0 : Option (Grid 12) := box27031_6_gram54_run0Rows.map Grid.ofRows
private theorem box27031_6_gram54_run0_eq : (box27031_6_gram53_left.bind (run row27031Orientation.signs 16 0x90439372907292a1a9719341904121309174734173a032a0a3407140a4977194)) = box27031_6_gram54_run0 := by decide +kernel

private theorem box27031_6_gram54_run : box27031_6_gram53_left.bind (run row27031Orientation.signs 16 0x90439372907292a1a9719341904121309174734173a032a0a3407140a4977194) = box27031_6_gram54_run0 :=
  box27031_6_gram54_run0_eq

def box27031_6_gram54 : Tree 12 := .close 16 0x90439372907292a1a9719341904121309174734173a032a0a3407140a4977194
private theorem box27031_6_gram54_checked : box27031_6_gram54.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram53_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram54_run (by decide +kernel)

private def box27031_6_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram53_right.bind (run row27031Orientation.signs 4 0xa470a074a4717140))).map Grid.toRows)
private def box27031_6_gram55_run0 : Option (Grid 12) := box27031_6_gram55_run0Rows.map Grid.ofRows
private theorem box27031_6_gram55_run0_eq : (box27031_6_gram53_right.bind (run row27031Orientation.signs 4 0xa470a074a4717140)) = box27031_6_gram55_run0 := by decide +kernel

private theorem box27031_6_gram55_run : box27031_6_gram53_right.bind (run row27031Orientation.signs 4 0xa470a074a4717140) = box27031_6_gram55_run0 :=
  box27031_6_gram55_run0_eq

def box27031_6_gram55 : Tree 12 := .close 4 0xa470a074a4717140
private theorem box27031_6_gram55_checked : box27031_6_gram55.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram53_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram55_run (by decide +kernel)

def box27031_6_gram53 : Tree 12 := .split 3 0xa130a320a270 4 7 (-183085206186910) box27031_6_gram54 box27031_6_gram55
private theorem box27031_6_gram53_checked : box27031_6_gram53.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram49_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram53_run box27031_6_gram53_left_eq box27031_6_gram53_right_eq box27031_6_gram54_checked box27031_6_gram55_checked

def box27031_6_gram49 : Tree 12 := .split 1 0xa130 0 7 (89930292986377) box27031_6_gram50 box27031_6_gram53
private theorem box27031_6_gram49_checked : box27031_6_gram49.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram41_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram49_run box27031_6_gram49_left_eq box27031_6_gram49_right_eq box27031_6_gram50_checked box27031_6_gram53_checked

def box27031_6_gram41 : Tree 12 := .split 3 0xa49742977194 0 10 (-135422079449007) box27031_6_gram42 box27031_6_gram49
private theorem box27031_6_gram41_checked : box27031_6_gram41.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram40_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram41_run box27031_6_gram41_left_eq box27031_6_gram41_right_eq box27031_6_gram42_checked box27031_6_gram49_checked

private theorem box27031_6_gram56_run : box27031_6_gram40_right.bind (run row27031Orientation.signs 0 0x0) = box27031_6_gram40_right :=
  run_from_zero row27031Orientation.signs 0 box27031_6_gram40_right

private def box27031_6_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram40_right 0 0 0 10 (-135422079449007) false).map Grid.toRows)
private def box27031_6_gram56_left : Option (Grid 12) := box27031_6_gram56_leftRows.map Grid.ofRows
private theorem box27031_6_gram56_left_eq : splitChild? row27031Orientation.signs box27031_6_gram40_right 0 0 0 10 (-135422079449007) false = box27031_6_gram56_left := by decide +kernel

private def box27031_6_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram40_right 0 0 0 10 (-135422079449007) true).map Grid.toRows)
private def box27031_6_gram56_right : Option (Grid 12) := box27031_6_gram56_rightRows.map Grid.ofRows
private theorem box27031_6_gram56_right_eq : splitChild? row27031Orientation.signs box27031_6_gram40_right 0 0 0 10 (-135422079449007) true = box27031_6_gram56_right := by decide +kernel

private def box27031_6_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram56_left.bind (run row27031Orientation.signs 15 0x42707042423132a0a2304230213042a7a34132a0a470a270a130a410a310))).map Grid.toRows)
private def box27031_6_gram57_run0 : Option (Grid 12) := box27031_6_gram57_run0Rows.map Grid.ofRows
private theorem box27031_6_gram57_run0_eq : (box27031_6_gram56_left.bind (run row27031Orientation.signs 15 0x42707042423132a0a2304230213042a7a34132a0a470a270a130a410a310)) = box27031_6_gram57_run0 := by decide +kernel

private theorem box27031_6_gram57_run : box27031_6_gram56_left.bind (run row27031Orientation.signs 15 0x42707042423132a0a2304230213042a7a34132a0a470a270a130a410a310) = box27031_6_gram57_run0 :=
  box27031_6_gram57_run0_eq

def box27031_6_gram57 : Tree 12 := .close 15 0x42707042423132a0a2304230213042a7a34132a0a470a270a130a410a310
private theorem box27031_6_gram57_checked : box27031_6_gram57.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram56_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram57_run (by decide +kernel)

private def box27031_6_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram56_right.bind (run row27031Orientation.signs 5 0x423032a0a270a410a310))).map Grid.toRows)
private def box27031_6_gram58_run0 : Option (Grid 12) := box27031_6_gram58_run0Rows.map Grid.ofRows
private theorem box27031_6_gram58_run0_eq : (box27031_6_gram56_right.bind (run row27031Orientation.signs 5 0x423032a0a270a410a310)) = box27031_6_gram58_run0 := by decide +kernel

private theorem box27031_6_gram58_run : box27031_6_gram56_right.bind (run row27031Orientation.signs 5 0x423032a0a270a410a310) = box27031_6_gram58_run0 :=
  box27031_6_gram58_run0_eq

private def box27031_6_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram58_run0 0 0 0 7 (89930292986377) false).map Grid.toRows)
private def box27031_6_gram58_left : Option (Grid 12) := box27031_6_gram58_leftRows.map Grid.ofRows
private theorem box27031_6_gram58_left_eq : splitChild? row27031Orientation.signs box27031_6_gram58_run0 0 0 0 7 (89930292986377) false = box27031_6_gram58_left := by decide +kernel

private def box27031_6_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram58_run0 0 0 0 7 (89930292986377) true).map Grid.toRows)
private def box27031_6_gram58_right : Option (Grid 12) := box27031_6_gram58_rightRows.map Grid.ofRows
private theorem box27031_6_gram58_right_eq : splitChild? row27031Orientation.signs box27031_6_gram58_run0 0 0 0 7 (89930292986377) true = box27031_6_gram58_right := by decide +kernel

private def box27031_6_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram58_left.bind (run row27031Orientation.signs 10 0xa084a472a470742042704231213042a732a0a270))).map Grid.toRows)
private def box27031_6_gram59_run0 : Option (Grid 12) := box27031_6_gram59_run0Rows.map Grid.ofRows
private theorem box27031_6_gram59_run0_eq : (box27031_6_gram58_left.bind (run row27031Orientation.signs 10 0xa084a472a470742042704231213042a732a0a270)) = box27031_6_gram59_run0 := by decide +kernel

private theorem box27031_6_gram59_run : box27031_6_gram58_left.bind (run row27031Orientation.signs 10 0xa084a472a470742042704231213042a732a0a270) = box27031_6_gram59_run0 :=
  box27031_6_gram59_run0_eq

def box27031_6_gram59 : Tree 12 := .close 10 0xa084a472a470742042704231213042a732a0a270
private theorem box27031_6_gram59_checked : box27031_6_gram59.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram58_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram59_run (by decide +kernel)

private def box27031_6_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram58_right.bind (run row27031Orientation.signs 4 0xa430a130a320a270))).map Grid.toRows)
private def box27031_6_gram60_run0 : Option (Grid 12) := box27031_6_gram60_run0Rows.map Grid.ofRows
private theorem box27031_6_gram60_run0_eq : (box27031_6_gram58_right.bind (run row27031Orientation.signs 4 0xa430a130a320a270)) = box27031_6_gram60_run0 := by decide +kernel

private theorem box27031_6_gram60_run : box27031_6_gram58_right.bind (run row27031Orientation.signs 4 0xa430a130a320a270) = box27031_6_gram60_run0 :=
  box27031_6_gram60_run0_eq

private def box27031_6_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram60_run0 0 0 4 7 (-136507749586644) false).map Grid.toRows)
private def box27031_6_gram60_left : Option (Grid 12) := box27031_6_gram60_leftRows.map Grid.ofRows
private theorem box27031_6_gram60_left_eq : splitChild? row27031Orientation.signs box27031_6_gram60_run0 0 0 4 7 (-136507749586644) false = box27031_6_gram60_left := by decide +kernel

private def box27031_6_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram60_run0 0 0 4 7 (-136507749586644) true).map Grid.toRows)
private def box27031_6_gram60_right : Option (Grid 12) := box27031_6_gram60_rightRows.map Grid.ofRows
private theorem box27031_6_gram60_right_eq : splitChild? row27031Orientation.signs box27031_6_gram60_run0 0 0 4 7 (-136507749586644) true = box27031_6_gram60_right := by decide +kernel

private def box27031_6_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram60_left.bind (run row27031Orientation.signs 5 0xa074a4717140a4977194))).map Grid.toRows)
private def box27031_6_gram61_run0 : Option (Grid 12) := box27031_6_gram61_run0Rows.map Grid.ofRows
private theorem box27031_6_gram61_run0_eq : (box27031_6_gram60_left.bind (run row27031Orientation.signs 5 0xa074a4717140a4977194)) = box27031_6_gram61_run0 := by decide +kernel

private theorem box27031_6_gram61_run : box27031_6_gram60_left.bind (run row27031Orientation.signs 5 0xa074a4717140a4977194) = box27031_6_gram61_run0 :=
  box27031_6_gram61_run0_eq

def box27031_6_gram61 : Tree 12 := .close 5 0xa074a4717140a4977194
private theorem box27031_6_gram61_checked : box27031_6_gram61.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram60_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram61_run (by decide +kernel)

private def box27031_6_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram60_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_6_gram62_run0 : Option (Grid 12) := box27031_6_gram62_run0Rows.map Grid.ofRows
private theorem box27031_6_gram62_run0_eq : (box27031_6_gram60_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_6_gram62_run0 := by decide +kernel

private theorem box27031_6_gram62_run : box27031_6_gram60_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_6_gram62_run0 :=
  box27031_6_gram62_run0_eq

def box27031_6_gram62 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_6_gram62_checked : box27031_6_gram62.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram60_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram62_run (by decide +kernel)

def box27031_6_gram60 : Tree 12 := .split 4 0xa430a130a320a270 4 7 (-136507749586644) box27031_6_gram61 box27031_6_gram62
private theorem box27031_6_gram60_checked : box27031_6_gram60.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram58_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram60_run box27031_6_gram60_left_eq box27031_6_gram60_right_eq box27031_6_gram61_checked box27031_6_gram62_checked

def box27031_6_gram58 : Tree 12 := .split 5 0x423032a0a270a410a310 0 7 (89930292986377) box27031_6_gram59 box27031_6_gram60
private theorem box27031_6_gram58_checked : box27031_6_gram58.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram56_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram58_run box27031_6_gram58_left_eq box27031_6_gram58_right_eq box27031_6_gram59_checked box27031_6_gram60_checked

def box27031_6_gram56 : Tree 12 := .split 0 0x0 0 10 (-135422079449007) box27031_6_gram57 box27031_6_gram58
private theorem box27031_6_gram56_checked : box27031_6_gram56.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram40_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram56_run box27031_6_gram56_left_eq box27031_6_gram56_right_eq box27031_6_gram57_checked box27031_6_gram58_checked

def box27031_6_gram40 : Tree 12 := .split 0 0x0 4 7 (-159796477886777) box27031_6_gram41 box27031_6_gram56
private theorem box27031_6_gram40_checked : box27031_6_gram40.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram20_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram40_run box27031_6_gram40_left_eq box27031_6_gram40_right_eq box27031_6_gram41_checked box27031_6_gram56_checked

def box27031_6_gram20 : Tree 12 := .split 0 0x0 0 7 (66641564686244) box27031_6_gram21 box27031_6_gram40
private theorem box27031_6_gram20_checked : box27031_6_gram20.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram20_run box27031_6_gram20_left_eq box27031_6_gram20_right_eq box27031_6_gram21_checked box27031_6_gram40_checked

def box27031_6_gram4 : Tree 12 := .split 0 0x0 0 10 (-159072697795019) box27031_6_gram5 box27031_6_gram20
private theorem box27031_6_gram4_checked : box27031_6_gram4.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram4_run box27031_6_gram4_left_eq box27031_6_gram4_right_eq box27031_6_gram5_checked box27031_6_gram20_checked

private theorem box27031_6_gram63_run : box27031_6_gram3_right.bind (run row27031Orientation.signs 0 0x0) = box27031_6_gram3_right :=
  run_from_zero row27031Orientation.signs 0 box27031_6_gram3_right

private def box27031_6_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram3_right 0 0 0 10 (-159072697795019) false).map Grid.toRows)
private def box27031_6_gram63_left : Option (Grid 12) := box27031_6_gram63_leftRows.map Grid.ofRows
private theorem box27031_6_gram63_left_eq : splitChild? row27031Orientation.signs box27031_6_gram3_right 0 0 0 10 (-159072697795019) false = box27031_6_gram63_left := by decide +kernel

private def box27031_6_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram3_right 0 0 0 10 (-159072697795019) true).map Grid.toRows)
private def box27031_6_gram63_right : Option (Grid 12) := box27031_6_gram63_rightRows.map Grid.ofRows
private theorem box27031_6_gram63_right_eq : splitChild? row27031Orientation.signs box27031_6_gram3_right 0 0 0 10 (-159072697795019) true = box27031_6_gram63_right := by decide +kernel

private def box27031_6_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram63_left.bind (run row27031Orientation.signs 13 0x7120423142302130325052a77540a230541050a1a341a130a410))).map Grid.toRows)
private def box27031_6_gram64_run0 : Option (Grid 12) := box27031_6_gram64_run0Rows.map Grid.ofRows
private theorem box27031_6_gram64_run0_eq : (box27031_6_gram63_left.bind (run row27031Orientation.signs 13 0x7120423142302130325052a77540a230541050a1a341a130a410)) = box27031_6_gram64_run0 := by decide +kernel

private theorem box27031_6_gram64_run : box27031_6_gram63_left.bind (run row27031Orientation.signs 13 0x7120423142302130325052a77540a230541050a1a341a130a410) = box27031_6_gram64_run0 :=
  box27031_6_gram64_run0_eq

private def box27031_6_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram64_run0 0 0 4 7 (-66641564686245) false).map Grid.toRows)
private def box27031_6_gram64_left : Option (Grid 12) := box27031_6_gram64_leftRows.map Grid.ofRows
private theorem box27031_6_gram64_left_eq : splitChild? row27031Orientation.signs box27031_6_gram64_run0 0 0 4 7 (-66641564686245) false = box27031_6_gram64_left := by decide +kernel

private def box27031_6_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram64_run0 0 0 4 7 (-66641564686245) true).map Grid.toRows)
private def box27031_6_gram64_right : Option (Grid 12) := box27031_6_gram64_rightRows.map Grid.ofRows
private theorem box27031_6_gram64_right_eq : splitChild? row27031Orientation.signs box27031_6_gram64_run0 0 0 4 7 (-66641564686245) true = box27031_6_gram64_right := by decide +kernel

private def box27031_6_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram64_left.bind (run row27031Orientation.signs 4 0x43213240214042a7))).map Grid.toRows)
private def box27031_6_gram65_run0 : Option (Grid 12) := box27031_6_gram65_run0Rows.map Grid.ofRows
private theorem box27031_6_gram65_run0_eq : (box27031_6_gram64_left.bind (run row27031Orientation.signs 4 0x43213240214042a7)) = box27031_6_gram65_run0 := by decide +kernel

private theorem box27031_6_gram65_run : box27031_6_gram64_left.bind (run row27031Orientation.signs 4 0x43213240214042a7) = box27031_6_gram65_run0 :=
  box27031_6_gram65_run0_eq

def box27031_6_gram65 : Tree 12 := .close 4 0x43213240214042a7
private theorem box27031_6_gram65_checked : box27031_6_gram65.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram64_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram65_run (by decide +kernel)

private def box27031_6_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram64_right.bind (run row27031Orientation.signs 6 0x71a571a4a174a47175407140))).map Grid.toRows)
private def box27031_6_gram66_run0 : Option (Grid 12) := box27031_6_gram66_run0Rows.map Grid.ofRows
private theorem box27031_6_gram66_run0_eq : (box27031_6_gram64_right.bind (run row27031Orientation.signs 6 0x71a571a4a174a47175407140)) = box27031_6_gram66_run0 := by decide +kernel

private theorem box27031_6_gram66_run : box27031_6_gram64_right.bind (run row27031Orientation.signs 6 0x71a571a4a174a47175407140) = box27031_6_gram66_run0 :=
  box27031_6_gram66_run0_eq

def box27031_6_gram66 : Tree 12 := .close 6 0x71a571a4a174a47175407140
private theorem box27031_6_gram66_checked : box27031_6_gram66.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram64_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram66_run (by decide +kernel)

def box27031_6_gram64 : Tree 12 := .split 13 0x7120423142302130325052a77540a230541050a1a341a130a410 4 7 (-66641564686245) box27031_6_gram65 box27031_6_gram66
private theorem box27031_6_gram64_checked : box27031_6_gram64.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram63_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram64_run box27031_6_gram64_left_eq box27031_6_gram64_right_eq box27031_6_gram65_checked box27031_6_gram66_checked

private def box27031_6_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram63_right.bind (run row27031Orientation.signs 3 0x73a0a130a410))).map Grid.toRows)
private def box27031_6_gram67_run0 : Option (Grid 12) := box27031_6_gram67_run0Rows.map Grid.ofRows
private theorem box27031_6_gram67_run0_eq : (box27031_6_gram63_right.bind (run row27031Orientation.signs 3 0x73a0a130a410)) = box27031_6_gram67_run0 := by decide +kernel

private theorem box27031_6_gram67_run : box27031_6_gram63_right.bind (run row27031Orientation.signs 3 0x73a0a130a410) = box27031_6_gram67_run0 :=
  box27031_6_gram67_run0_eq

private def box27031_6_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram67_run0 0 0 4 7 (-66641564686245) false).map Grid.toRows)
private def box27031_6_gram67_left : Option (Grid 12) := box27031_6_gram67_leftRows.map Grid.ofRows
private theorem box27031_6_gram67_left_eq : splitChild? row27031Orientation.signs box27031_6_gram67_run0 0 0 4 7 (-66641564686245) false = box27031_6_gram67_left := by decide +kernel

private def box27031_6_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram67_run0 0 0 4 7 (-66641564686245) true).map Grid.toRows)
private def box27031_6_gram67_right : Option (Grid 12) := box27031_6_gram67_rightRows.map Grid.ofRows
private theorem box27031_6_gram67_right_eq : splitChild? row27031Orientation.signs box27031_6_gram67_run0 0 0 4 7 (-66641564686245) true = box27031_6_gram67_right := by decide +kernel

private theorem box27031_6_gram68_run : box27031_6_gram67_left.bind (run row27031Orientation.signs 0 0x0) = box27031_6_gram67_left :=
  run_from_zero row27031Orientation.signs 0 box27031_6_gram67_left

private def box27031_6_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram67_left 0 0 0 7 (66641564686244) false).map Grid.toRows)
private def box27031_6_gram68_left : Option (Grid 12) := box27031_6_gram68_leftRows.map Grid.ofRows
private theorem box27031_6_gram68_left_eq : splitChild? row27031Orientation.signs box27031_6_gram67_left 0 0 0 7 (66641564686244) false = box27031_6_gram68_left := by decide +kernel

private def box27031_6_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram67_left 0 0 0 7 (66641564686244) true).map Grid.toRows)
private def box27031_6_gram68_right : Option (Grid 12) := box27031_6_gram68_rightRows.map Grid.ofRows
private theorem box27031_6_gram68_right_eq : splitChild? row27031Orientation.signs box27031_6_gram67_left 0 0 0 7 (66641564686244) true = box27031_6_gram68_right := by decide +kernel

private def box27031_6_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram68_left.bind (run row27031Orientation.signs 12 0x7341743173a0a370a3407140713071a47341a47071407120))).map Grid.toRows)
private def box27031_6_gram69_run0 : Option (Grid 12) := box27031_6_gram69_run0Rows.map Grid.ofRows
private theorem box27031_6_gram69_run0_eq : (box27031_6_gram68_left.bind (run row27031Orientation.signs 12 0x7341743173a0a370a3407140713071a47341a47071407120)) = box27031_6_gram69_run0 := by decide +kernel

private theorem box27031_6_gram69_run : box27031_6_gram68_left.bind (run row27031Orientation.signs 12 0x7341743173a0a370a3407140713071a47341a47071407120) = box27031_6_gram69_run0 :=
  box27031_6_gram69_run0_eq

def box27031_6_gram69 : Tree 12 := .close 12 0x7341743173a0a370a3407140713071a47341a47071407120
private theorem box27031_6_gram69_checked : box27031_6_gram69.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram68_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram69_run (by decide +kernel)

private def box27031_6_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram68_right.bind (run row27031Orientation.signs 12 0x712021a7a173714373417340a230713073a0a340a4707140))).map Grid.toRows)
private def box27031_6_gram70_run0 : Option (Grid 12) := box27031_6_gram70_run0Rows.map Grid.ofRows
private theorem box27031_6_gram70_run0_eq : (box27031_6_gram68_right.bind (run row27031Orientation.signs 12 0x712021a7a173714373417340a230713073a0a340a4707140)) = box27031_6_gram70_run0 := by decide +kernel

private theorem box27031_6_gram70_run : box27031_6_gram68_right.bind (run row27031Orientation.signs 12 0x712021a7a173714373417340a230713073a0a340a4707140) = box27031_6_gram70_run0 :=
  box27031_6_gram70_run0_eq

def box27031_6_gram70 : Tree 12 := .close 12 0x712021a7a173714373417340a230713073a0a340a4707140
private theorem box27031_6_gram70_checked : box27031_6_gram70.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram68_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram70_run (by decide +kernel)

def box27031_6_gram68 : Tree 12 := .split 0 0x0 0 7 (66641564686244) box27031_6_gram69 box27031_6_gram70
private theorem box27031_6_gram68_checked : box27031_6_gram68.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram67_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram68_run box27031_6_gram68_left_eq box27031_6_gram68_right_eq box27031_6_gram69_checked box27031_6_gram70_checked

private def box27031_6_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram67_right.bind (run row27031Orientation.signs 12 0xa073704374a1a471734173a0a340714071307341a4707140))).map Grid.toRows)
private def box27031_6_gram71_run0 : Option (Grid 12) := box27031_6_gram71_run0Rows.map Grid.ofRows
private theorem box27031_6_gram71_run0_eq : (box27031_6_gram67_right.bind (run row27031Orientation.signs 12 0xa073704374a1a471734173a0a340714071307341a4707140)) = box27031_6_gram71_run0 := by decide +kernel

private theorem box27031_6_gram71_run : box27031_6_gram67_right.bind (run row27031Orientation.signs 12 0xa073704374a1a471734173a0a340714071307341a4707140) = box27031_6_gram71_run0 :=
  box27031_6_gram71_run0_eq

def box27031_6_gram71 : Tree 12 := .close 12 0xa073704374a1a471734173a0a340714071307341a4707140
private theorem box27031_6_gram71_checked : box27031_6_gram71.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram67_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram71_run (by decide +kernel)

def box27031_6_gram67 : Tree 12 := .split 3 0x73a0a130a410 4 7 (-66641564686245) box27031_6_gram68 box27031_6_gram71
private theorem box27031_6_gram67_checked : box27031_6_gram67.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram63_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram67_run box27031_6_gram67_left_eq box27031_6_gram67_right_eq box27031_6_gram68_checked box27031_6_gram71_checked

def box27031_6_gram63 : Tree 12 := .split 0 0x0 0 10 (-159072697795019) box27031_6_gram64 box27031_6_gram67
private theorem box27031_6_gram63_checked : box27031_6_gram63.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram63_run box27031_6_gram63_left_eq box27031_6_gram63_right_eq box27031_6_gram64_checked box27031_6_gram67_checked

def box27031_6_gram3 : Tree 12 := .split 1 0x7120 4 7 (-113219021286511) box27031_6_gram4 box27031_6_gram63
theorem box27031_6_gram3_checked : box27031_6_gram3.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram3_run box27031_6_gram3_left_eq box27031_6_gram3_right_eq box27031_6_gram4_checked box27031_6_gram63_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
