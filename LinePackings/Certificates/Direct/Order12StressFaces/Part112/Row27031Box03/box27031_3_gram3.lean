module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box03.Bounds

/-! # Gram checks for row 27031 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram2_left.bind (run row27031Orientation.signs 1 0x7120))).map Grid.toRows)
private def box27031_3_gram3_run0 : Option (Grid 12) := box27031_3_gram3_run0Rows.map Grid.ofRows
private theorem box27031_3_gram3_run0_eq : (box27031_3_gram2_left.bind (run row27031Orientation.signs 1 0x7120)) = box27031_3_gram3_run0 := by decide +kernel

private theorem box27031_3_gram3_run : box27031_3_gram2_left.bind (run row27031Orientation.signs 1 0x7120) = box27031_3_gram3_run0 :=
  box27031_3_gram3_run0_eq

private def box27031_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram3_run0 0 0 4 7 (-111046945961444) false).map Grid.toRows)
private def box27031_3_gram3_left : Option (Grid 12) := box27031_3_gram3_leftRows.map Grid.ofRows
private theorem box27031_3_gram3_left_eq : splitChild? row27031Orientation.signs box27031_3_gram3_run0 0 0 4 7 (-111046945961444) false = box27031_3_gram3_left := by decide +kernel

private def box27031_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram3_run0 0 0 4 7 (-111046945961444) true).map Grid.toRows)
private def box27031_3_gram3_right : Option (Grid 12) := box27031_3_gram3_rightRows.map Grid.ofRows
private theorem box27031_3_gram3_right_eq : splitChild? row27031Orientation.signs box27031_3_gram3_run0 0 0 4 7 (-111046945961444) true = box27031_3_gram3_right := by decide +kernel

private theorem box27031_3_gram4_run : box27031_3_gram3_left.bind (run row27031Orientation.signs 0 0x0) = box27031_3_gram3_left :=
  run_from_zero row27031Orientation.signs 0 box27031_3_gram3_left

private def box27031_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram3_left 0 0 0 10 (-157668142971433) false).map Grid.toRows)
private def box27031_3_gram4_left : Option (Grid 12) := box27031_3_gram4_leftRows.map Grid.ofRows
private theorem box27031_3_gram4_left_eq : splitChild? row27031Orientation.signs box27031_3_gram3_left 0 0 0 10 (-157668142971433) false = box27031_3_gram4_left := by decide +kernel

private def box27031_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram3_left 0 0 0 10 (-157668142971433) true).map Grid.toRows)
private def box27031_3_gram4_right : Option (Grid 12) := box27031_3_gram4_rightRows.map Grid.ofRows
private theorem box27031_3_gram4_right_eq : splitChild? row27031Orientation.signs box27031_3_gram3_left 0 0 0 10 (-157668142971433) true = box27031_3_gram4_right := by decide +kernel

private def box27031_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram4_left.bind (run row27031Orientation.signs 6 0x75a0541050a1a130a320a410))).map Grid.toRows)
private def box27031_3_gram5_run0 : Option (Grid 12) := box27031_3_gram5_run0Rows.map Grid.ofRows
private theorem box27031_3_gram5_run0_eq : (box27031_3_gram4_left.bind (run row27031Orientation.signs 6 0x75a0541050a1a130a320a410)) = box27031_3_gram5_run0 := by decide +kernel

private theorem box27031_3_gram5_run : box27031_3_gram4_left.bind (run row27031Orientation.signs 6 0x75a0541050a1a130a320a410) = box27031_3_gram5_run0 :=
  box27031_3_gram5_run0_eq

private def box27031_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram5_run0 0 0 0 7 (63937605559042) false).map Grid.toRows)
private def box27031_3_gram5_left : Option (Grid 12) := box27031_3_gram5_leftRows.map Grid.ofRows
private theorem box27031_3_gram5_left_eq : splitChild? row27031Orientation.signs box27031_3_gram5_run0 0 0 0 7 (63937605559042) false = box27031_3_gram5_left := by decide +kernel

private def box27031_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram5_run0 0 0 0 7 (63937605559042) true).map Grid.toRows)
private def box27031_3_gram5_right : Option (Grid 12) := box27031_3_gram5_rightRows.map Grid.ofRows
private theorem box27031_3_gram5_right_eq : splitChild? row27031Orientation.signs box27031_3_gram5_run0 0 0 0 7 (63937605559042) true = box27031_3_gram5_right := by decide +kernel

private def box27031_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram5_left.bind (run row27031Orientation.signs 7 0x21304231325052a775a0a2704270))).map Grid.toRows)
private def box27031_3_gram6_run0 : Option (Grid 12) := box27031_3_gram6_run0Rows.map Grid.ofRows
private theorem box27031_3_gram6_run0_eq : (box27031_3_gram5_left.bind (run row27031Orientation.signs 7 0x21304231325052a775a0a2704270)) = box27031_3_gram6_run0 := by decide +kernel

private theorem box27031_3_gram6_run : box27031_3_gram5_left.bind (run row27031Orientation.signs 7 0x21304231325052a775a0a2704270) = box27031_3_gram6_run0 :=
  box27031_3_gram6_run0_eq

private def box27031_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram6_run0 0 0 4 7 (-158156286363845) false).map Grid.toRows)
private def box27031_3_gram6_left : Option (Grid 12) := box27031_3_gram6_leftRows.map Grid.ofRows
private theorem box27031_3_gram6_left_eq : splitChild? row27031Orientation.signs box27031_3_gram6_run0 0 0 4 7 (-158156286363845) false = box27031_3_gram6_left := by decide +kernel

private def box27031_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram6_run0 0 0 4 7 (-158156286363845) true).map Grid.toRows)
private def box27031_3_gram6_right : Option (Grid 12) := box27031_3_gram6_rightRows.map Grid.ofRows
private theorem box27031_3_gram6_right_eq : splitChild? row27031Orientation.signs box27031_3_gram6_run0 0 0 4 7 (-158156286363845) true = box27031_3_gram6_right := by decide +kernel

private def box27031_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram6_left.bind (run row27031Orientation.signs 1 0x4231))).map Grid.toRows)
private def box27031_3_gram7_run0 : Option (Grid 12) := box27031_3_gram7_run0Rows.map Grid.ofRows
private theorem box27031_3_gram7_run0_eq : (box27031_3_gram6_left.bind (run row27031Orientation.signs 1 0x4231)) = box27031_3_gram7_run0 := by decide +kernel

private theorem box27031_3_gram7_run : box27031_3_gram6_left.bind (run row27031Orientation.signs 1 0x4231) = box27031_3_gram7_run0 :=
  box27031_3_gram7_run0_eq

private def box27031_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram7_run0 0 0 0 10 (-181466884868839) false).map Grid.toRows)
private def box27031_3_gram7_left : Option (Grid 12) := box27031_3_gram7_leftRows.map Grid.ofRows
private theorem box27031_3_gram7_left_eq : splitChild? row27031Orientation.signs box27031_3_gram7_run0 0 0 0 10 (-181466884868839) false = box27031_3_gram7_left := by decide +kernel

private def box27031_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram7_run0 0 0 0 10 (-181466884868839) true).map Grid.toRows)
private def box27031_3_gram7_right : Option (Grid 12) := box27031_3_gram7_rightRows.map Grid.ofRows
private theorem box27031_3_gram7_right_eq : splitChild? row27031Orientation.signs box27031_3_gram7_run0 0 0 0 10 (-181466884868839) true = box27031_3_gram7_right := by decide +kernel

private def box27031_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram7_left.bind (run row27031Orientation.signs 1 0xa210))).map Grid.toRows)
private def box27031_3_gram8_run0 : Option (Grid 12) := box27031_3_gram8_run0Rows.map Grid.ofRows
private theorem box27031_3_gram8_run0_eq : (box27031_3_gram7_left.bind (run row27031Orientation.signs 1 0xa210)) = box27031_3_gram8_run0 := by decide +kernel

private theorem box27031_3_gram8_run : box27031_3_gram7_left.bind (run row27031Orientation.signs 1 0xa210) = box27031_3_gram8_run0 :=
  box27031_3_gram8_run0_eq

def box27031_3_gram8 : Tree 12 := .close 1 0xa210
private theorem box27031_3_gram8_checked : box27031_3_gram8.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram7_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram8_run (by decide +kernel)

private def box27031_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram7_right.bind (run row27031Orientation.signs 18 0x3120214042a72143423132402130a420421042a721433250a42042a750a1a270a130a410))).map Grid.toRows)
private def box27031_3_gram9_run0 : Option (Grid 12) := box27031_3_gram9_run0Rows.map Grid.ofRows
private theorem box27031_3_gram9_run0_eq : (box27031_3_gram7_right.bind (run row27031Orientation.signs 18 0x3120214042a72143423132402130a420421042a721433250a42042a750a1a270a130a410)) = box27031_3_gram9_run0 := by decide +kernel

private theorem box27031_3_gram9_run : box27031_3_gram7_right.bind (run row27031Orientation.signs 18 0x3120214042a72143423132402130a420421042a721433250a42042a750a1a270a130a410) = box27031_3_gram9_run0 :=
  box27031_3_gram9_run0_eq

def box27031_3_gram9 : Tree 12 := .close 18 0x3120214042a72143423132402130a420421042a721433250a42042a750a1a270a130a410
private theorem box27031_3_gram9_checked : box27031_3_gram9.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram7_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram9_run (by decide +kernel)

def box27031_3_gram7 : Tree 12 := .split 1 0x4231 0 10 (-181466884868839) box27031_3_gram8 box27031_3_gram9
private theorem box27031_3_gram7_checked : box27031_3_gram7.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram6_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram7_run box27031_3_gram7_left_eq box27031_3_gram7_right_eq box27031_3_gram8_checked box27031_3_gram9_checked

private def box27031_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram6_right.bind (run row27031Orientation.signs 3 0x4321214042a7))).map Grid.toRows)
private def box27031_3_gram10_run0 : Option (Grid 12) := box27031_3_gram10_run0Rows.map Grid.ofRows
private theorem box27031_3_gram10_run0_eq : (box27031_3_gram6_right.bind (run row27031Orientation.signs 3 0x4321214042a7)) = box27031_3_gram10_run0 := by decide +kernel

private theorem box27031_3_gram10_run : box27031_3_gram6_right.bind (run row27031Orientation.signs 3 0x4321214042a7) = box27031_3_gram10_run0 :=
  box27031_3_gram10_run0_eq

def box27031_3_gram10 : Tree 12 := .close 3 0x4321214042a7
private theorem box27031_3_gram10_checked : box27031_3_gram10.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram10_run (by decide +kernel)

def box27031_3_gram6 : Tree 12 := .split 7 0x21304231325052a775a0a2704270 4 7 (-158156286363845) box27031_3_gram7 box27031_3_gram10
private theorem box27031_3_gram6_checked : box27031_3_gram6.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram5_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram6_run box27031_3_gram6_left_eq box27031_3_gram6_right_eq box27031_3_gram7_checked box27031_3_gram10_checked

private def box27031_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram5_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_3_gram11_run0 : Option (Grid 12) := box27031_3_gram11_run0Rows.map Grid.ofRows
private theorem box27031_3_gram11_run0_eq : (box27031_3_gram5_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_3_gram11_run0 := by decide +kernel

private theorem box27031_3_gram11_run : box27031_3_gram5_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_3_gram11_run0 :=
  box27031_3_gram11_run0_eq

private def box27031_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram11_run0 0 0 4 7 (-158156286363845) false).map Grid.toRows)
private def box27031_3_gram11_left : Option (Grid 12) := box27031_3_gram11_leftRows.map Grid.ofRows
private theorem box27031_3_gram11_left_eq : splitChild? row27031Orientation.signs box27031_3_gram11_run0 0 0 4 7 (-158156286363845) false = box27031_3_gram11_left := by decide +kernel

private def box27031_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram11_run0 0 0 4 7 (-158156286363845) true).map Grid.toRows)
private def box27031_3_gram11_right : Option (Grid 12) := box27031_3_gram11_rightRows.map Grid.ofRows
private theorem box27031_3_gram11_right_eq : splitChild? row27031Orientation.signs box27031_3_gram11_run0 0 0 4 7 (-158156286363845) true = box27031_3_gram11_right := by decide +kernel

private def box27031_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram11_left.bind (run row27031Orientation.signs 1 0x7194))).map Grid.toRows)
private def box27031_3_gram12_run0 : Option (Grid 12) := box27031_3_gram12_run0Rows.map Grid.ofRows
private theorem box27031_3_gram12_run0_eq : (box27031_3_gram11_left.bind (run row27031Orientation.signs 1 0x7194)) = box27031_3_gram12_run0 := by decide +kernel

private theorem box27031_3_gram12_run : box27031_3_gram11_left.bind (run row27031Orientation.signs 1 0x7194) = box27031_3_gram12_run0 :=
  box27031_3_gram12_run0_eq

private def box27031_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram12_run0 0 0 0 10 (-181466884868839) false).map Grid.toRows)
private def box27031_3_gram12_left : Option (Grid 12) := box27031_3_gram12_leftRows.map Grid.ofRows
private theorem box27031_3_gram12_left_eq : splitChild? row27031Orientation.signs box27031_3_gram12_run0 0 0 0 10 (-181466884868839) false = box27031_3_gram12_left := by decide +kernel

private def box27031_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram12_run0 0 0 0 10 (-181466884868839) true).map Grid.toRows)
private def box27031_3_gram12_right : Option (Grid 12) := box27031_3_gram12_rightRows.map Grid.ofRows
private theorem box27031_3_gram12_right_eq : splitChild? row27031Orientation.signs box27031_3_gram12_run0 0 0 0 10 (-181466884868839) true = box27031_3_gram12_right := by decide +kernel

private def box27031_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram12_left.bind (run row27031Orientation.signs 1 0xa210))).map Grid.toRows)
private def box27031_3_gram13_run0 : Option (Grid 12) := box27031_3_gram13_run0Rows.map Grid.ofRows
private theorem box27031_3_gram13_run0_eq : (box27031_3_gram12_left.bind (run row27031Orientation.signs 1 0xa210)) = box27031_3_gram13_run0 := by decide +kernel

private theorem box27031_3_gram13_run : box27031_3_gram12_left.bind (run row27031Orientation.signs 1 0xa210) = box27031_3_gram13_run0 :=
  box27031_3_gram13_run0_eq

def box27031_3_gram13 : Tree 12 := .close 1 0xa210
private theorem box27031_3_gram13_checked : box27031_3_gram13.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram12_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram13_run (by decide +kernel)

private def box27031_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram12_right.bind (run row27031Orientation.signs 2 0xa410a310))).map Grid.toRows)
private def box27031_3_gram14_run0 : Option (Grid 12) := box27031_3_gram14_run0Rows.map Grid.ofRows
private theorem box27031_3_gram14_run0_eq : (box27031_3_gram12_right.bind (run row27031Orientation.signs 2 0xa410a310)) = box27031_3_gram14_run0 := by decide +kernel

private theorem box27031_3_gram14_run : box27031_3_gram12_right.bind (run row27031Orientation.signs 2 0xa410a310) = box27031_3_gram14_run0 :=
  box27031_3_gram14_run0_eq

private def box27031_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram14_run0 0 0 0 7 (87492275760242) false).map Grid.toRows)
private def box27031_3_gram14_left : Option (Grid 12) := box27031_3_gram14_leftRows.map Grid.ofRows
private theorem box27031_3_gram14_left_eq : splitChild? row27031Orientation.signs box27031_3_gram14_run0 0 0 0 7 (87492275760242) false = box27031_3_gram14_left := by decide +kernel

private def box27031_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram14_run0 0 0 0 7 (87492275760242) true).map Grid.toRows)
private def box27031_3_gram14_right : Option (Grid 12) := box27031_3_gram14_rightRows.map Grid.ofRows
private theorem box27031_3_gram14_right_eq : splitChild? row27031Orientation.signs box27031_3_gram14_run0 0 0 0 7 (87492275760242) true = box27031_3_gram14_right := by decide +kernel

private def box27031_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram14_left.bind (run row27031Orientation.signs 17 0x70424270421021433240213042313240213042313250213052a742a775a032a0a270))).map Grid.toRows)
private def box27031_3_gram15_run0 : Option (Grid 12) := box27031_3_gram15_run0Rows.map Grid.ofRows
private theorem box27031_3_gram15_run0_eq : (box27031_3_gram14_left.bind (run row27031Orientation.signs 17 0x70424270421021433240213042313240213042313250213052a742a775a032a0a270)) = box27031_3_gram15_run0 := by decide +kernel

private theorem box27031_3_gram15_run : box27031_3_gram14_left.bind (run row27031Orientation.signs 17 0x70424270421021433240213042313240213042313250213052a742a775a032a0a270) = box27031_3_gram15_run0 :=
  box27031_3_gram15_run0_eq

def box27031_3_gram15 : Tree 12 := .close 17 0x70424270421021433240213042313240213042313250213052a742a775a032a0a270
private theorem box27031_3_gram15_checked : box27031_3_gram15.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram14_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram15_run (by decide +kernel)

private def box27031_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram14_right.bind (run row27031Orientation.signs 12 0x4231a430a1302130a32042a7917432a0a370a27071407320))).map Grid.toRows)
private def box27031_3_gram16_run0 : Option (Grid 12) := box27031_3_gram16_run0Rows.map Grid.ofRows
private theorem box27031_3_gram16_run0_eq : (box27031_3_gram14_right.bind (run row27031Orientation.signs 12 0x4231a430a1302130a32042a7917432a0a370a27071407320)) = box27031_3_gram16_run0 := by decide +kernel

private theorem box27031_3_gram16_run : box27031_3_gram14_right.bind (run row27031Orientation.signs 12 0x4231a430a1302130a32042a7917432a0a370a27071407320) = box27031_3_gram16_run0 :=
  box27031_3_gram16_run0_eq

private def box27031_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram16_run0 0 0 4 7 (-181710956565045) false).map Grid.toRows)
private def box27031_3_gram16_left : Option (Grid 12) := box27031_3_gram16_leftRows.map Grid.ofRows
private theorem box27031_3_gram16_left_eq : splitChild? row27031Orientation.signs box27031_3_gram16_run0 0 0 4 7 (-181710956565045) false = box27031_3_gram16_left := by decide +kernel

private def box27031_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram16_run0 0 0 4 7 (-181710956565045) true).map Grid.toRows)
private def box27031_3_gram16_right : Option (Grid 12) := box27031_3_gram16_rightRows.map Grid.ofRows
private theorem box27031_3_gram16_right_eq : splitChild? row27031Orientation.signs box27031_3_gram16_run0 0 0 4 7 (-181710956565045) true = box27031_3_gram16_right := by decide +kernel

private def box27031_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram16_left.bind (run row27031Orientation.signs 21 0x1093914390439372907292a1a9719071a9419341734173a0a3403240714042a791a7a49771949174a971))).map Grid.toRows)
private def box27031_3_gram17_run0 : Option (Grid 12) := box27031_3_gram17_run0Rows.map Grid.ofRows
private theorem box27031_3_gram17_run0_eq : (box27031_3_gram16_left.bind (run row27031Orientation.signs 21 0x1093914390439372907292a1a9719071a9419341734173a0a3403240714042a791a7a49771949174a971)) = box27031_3_gram17_run0 := by decide +kernel

private theorem box27031_3_gram17_run : box27031_3_gram16_left.bind (run row27031Orientation.signs 21 0x1093914390439372907292a1a9719071a9419341734173a0a3403240714042a791a7a49771949174a971) = box27031_3_gram17_run0 :=
  box27031_3_gram17_run0_eq

def box27031_3_gram17 : Tree 12 := .close 21 0x1093914390439372907292a1a9719071a9419341734173a0a3403240714042a791a7a49771949174a971
private theorem box27031_3_gram17_checked : box27031_3_gram17.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram16_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram17_run (by decide +kernel)

private def box27031_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram16_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_3_gram18_run0 : Option (Grid 12) := box27031_3_gram18_run0Rows.map Grid.ofRows
private theorem box27031_3_gram18_run0_eq : (box27031_3_gram16_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_3_gram18_run0 := by decide +kernel

private theorem box27031_3_gram18_run : box27031_3_gram16_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_3_gram18_run0 :=
  box27031_3_gram18_run0_eq

def box27031_3_gram18 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_3_gram18_checked : box27031_3_gram18.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram16_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram18_run (by decide +kernel)

def box27031_3_gram16 : Tree 12 := .split 12 0x4231a430a1302130a32042a7917432a0a370a27071407320 4 7 (-181710956565045) box27031_3_gram17 box27031_3_gram18
private theorem box27031_3_gram16_checked : box27031_3_gram16.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram14_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram16_run box27031_3_gram16_left_eq box27031_3_gram16_right_eq box27031_3_gram17_checked box27031_3_gram18_checked

def box27031_3_gram14 : Tree 12 := .split 2 0xa410a310 0 7 (87492275760242) box27031_3_gram15 box27031_3_gram16
private theorem box27031_3_gram14_checked : box27031_3_gram14.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram12_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram14_run box27031_3_gram14_left_eq box27031_3_gram14_right_eq box27031_3_gram15_checked box27031_3_gram16_checked

def box27031_3_gram12 : Tree 12 := .split 1 0x7194 0 10 (-181466884868839) box27031_3_gram13 box27031_3_gram14
private theorem box27031_3_gram12_checked : box27031_3_gram12.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram11_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram12_run box27031_3_gram12_left_eq box27031_3_gram12_right_eq box27031_3_gram13_checked box27031_3_gram14_checked

private def box27031_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram11_right.bind (run row27031Orientation.signs 11 0x7420421021433240423142302130325052a742a77540))).map Grid.toRows)
private def box27031_3_gram19_run0 : Option (Grid 12) := box27031_3_gram19_run0Rows.map Grid.ofRows
private theorem box27031_3_gram19_run0_eq : (box27031_3_gram11_right.bind (run row27031Orientation.signs 11 0x7420421021433240423142302130325052a742a77540)) = box27031_3_gram19_run0 := by decide +kernel

private theorem box27031_3_gram19_run : box27031_3_gram11_right.bind (run row27031Orientation.signs 11 0x7420421021433240423142302130325052a742a77540) = box27031_3_gram19_run0 :=
  box27031_3_gram19_run0_eq

def box27031_3_gram19 : Tree 12 := .close 11 0x7420421021433240423142302130325052a742a77540
private theorem box27031_3_gram19_checked : box27031_3_gram19.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram11_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram19_run (by decide +kernel)

def box27031_3_gram11 : Tree 12 := .split 1 0xa270 4 7 (-158156286363845) box27031_3_gram12 box27031_3_gram19
private theorem box27031_3_gram11_checked : box27031_3_gram11.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram5_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram11_run box27031_3_gram11_left_eq box27031_3_gram11_right_eq box27031_3_gram12_checked box27031_3_gram19_checked

def box27031_3_gram5 : Tree 12 := .split 6 0x75a0541050a1a130a320a410 0 7 (63937605559042) box27031_3_gram6 box27031_3_gram11
private theorem box27031_3_gram5_checked : box27031_3_gram5.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram4_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram5_run box27031_3_gram5_left_eq box27031_3_gram5_right_eq box27031_3_gram6_checked box27031_3_gram11_checked

private theorem box27031_3_gram20_run : box27031_3_gram4_right.bind (run row27031Orientation.signs 0 0x0) = box27031_3_gram4_right :=
  run_from_zero row27031Orientation.signs 0 box27031_3_gram4_right

private def box27031_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram4_right 0 0 0 7 (63937605559042) false).map Grid.toRows)
private def box27031_3_gram20_left : Option (Grid 12) := box27031_3_gram20_leftRows.map Grid.ofRows
private theorem box27031_3_gram20_left_eq : splitChild? row27031Orientation.signs box27031_3_gram4_right 0 0 0 7 (63937605559042) false = box27031_3_gram20_left := by decide +kernel

private def box27031_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram4_right 0 0 0 7 (63937605559042) true).map Grid.toRows)
private def box27031_3_gram20_right : Option (Grid 12) := box27031_3_gram20_rightRows.map Grid.ofRows
private theorem box27031_3_gram20_right_eq : splitChild? row27031Orientation.signs box27031_3_gram4_right 0 0 0 7 (63937605559042) true = box27031_3_gram20_right := by decide +kernel

private def box27031_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram20_left.bind (run row27031Orientation.signs 1 0x50a7))).map Grid.toRows)
private def box27031_3_gram21_run0 : Option (Grid 12) := box27031_3_gram21_run0Rows.map Grid.ofRows
private theorem box27031_3_gram21_run0_eq : (box27031_3_gram20_left.bind (run row27031Orientation.signs 1 0x50a7)) = box27031_3_gram21_run0 := by decide +kernel

private theorem box27031_3_gram21_run : box27031_3_gram20_left.bind (run row27031Orientation.signs 1 0x50a7) = box27031_3_gram21_run0 :=
  box27031_3_gram21_run0_eq

private def box27031_3_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram21_run0 0 0 4 7 (-158156286363845) false).map Grid.toRows)
private def box27031_3_gram21_left : Option (Grid 12) := box27031_3_gram21_leftRows.map Grid.ofRows
private theorem box27031_3_gram21_left_eq : splitChild? row27031Orientation.signs box27031_3_gram21_run0 0 0 4 7 (-158156286363845) false = box27031_3_gram21_left := by decide +kernel

private def box27031_3_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram21_run0 0 0 4 7 (-158156286363845) true).map Grid.toRows)
private def box27031_3_gram21_right : Option (Grid 12) := box27031_3_gram21_rightRows.map Grid.ofRows
private theorem box27031_3_gram21_right_eq : splitChild? row27031Orientation.signs box27031_3_gram21_run0 0 0 4 7 (-158156286363845) true = box27031_3_gram21_right := by decide +kernel

private def box27031_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram21_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_3_gram22_run0 : Option (Grid 12) := box27031_3_gram22_run0Rows.map Grid.ofRows
private theorem box27031_3_gram22_run0_eq : (box27031_3_gram21_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_3_gram22_run0 := by decide +kernel

private theorem box27031_3_gram22_run : box27031_3_gram21_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_3_gram22_run0 :=
  box27031_3_gram22_run0_eq

private def box27031_3_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram22_run0 0 0 0 10 (-133869401074027) false).map Grid.toRows)
private def box27031_3_gram22_left : Option (Grid 12) := box27031_3_gram22_leftRows.map Grid.ofRows
private theorem box27031_3_gram22_left_eq : splitChild? row27031Orientation.signs box27031_3_gram22_run0 0 0 0 10 (-133869401074027) false = box27031_3_gram22_left := by decide +kernel

private def box27031_3_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram22_run0 0 0 0 10 (-133869401074027) true).map Grid.toRows)
private def box27031_3_gram22_right : Option (Grid 12) := box27031_3_gram22_rightRows.map Grid.ofRows
private theorem box27031_3_gram22_right_eq : splitChild? row27031Orientation.signs box27031_3_gram22_run0 0 0 0 10 (-133869401074027) true = box27031_3_gram22_right := by decide +kernel

private def box27031_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram22_left.bind (run row27031Orientation.signs 1 0xa130))).map Grid.toRows)
private def box27031_3_gram23_run0 : Option (Grid 12) := box27031_3_gram23_run0Rows.map Grid.ofRows
private theorem box27031_3_gram23_run0_eq : (box27031_3_gram22_left.bind (run row27031Orientation.signs 1 0xa130)) = box27031_3_gram23_run0 := by decide +kernel

private theorem box27031_3_gram23_run : box27031_3_gram22_left.bind (run row27031Orientation.signs 1 0xa130) = box27031_3_gram23_run0 :=
  box27031_3_gram23_run0_eq

private def box27031_3_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram23_run0 0 0 0 7 (40382935357842) false).map Grid.toRows)
private def box27031_3_gram23_left : Option (Grid 12) := box27031_3_gram23_leftRows.map Grid.ofRows
private theorem box27031_3_gram23_left_eq : splitChild? row27031Orientation.signs box27031_3_gram23_run0 0 0 0 7 (40382935357842) false = box27031_3_gram23_left := by decide +kernel

private def box27031_3_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram23_run0 0 0 0 7 (40382935357842) true).map Grid.toRows)
private def box27031_3_gram23_right : Option (Grid 12) := box27031_3_gram23_rightRows.map Grid.ofRows
private theorem box27031_3_gram23_right_eq : splitChild? row27031Orientation.signs box27031_3_gram23_run0 0 0 0 7 (40382935357842) true = box27031_3_gram23_right := by decide +kernel

private def box27031_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram23_left.bind (run row27031Orientation.signs 32 0x52a742a750a7507242507540a43075205420541052a742a750a75072a35232507540a4307520542052a742a750a75072a35232507540a4307520541050a75072a352325075407520541052a750a7507275407520541050a7507275407520541050a7507275407520541050a7507275407520541050a775407520541050a775407520541050a775407520541050a775a0a270))).map Grid.toRows)
private def box27031_3_gram24_run0 : Option (Grid 12) := box27031_3_gram24_run0Rows.map Grid.ofRows
private theorem box27031_3_gram24_run0_eq : (box27031_3_gram23_left.bind (run row27031Orientation.signs 32 0x52a742a750a7507242507540a43075205420541052a742a750a75072a35232507540a4307520542052a742a750a75072a35232507540a4307520541050a75072a352325075407520541052a750a7507275407520541050a7507275407520541050a7507275407520541050a7507275407520541050a775407520541050a775407520541050a775407520541050a775a0a270)) = box27031_3_gram24_run0 := by decide +kernel

private def box27031_3_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram24_run0.bind (run row27031Orientation.signs 32 0x52a742a750a7507242507540a43075205420541052a742a750a75072a35232507540a4307520542052a742a750a75072a35232507540a4307520541050a75072a352325075407520541052a750a750727540))).map Grid.toRows)
private def box27031_3_gram24_run32 : Option (Grid 12) := box27031_3_gram24_run32Rows.map Grid.ofRows
private theorem box27031_3_gram24_run32_eq : (box27031_3_gram24_run0.bind (run row27031Orientation.signs 32 0x52a742a750a7507242507540a43075205420541052a742a750a75072a35232507540a4307520542052a742a750a75072a35232507540a4307520541050a75072a352325075407520541052a750a750727540)) = box27031_3_gram24_run32 := by decide +kernel

private def box27031_3_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram24_run32.bind (run row27031Orientation.signs 9 0x52a742a750a7507242507540a43075205420))).map Grid.toRows)
private def box27031_3_gram24_run64 : Option (Grid 12) := box27031_3_gram24_run64Rows.map Grid.ofRows
private theorem box27031_3_gram24_run64_eq : (box27031_3_gram24_run32.bind (run row27031Orientation.signs 9 0x52a742a750a7507242507540a43075205420)) = box27031_3_gram24_run64 := by decide +kernel

private theorem box27031_3_gram24_run : box27031_3_gram23_left.bind (run row27031Orientation.signs 73 0x52a742a750a7507242507540a43075205420541052a742a750a75072a35232507540a4307520542052a742a750a75072a35232507540a4307520541050a75072a352325075407520541052a750a7507275407520541050a7507275407520541050a7507275407520541050a7507275407520541050a775407520541050a775407520541050a775407520541050a775a0a270) = box27031_3_gram24_run64 :=
  run_from_eq row27031Orientation.signs 32 41 0x52a742a750a7507242507540a43075205420541052a742a750a75072a35232507540a4307520542052a742a750a75072a35232507540a4307520541050a75072a352325075407520541052a750a7507275407520541050a7507275407520541050a7507275407520541050a7507275407520541050a775407520541050a775407520541050a775407520541050a775a0a270 box27031_3_gram24_run0_eq (run_from_eq row27031Orientation.signs 32 9 0x52a742a750a7507242507540a43075205420541052a742a750a75072a35232507540a4307520542052a742a750a75072a35232507540a4307520541050a75072a352325075407520541052a750a750727540 box27031_3_gram24_run32_eq (box27031_3_gram24_run64_eq))

private def box27031_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram24_run64 0 0 4 7 (-181710956565045) false).map Grid.toRows)
private def box27031_3_gram24_left : Option (Grid 12) := box27031_3_gram24_leftRows.map Grid.ofRows
private theorem box27031_3_gram24_left_eq : splitChild? row27031Orientation.signs box27031_3_gram24_run64 0 0 4 7 (-181710956565045) false = box27031_3_gram24_left := by decide +kernel

private def box27031_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram24_run64 0 0 4 7 (-181710956565045) true).map Grid.toRows)
private def box27031_3_gram24_right : Option (Grid 12) := box27031_3_gram24_rightRows.map Grid.ofRows
private theorem box27031_3_gram24_right_eq : splitChild? row27031Orientation.signs box27031_3_gram24_run64 0 0 4 7 (-181710956565045) true = box27031_3_gram24_right := by decide +kernel

private def box27031_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram24_left.bind (run row27031Orientation.signs 3 0x547054205410))).map Grid.toRows)
private def box27031_3_gram25_run0 : Option (Grid 12) := box27031_3_gram25_run0Rows.map Grid.ofRows
private theorem box27031_3_gram25_run0_eq : (box27031_3_gram24_left.bind (run row27031Orientation.signs 3 0x547054205410)) = box27031_3_gram25_run0 := by decide +kernel

private theorem box27031_3_gram25_run : box27031_3_gram24_left.bind (run row27031Orientation.signs 3 0x547054205410) = box27031_3_gram25_run0 :=
  box27031_3_gram25_run0_eq

def box27031_3_gram25 : Tree 12 := .close 3 0x547054205410
private theorem box27031_3_gram25_checked : box27031_3_gram25.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram24_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram25_run (by decide +kernel)

private def box27031_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram24_right.bind (run row27031Orientation.signs 4 0x7540752054205410))).map Grid.toRows)
private def box27031_3_gram26_run0 : Option (Grid 12) := box27031_3_gram26_run0Rows.map Grid.ofRows
private theorem box27031_3_gram26_run0_eq : (box27031_3_gram24_right.bind (run row27031Orientation.signs 4 0x7540752054205410)) = box27031_3_gram26_run0 := by decide +kernel

private theorem box27031_3_gram26_run : box27031_3_gram24_right.bind (run row27031Orientation.signs 4 0x7540752054205410) = box27031_3_gram26_run0 :=
  box27031_3_gram26_run0_eq

def box27031_3_gram26 : Tree 12 := .close 4 0x7540752054205410
private theorem box27031_3_gram26_checked : box27031_3_gram26.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram24_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram26_run (by decide +kernel)

def box27031_3_gram24 : Tree 12 := .split 73 0x52a742a750a7507242507540a43075205420541052a742a750a75072a35232507540a4307520542052a742a750a75072a35232507540a4307520541050a75072a352325075407520541052a750a7507275407520541050a7507275407520541050a7507275407520541050a7507275407520541050a775407520541050a775407520541050a775407520541050a775a0a270 4 7 (-181710956565045) box27031_3_gram25 box27031_3_gram26
private theorem box27031_3_gram24_checked : box27031_3_gram24.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram23_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram24_run box27031_3_gram24_left_eq box27031_3_gram24_right_eq box27031_3_gram25_checked box27031_3_gram26_checked

private def box27031_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram23_right.bind (run row27031Orientation.signs 6 0x9072934192a79174a2707140))).map Grid.toRows)
private def box27031_3_gram27_run0 : Option (Grid 12) := box27031_3_gram27_run0Rows.map Grid.ofRows
private theorem box27031_3_gram27_run0_eq : (box27031_3_gram23_right.bind (run row27031Orientation.signs 6 0x9072934192a79174a2707140)) = box27031_3_gram27_run0 := by decide +kernel

private theorem box27031_3_gram27_run : box27031_3_gram23_right.bind (run row27031Orientation.signs 6 0x9072934192a79174a2707140) = box27031_3_gram27_run0 :=
  box27031_3_gram27_run0_eq

private def box27031_3_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram27_run0 0 0 4 7 (-181710956565045) false).map Grid.toRows)
private def box27031_3_gram27_left : Option (Grid 12) := box27031_3_gram27_leftRows.map Grid.ofRows
private theorem box27031_3_gram27_left_eq : splitChild? row27031Orientation.signs box27031_3_gram27_run0 0 0 4 7 (-181710956565045) false = box27031_3_gram27_left := by decide +kernel

private def box27031_3_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram27_run0 0 0 4 7 (-181710956565045) true).map Grid.toRows)
private def box27031_3_gram27_right : Option (Grid 12) := box27031_3_gram27_rightRows.map Grid.ofRows
private theorem box27031_3_gram27_right_eq : splitChild? row27031Orientation.signs box27031_3_gram27_run0 0 0 4 7 (-181710956565045) true = box27031_3_gram27_right := by decide +kernel

private def box27031_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram27_left.bind (run row27031Orientation.signs 8 0x90319170934071407194917490747140))).map Grid.toRows)
private def box27031_3_gram28_run0 : Option (Grid 12) := box27031_3_gram28_run0Rows.map Grid.ofRows
private theorem box27031_3_gram28_run0_eq : (box27031_3_gram27_left.bind (run row27031Orientation.signs 8 0x90319170934071407194917490747140)) = box27031_3_gram28_run0 := by decide +kernel

private theorem box27031_3_gram28_run : box27031_3_gram27_left.bind (run row27031Orientation.signs 8 0x90319170934071407194917490747140) = box27031_3_gram28_run0 :=
  box27031_3_gram28_run0_eq

def box27031_3_gram28 : Tree 12 := .close 8 0x90319170934071407194917490747140
private theorem box27031_3_gram28_checked : box27031_3_gram28.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram27_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram28_run (by decide +kernel)

private def box27031_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram27_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_3_gram29_run0 : Option (Grid 12) := box27031_3_gram29_run0Rows.map Grid.ofRows
private theorem box27031_3_gram29_run0_eq : (box27031_3_gram27_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_3_gram29_run0 := by decide +kernel

private theorem box27031_3_gram29_run : box27031_3_gram27_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_3_gram29_run0 :=
  box27031_3_gram29_run0_eq

def box27031_3_gram29 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_3_gram29_checked : box27031_3_gram29.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram27_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram29_run (by decide +kernel)

def box27031_3_gram27 : Tree 12 := .split 6 0x9072934192a79174a2707140 4 7 (-181710956565045) box27031_3_gram28 box27031_3_gram29
private theorem box27031_3_gram27_checked : box27031_3_gram27.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram23_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram27_run box27031_3_gram27_left_eq box27031_3_gram27_right_eq box27031_3_gram28_checked box27031_3_gram29_checked

def box27031_3_gram23 : Tree 12 := .split 1 0xa130 0 7 (40382935357842) box27031_3_gram24 box27031_3_gram27
private theorem box27031_3_gram23_checked : box27031_3_gram23.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram22_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram23_run box27031_3_gram23_left_eq box27031_3_gram23_right_eq box27031_3_gram24_checked box27031_3_gram27_checked

private def box27031_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram22_right.bind (run row27031Orientation.signs 1 0xa130))).map Grid.toRows)
private def box27031_3_gram30_run0 : Option (Grid 12) := box27031_3_gram30_run0Rows.map Grid.ofRows
private theorem box27031_3_gram30_run0_eq : (box27031_3_gram22_right.bind (run row27031Orientation.signs 1 0xa130)) = box27031_3_gram30_run0 := by decide +kernel

private theorem box27031_3_gram30_run : box27031_3_gram22_right.bind (run row27031Orientation.signs 1 0xa130) = box27031_3_gram30_run0 :=
  box27031_3_gram30_run0_eq

private def box27031_3_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram30_run0 0 0 0 7 (40382935357842) false).map Grid.toRows)
private def box27031_3_gram30_left : Option (Grid 12) := box27031_3_gram30_leftRows.map Grid.ofRows
private theorem box27031_3_gram30_left_eq : splitChild? row27031Orientation.signs box27031_3_gram30_run0 0 0 0 7 (40382935357842) false = box27031_3_gram30_left := by decide +kernel

private def box27031_3_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram30_run0 0 0 0 7 (40382935357842) true).map Grid.toRows)
private def box27031_3_gram30_right : Option (Grid 12) := box27031_3_gram30_rightRows.map Grid.ofRows
private theorem box27031_3_gram30_right_eq : splitChild? row27031Orientation.signs box27031_3_gram30_run0 0 0 0 7 (40382935357842) true = box27031_3_gram30_right := by decide +kernel

private def box27031_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram30_left.bind (run row27031Orientation.signs 4 0x87a080a787a090a7))).map Grid.toRows)
private def box27031_3_gram31_run0 : Option (Grid 12) := box27031_3_gram31_run0Rows.map Grid.ofRows
private theorem box27031_3_gram31_run0_eq : (box27031_3_gram30_left.bind (run row27031Orientation.signs 4 0x87a080a787a090a7)) = box27031_3_gram31_run0 := by decide +kernel

private theorem box27031_3_gram31_run : box27031_3_gram30_left.bind (run row27031Orientation.signs 4 0x87a080a787a090a7) = box27031_3_gram31_run0 :=
  box27031_3_gram31_run0_eq

private def box27031_3_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram31_run0 0 0 4 7 (-181710956565045) false).map Grid.toRows)
private def box27031_3_gram31_left : Option (Grid 12) := box27031_3_gram31_leftRows.map Grid.ofRows
private theorem box27031_3_gram31_left_eq : splitChild? row27031Orientation.signs box27031_3_gram31_run0 0 0 4 7 (-181710956565045) false = box27031_3_gram31_left := by decide +kernel

private def box27031_3_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram31_run0 0 0 4 7 (-181710956565045) true).map Grid.toRows)
private def box27031_3_gram31_right : Option (Grid 12) := box27031_3_gram31_rightRows.map Grid.ofRows
private theorem box27031_3_gram31_right_eq : splitChild? row27031Orientation.signs box27031_3_gram31_run0 0 0 4 7 (-181710956565045) true = box27031_3_gram31_right := by decide +kernel

private def box27031_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram31_left.bind (run row27031Orientation.signs 7 0x9031917093407140719491749074))).map Grid.toRows)
private def box27031_3_gram32_run0 : Option (Grid 12) := box27031_3_gram32_run0Rows.map Grid.ofRows
private theorem box27031_3_gram32_run0_eq : (box27031_3_gram31_left.bind (run row27031Orientation.signs 7 0x9031917093407140719491749074)) = box27031_3_gram32_run0 := by decide +kernel

private theorem box27031_3_gram32_run : box27031_3_gram31_left.bind (run row27031Orientation.signs 7 0x9031917093407140719491749074) = box27031_3_gram32_run0 :=
  box27031_3_gram32_run0_eq

def box27031_3_gram32 : Tree 12 := .close 7 0x9031917093407140719491749074
private theorem box27031_3_gram32_checked : box27031_3_gram32.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram31_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram32_run (by decide +kernel)

private def box27031_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram31_right.bind (run row27031Orientation.signs 5 0x8074804384a0a4708470))).map Grid.toRows)
private def box27031_3_gram33_run0 : Option (Grid 12) := box27031_3_gram33_run0Rows.map Grid.ofRows
private theorem box27031_3_gram33_run0_eq : (box27031_3_gram31_right.bind (run row27031Orientation.signs 5 0x8074804384a0a4708470)) = box27031_3_gram33_run0 := by decide +kernel

private theorem box27031_3_gram33_run : box27031_3_gram31_right.bind (run row27031Orientation.signs 5 0x8074804384a0a4708470) = box27031_3_gram33_run0 :=
  box27031_3_gram33_run0_eq

def box27031_3_gram33 : Tree 12 := .close 5 0x8074804384a0a4708470
private theorem box27031_3_gram33_checked : box27031_3_gram33.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram31_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram33_run (by decide +kernel)

def box27031_3_gram31 : Tree 12 := .split 4 0x87a080a787a090a7 4 7 (-181710956565045) box27031_3_gram32 box27031_3_gram33
private theorem box27031_3_gram31_checked : box27031_3_gram31.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram30_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram31_run box27031_3_gram31_left_eq box27031_3_gram31_right_eq box27031_3_gram32_checked box27031_3_gram33_checked

private theorem box27031_3_gram34_run : box27031_3_gram30_right.bind (run row27031Orientation.signs 0 0x0) = box27031_3_gram30_right :=
  run_from_zero row27031Orientation.signs 0 box27031_3_gram30_right

private def box27031_3_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram30_right 0 0 4 7 (-181710956565045) false).map Grid.toRows)
private def box27031_3_gram34_left : Option (Grid 12) := box27031_3_gram34_leftRows.map Grid.ofRows
private theorem box27031_3_gram34_left_eq : splitChild? row27031Orientation.signs box27031_3_gram30_right 0 0 4 7 (-181710956565045) false = box27031_3_gram34_left := by decide +kernel

private def box27031_3_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram30_right 0 0 4 7 (-181710956565045) true).map Grid.toRows)
private def box27031_3_gram34_right : Option (Grid 12) := box27031_3_gram34_rightRows.map Grid.ofRows
private theorem box27031_3_gram34_right_eq : splitChild? row27031Orientation.signs box27031_3_gram30_right 0 0 4 7 (-181710956565045) true = box27031_3_gram34_right := by decide +kernel

private def box27031_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram34_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194))).map Grid.toRows)
private def box27031_3_gram35_run0 : Option (Grid 12) := box27031_3_gram35_run0Rows.map Grid.ofRows
private theorem box27031_3_gram35_run0_eq : (box27031_3_gram34_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194)) = box27031_3_gram35_run0 := by decide +kernel

private theorem box27031_3_gram35_run : box27031_3_gram34_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194) = box27031_3_gram35_run0 :=
  box27031_3_gram35_run0_eq

def box27031_3_gram35 : Tree 12 := .close 5 0xa471a4707140a4977194
private theorem box27031_3_gram35_checked : box27031_3_gram35.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram34_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram35_run (by decide +kernel)

private def box27031_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram34_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_3_gram36_run0 : Option (Grid 12) := box27031_3_gram36_run0Rows.map Grid.ofRows
private theorem box27031_3_gram36_run0_eq : (box27031_3_gram34_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_3_gram36_run0 := by decide +kernel

private theorem box27031_3_gram36_run : box27031_3_gram34_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_3_gram36_run0 :=
  box27031_3_gram36_run0_eq

def box27031_3_gram36 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_3_gram36_checked : box27031_3_gram36.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram34_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram36_run (by decide +kernel)

def box27031_3_gram34 : Tree 12 := .split 0 0x0 4 7 (-181710956565045) box27031_3_gram35 box27031_3_gram36
private theorem box27031_3_gram34_checked : box27031_3_gram34.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram30_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram34_run box27031_3_gram34_left_eq box27031_3_gram34_right_eq box27031_3_gram35_checked box27031_3_gram36_checked

def box27031_3_gram30 : Tree 12 := .split 1 0xa130 0 7 (40382935357842) box27031_3_gram31 box27031_3_gram34
private theorem box27031_3_gram30_checked : box27031_3_gram30.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram22_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram30_run box27031_3_gram30_left_eq box27031_3_gram30_right_eq box27031_3_gram31_checked box27031_3_gram34_checked

def box27031_3_gram22 : Tree 12 := .split 2 0xa4977194 0 10 (-133869401074027) box27031_3_gram23 box27031_3_gram30
private theorem box27031_3_gram22_checked : box27031_3_gram22.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram21_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram22_run box27031_3_gram22_left_eq box27031_3_gram22_right_eq box27031_3_gram23_checked box27031_3_gram30_checked

private def box27031_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram21_right.bind (run row27031Orientation.signs 1 0x4270))).map Grid.toRows)
private def box27031_3_gram37_run0 : Option (Grid 12) := box27031_3_gram37_run0Rows.map Grid.ofRows
private theorem box27031_3_gram37_run0_eq : (box27031_3_gram21_right.bind (run row27031Orientation.signs 1 0x4270)) = box27031_3_gram37_run0 := by decide +kernel

private theorem box27031_3_gram37_run : box27031_3_gram21_right.bind (run row27031Orientation.signs 1 0x4270) = box27031_3_gram37_run0 :=
  box27031_3_gram37_run0_eq

private def box27031_3_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram37_run0 0 0 0 10 (-133869401074027) false).map Grid.toRows)
private def box27031_3_gram37_left : Option (Grid 12) := box27031_3_gram37_leftRows.map Grid.ofRows
private theorem box27031_3_gram37_left_eq : splitChild? row27031Orientation.signs box27031_3_gram37_run0 0 0 0 10 (-133869401074027) false = box27031_3_gram37_left := by decide +kernel

private def box27031_3_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram37_run0 0 0 0 10 (-133869401074027) true).map Grid.toRows)
private def box27031_3_gram37_right : Option (Grid 12) := box27031_3_gram37_rightRows.map Grid.ofRows
private theorem box27031_3_gram37_right_eq : splitChild? row27031Orientation.signs box27031_3_gram37_run0 0 0 0 10 (-133869401074027) true = box27031_3_gram37_right := by decide +kernel

private def box27031_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram37_left.bind (run row27031Orientation.signs 18 0x432132402140213042a721434231a47032502130a42052a742a750a775a032a0a270a410))).map Grid.toRows)
private def box27031_3_gram38_run0 : Option (Grid 12) := box27031_3_gram38_run0Rows.map Grid.ofRows
private theorem box27031_3_gram38_run0_eq : (box27031_3_gram37_left.bind (run row27031Orientation.signs 18 0x432132402140213042a721434231a47032502130a42052a742a750a775a032a0a270a410)) = box27031_3_gram38_run0 := by decide +kernel

private theorem box27031_3_gram38_run : box27031_3_gram37_left.bind (run row27031Orientation.signs 18 0x432132402140213042a721434231a47032502130a42052a742a750a775a032a0a270a410) = box27031_3_gram38_run0 :=
  box27031_3_gram38_run0_eq

def box27031_3_gram38 : Tree 12 := .close 18 0x432132402140213042a721434231a47032502130a42052a742a750a775a032a0a270a410
private theorem box27031_3_gram38_checked : box27031_3_gram38.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram37_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram38_run (by decide +kernel)

private def box27031_3_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram37_right.bind (run row27031Orientation.signs 6 0x87a080a787a0a270a130a410))).map Grid.toRows)
private def box27031_3_gram39_run0 : Option (Grid 12) := box27031_3_gram39_run0Rows.map Grid.ofRows
private theorem box27031_3_gram39_run0_eq : (box27031_3_gram37_right.bind (run row27031Orientation.signs 6 0x87a080a787a0a270a130a410)) = box27031_3_gram39_run0 := by decide +kernel

private theorem box27031_3_gram39_run : box27031_3_gram37_right.bind (run row27031Orientation.signs 6 0x87a080a787a0a270a130a410) = box27031_3_gram39_run0 :=
  box27031_3_gram39_run0_eq

private def box27031_3_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram39_run0 0 0 4 7 (-134601616162645) false).map Grid.toRows)
private def box27031_3_gram39_left : Option (Grid 12) := box27031_3_gram39_leftRows.map Grid.ofRows
private theorem box27031_3_gram39_left_eq : splitChild? row27031Orientation.signs box27031_3_gram39_run0 0 0 4 7 (-134601616162645) false = box27031_3_gram39_left := by decide +kernel

private def box27031_3_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram39_run0 0 0 4 7 (-134601616162645) true).map Grid.toRows)
private def box27031_3_gram39_right : Option (Grid 12) := box27031_3_gram39_rightRows.map Grid.ofRows
private theorem box27031_3_gram39_right_eq : splitChild? row27031Orientation.signs box27031_3_gram39_run0 0 0 4 7 (-134601616162645) true = box27031_3_gram39_right := by decide +kernel

private def box27031_3_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram39_left.bind (run row27031Orientation.signs 11 0x7130731071a4a174734173a0a470a42042a7a4977194))).map Grid.toRows)
private def box27031_3_gram40_run0 : Option (Grid 12) := box27031_3_gram40_run0Rows.map Grid.ofRows
private theorem box27031_3_gram40_run0_eq : (box27031_3_gram39_left.bind (run row27031Orientation.signs 11 0x7130731071a4a174734173a0a470a42042a7a4977194)) = box27031_3_gram40_run0 := by decide +kernel

private theorem box27031_3_gram40_run : box27031_3_gram39_left.bind (run row27031Orientation.signs 11 0x7130731071a4a174734173a0a470a42042a7a4977194) = box27031_3_gram40_run0 :=
  box27031_3_gram40_run0_eq

def box27031_3_gram40 : Tree 12 := .close 11 0x7130731071a4a174734173a0a470a42042a7a4977194
private theorem box27031_3_gram40_checked : box27031_3_gram40.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram39_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram40_run (by decide +kernel)

private def box27031_3_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram39_right.bind (run row27031Orientation.signs 5 0x7084804384a0a4708470))).map Grid.toRows)
private def box27031_3_gram41_run0 : Option (Grid 12) := box27031_3_gram41_run0Rows.map Grid.ofRows
private theorem box27031_3_gram41_run0_eq : (box27031_3_gram39_right.bind (run row27031Orientation.signs 5 0x7084804384a0a4708470)) = box27031_3_gram41_run0 := by decide +kernel

private theorem box27031_3_gram41_run : box27031_3_gram39_right.bind (run row27031Orientation.signs 5 0x7084804384a0a4708470) = box27031_3_gram41_run0 :=
  box27031_3_gram41_run0_eq

def box27031_3_gram41 : Tree 12 := .close 5 0x7084804384a0a4708470
private theorem box27031_3_gram41_checked : box27031_3_gram41.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram39_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram41_run (by decide +kernel)

def box27031_3_gram39 : Tree 12 := .split 6 0x87a080a787a0a270a130a410 4 7 (-134601616162645) box27031_3_gram40 box27031_3_gram41
private theorem box27031_3_gram39_checked : box27031_3_gram39.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram37_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram39_run box27031_3_gram39_left_eq box27031_3_gram39_right_eq box27031_3_gram40_checked box27031_3_gram41_checked

def box27031_3_gram37 : Tree 12 := .split 1 0x4270 0 10 (-133869401074027) box27031_3_gram38 box27031_3_gram39
private theorem box27031_3_gram37_checked : box27031_3_gram37.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram21_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram37_run box27031_3_gram37_left_eq box27031_3_gram37_right_eq box27031_3_gram38_checked box27031_3_gram39_checked

def box27031_3_gram21 : Tree 12 := .split 1 0x50a7 4 7 (-158156286363845) box27031_3_gram22 box27031_3_gram37
private theorem box27031_3_gram21_checked : box27031_3_gram21.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram20_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram21_run box27031_3_gram21_left_eq box27031_3_gram21_right_eq box27031_3_gram22_checked box27031_3_gram37_checked

private def box27031_3_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram20_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_3_gram42_run0 : Option (Grid 12) := box27031_3_gram42_run0Rows.map Grid.ofRows
private theorem box27031_3_gram42_run0_eq : (box27031_3_gram20_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_3_gram42_run0 := by decide +kernel

private theorem box27031_3_gram42_run : box27031_3_gram20_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_3_gram42_run0 :=
  box27031_3_gram42_run0_eq

private def box27031_3_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram42_run0 0 0 4 7 (-158156286363845) false).map Grid.toRows)
private def box27031_3_gram42_left : Option (Grid 12) := box27031_3_gram42_leftRows.map Grid.ofRows
private theorem box27031_3_gram42_left_eq : splitChild? row27031Orientation.signs box27031_3_gram42_run0 0 0 4 7 (-158156286363845) false = box27031_3_gram42_left := by decide +kernel

private def box27031_3_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram42_run0 0 0 4 7 (-158156286363845) true).map Grid.toRows)
private def box27031_3_gram42_right : Option (Grid 12) := box27031_3_gram42_rightRows.map Grid.ofRows
private theorem box27031_3_gram42_right_eq : splitChild? row27031Orientation.signs box27031_3_gram42_run0 0 0 4 7 (-158156286363845) true = box27031_3_gram42_right := by decide +kernel

private def box27031_3_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram42_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_3_gram43_run0 : Option (Grid 12) := box27031_3_gram43_run0Rows.map Grid.ofRows
private theorem box27031_3_gram43_run0_eq : (box27031_3_gram42_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_3_gram43_run0 := by decide +kernel

private theorem box27031_3_gram43_run : box27031_3_gram42_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_3_gram43_run0 :=
  box27031_3_gram43_run0_eq

private def box27031_3_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram43_run0 0 0 0 10 (-133869401074027) false).map Grid.toRows)
private def box27031_3_gram43_left : Option (Grid 12) := box27031_3_gram43_leftRows.map Grid.ofRows
private theorem box27031_3_gram43_left_eq : splitChild? row27031Orientation.signs box27031_3_gram43_run0 0 0 0 10 (-133869401074027) false = box27031_3_gram43_left := by decide +kernel

private def box27031_3_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram43_run0 0 0 0 10 (-133869401074027) true).map Grid.toRows)
private def box27031_3_gram43_right : Option (Grid 12) := box27031_3_gram43_rightRows.map Grid.ofRows
private theorem box27031_3_gram43_right_eq : splitChild? row27031Orientation.signs box27031_3_gram43_run0 0 0 0 10 (-133869401074027) true = box27031_3_gram43_right := by decide +kernel

private def box27031_3_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram43_left.bind (run row27031Orientation.signs 1 0xa340))).map Grid.toRows)
private def box27031_3_gram44_run0 : Option (Grid 12) := box27031_3_gram44_run0Rows.map Grid.ofRows
private theorem box27031_3_gram44_run0_eq : (box27031_3_gram43_left.bind (run row27031Orientation.signs 1 0xa340)) = box27031_3_gram44_run0 := by decide +kernel

private theorem box27031_3_gram44_run : box27031_3_gram43_left.bind (run row27031Orientation.signs 1 0xa340) = box27031_3_gram44_run0 :=
  box27031_3_gram44_run0_eq

private def box27031_3_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram44_run0 0 0 0 7 (87492275760242) false).map Grid.toRows)
private def box27031_3_gram44_left : Option (Grid 12) := box27031_3_gram44_leftRows.map Grid.ofRows
private theorem box27031_3_gram44_left_eq : splitChild? row27031Orientation.signs box27031_3_gram44_run0 0 0 0 7 (87492275760242) false = box27031_3_gram44_left := by decide +kernel

private def box27031_3_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram44_run0 0 0 0 7 (87492275760242) true).map Grid.toRows)
private def box27031_3_gram44_right : Option (Grid 12) := box27031_3_gram44_rightRows.map Grid.ofRows
private theorem box27031_3_gram44_right_eq : splitChild? row27031Orientation.signs box27031_3_gram44_run0 0 0 0 7 (87492275760242) true = box27031_3_gram44_right := by decide +kernel

private def box27031_3_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram44_left.bind (run row27031Orientation.signs 3 0xa130a320a270))).map Grid.toRows)
private def box27031_3_gram45_run0 : Option (Grid 12) := box27031_3_gram45_run0Rows.map Grid.ofRows
private theorem box27031_3_gram45_run0_eq : (box27031_3_gram44_left.bind (run row27031Orientation.signs 3 0xa130a320a270)) = box27031_3_gram45_run0 := by decide +kernel

private theorem box27031_3_gram45_run : box27031_3_gram44_left.bind (run row27031Orientation.signs 3 0xa130a320a270) = box27031_3_gram45_run0 :=
  box27031_3_gram45_run0_eq

private def box27031_3_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram45_run0 0 0 4 7 (-181710956565045) false).map Grid.toRows)
private def box27031_3_gram45_left : Option (Grid 12) := box27031_3_gram45_leftRows.map Grid.ofRows
private theorem box27031_3_gram45_left_eq : splitChild? row27031Orientation.signs box27031_3_gram45_run0 0 0 4 7 (-181710956565045) false = box27031_3_gram45_left := by decide +kernel

private def box27031_3_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram45_run0 0 0 4 7 (-181710956565045) true).map Grid.toRows)
private def box27031_3_gram45_right : Option (Grid 12) := box27031_3_gram45_rightRows.map Grid.ofRows
private theorem box27031_3_gram45_right_eq : splitChild? row27031Orientation.signs box27031_3_gram45_run0 0 0 4 7 (-181710956565045) true = box27031_3_gram45_right := by decide +kernel

private def box27031_3_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram45_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194))).map Grid.toRows)
private def box27031_3_gram46_run0 : Option (Grid 12) := box27031_3_gram46_run0Rows.map Grid.ofRows
private theorem box27031_3_gram46_run0_eq : (box27031_3_gram45_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194)) = box27031_3_gram46_run0 := by decide +kernel

private theorem box27031_3_gram46_run : box27031_3_gram45_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194) = box27031_3_gram46_run0 :=
  box27031_3_gram46_run0_eq

def box27031_3_gram46 : Tree 12 := .close 5 0xa471a4707140a4977194
private theorem box27031_3_gram46_checked : box27031_3_gram46.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram45_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram46_run (by decide +kernel)

private def box27031_3_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram45_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_3_gram47_run0 : Option (Grid 12) := box27031_3_gram47_run0Rows.map Grid.ofRows
private theorem box27031_3_gram47_run0_eq : (box27031_3_gram45_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_3_gram47_run0 := by decide +kernel

private theorem box27031_3_gram47_run : box27031_3_gram45_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_3_gram47_run0 :=
  box27031_3_gram47_run0_eq

def box27031_3_gram47 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_3_gram47_checked : box27031_3_gram47.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram45_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram47_run (by decide +kernel)

def box27031_3_gram45 : Tree 12 := .split 3 0xa130a320a270 4 7 (-181710956565045) box27031_3_gram46 box27031_3_gram47
private theorem box27031_3_gram45_checked : box27031_3_gram45.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram44_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram45_run box27031_3_gram45_left_eq box27031_3_gram45_right_eq box27031_3_gram46_checked box27031_3_gram47_checked

private def box27031_3_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram44_right.bind (run row27031Orientation.signs 5 0x213032a0a130a320a270))).map Grid.toRows)
private def box27031_3_gram48_run0 : Option (Grid 12) := box27031_3_gram48_run0Rows.map Grid.ofRows
private theorem box27031_3_gram48_run0_eq : (box27031_3_gram44_right.bind (run row27031Orientation.signs 5 0x213032a0a130a320a270)) = box27031_3_gram48_run0 := by decide +kernel

private theorem box27031_3_gram48_run : box27031_3_gram44_right.bind (run row27031Orientation.signs 5 0x213032a0a130a320a270) = box27031_3_gram48_run0 :=
  box27031_3_gram48_run0_eq

private def box27031_3_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram48_run0 0 0 4 7 (-181710956565045) false).map Grid.toRows)
private def box27031_3_gram48_left : Option (Grid 12) := box27031_3_gram48_leftRows.map Grid.ofRows
private theorem box27031_3_gram48_left_eq : splitChild? row27031Orientation.signs box27031_3_gram48_run0 0 0 4 7 (-181710956565045) false = box27031_3_gram48_left := by decide +kernel

private def box27031_3_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram48_run0 0 0 4 7 (-181710956565045) true).map Grid.toRows)
private def box27031_3_gram48_right : Option (Grid 12) := box27031_3_gram48_rightRows.map Grid.ofRows
private theorem box27031_3_gram48_right_eq : splitChild? row27031Orientation.signs box27031_3_gram48_run0 0 0 4 7 (-181710956565045) true = box27031_3_gram48_right := by decide +kernel

private def box27031_3_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram48_left.bind (run row27031Orientation.signs 13 0x9130931091a79074907292a1a971907193417140719491747140))).map Grid.toRows)
private def box27031_3_gram49_run0 : Option (Grid 12) := box27031_3_gram49_run0Rows.map Grid.ofRows
private theorem box27031_3_gram49_run0_eq : (box27031_3_gram48_left.bind (run row27031Orientation.signs 13 0x9130931091a79074907292a1a971907193417140719491747140)) = box27031_3_gram49_run0 := by decide +kernel

private theorem box27031_3_gram49_run : box27031_3_gram48_left.bind (run row27031Orientation.signs 13 0x9130931091a79074907292a1a971907193417140719491747140) = box27031_3_gram49_run0 :=
  box27031_3_gram49_run0_eq

def box27031_3_gram49 : Tree 12 := .close 13 0x9130931091a79074907292a1a971907193417140719491747140
private theorem box27031_3_gram49_checked : box27031_3_gram49.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram48_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram49_run (by decide +kernel)

private def box27031_3_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram48_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_3_gram50_run0 : Option (Grid 12) := box27031_3_gram50_run0Rows.map Grid.ofRows
private theorem box27031_3_gram50_run0_eq : (box27031_3_gram48_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_3_gram50_run0 := by decide +kernel

private theorem box27031_3_gram50_run : box27031_3_gram48_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_3_gram50_run0 :=
  box27031_3_gram50_run0_eq

def box27031_3_gram50 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_3_gram50_checked : box27031_3_gram50.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram48_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram50_run (by decide +kernel)

def box27031_3_gram48 : Tree 12 := .split 5 0x213032a0a130a320a270 4 7 (-181710956565045) box27031_3_gram49 box27031_3_gram50
private theorem box27031_3_gram48_checked : box27031_3_gram48.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram44_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram48_run box27031_3_gram48_left_eq box27031_3_gram48_right_eq box27031_3_gram49_checked box27031_3_gram50_checked

def box27031_3_gram44 : Tree 12 := .split 1 0xa340 0 7 (87492275760242) box27031_3_gram45 box27031_3_gram48
private theorem box27031_3_gram44_checked : box27031_3_gram44.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram43_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram44_run box27031_3_gram44_left_eq box27031_3_gram44_right_eq box27031_3_gram45_checked box27031_3_gram48_checked

private def box27031_3_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram43_right.bind (run row27031Orientation.signs 1 0xa130))).map Grid.toRows)
private def box27031_3_gram51_run0 : Option (Grid 12) := box27031_3_gram51_run0Rows.map Grid.ofRows
private theorem box27031_3_gram51_run0_eq : (box27031_3_gram43_right.bind (run row27031Orientation.signs 1 0xa130)) = box27031_3_gram51_run0 := by decide +kernel

private theorem box27031_3_gram51_run : box27031_3_gram43_right.bind (run row27031Orientation.signs 1 0xa130) = box27031_3_gram51_run0 :=
  box27031_3_gram51_run0_eq

private def box27031_3_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram51_run0 0 0 0 7 (87492275760242) false).map Grid.toRows)
private def box27031_3_gram51_left : Option (Grid 12) := box27031_3_gram51_leftRows.map Grid.ofRows
private theorem box27031_3_gram51_left_eq : splitChild? row27031Orientation.signs box27031_3_gram51_run0 0 0 0 7 (87492275760242) false = box27031_3_gram51_left := by decide +kernel

private def box27031_3_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram51_run0 0 0 0 7 (87492275760242) true).map Grid.toRows)
private def box27031_3_gram51_right : Option (Grid 12) := box27031_3_gram51_rightRows.map Grid.ofRows
private theorem box27031_3_gram51_right_eq : splitChild? row27031Orientation.signs box27031_3_gram51_run0 0 0 0 7 (87492275760242) true = box27031_3_gram51_right := by decide +kernel

private theorem box27031_3_gram52_run : box27031_3_gram51_left.bind (run row27031Orientation.signs 0 0x0) = box27031_3_gram51_left :=
  run_from_zero row27031Orientation.signs 0 box27031_3_gram51_left

private def box27031_3_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram51_left 0 0 4 7 (-181710956565045) false).map Grid.toRows)
private def box27031_3_gram52_left : Option (Grid 12) := box27031_3_gram52_leftRows.map Grid.ofRows
private theorem box27031_3_gram52_left_eq : splitChild? row27031Orientation.signs box27031_3_gram51_left 0 0 4 7 (-181710956565045) false = box27031_3_gram52_left := by decide +kernel

private def box27031_3_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram51_left 0 0 4 7 (-181710956565045) true).map Grid.toRows)
private def box27031_3_gram52_right : Option (Grid 12) := box27031_3_gram52_rightRows.map Grid.ofRows
private theorem box27031_3_gram52_right_eq : splitChild? row27031Orientation.signs box27031_3_gram51_left 0 0 4 7 (-181710956565045) true = box27031_3_gram52_right := by decide +kernel

private def box27031_3_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram52_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194))).map Grid.toRows)
private def box27031_3_gram53_run0 : Option (Grid 12) := box27031_3_gram53_run0Rows.map Grid.ofRows
private theorem box27031_3_gram53_run0_eq : (box27031_3_gram52_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194)) = box27031_3_gram53_run0 := by decide +kernel

private theorem box27031_3_gram53_run : box27031_3_gram52_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194) = box27031_3_gram53_run0 :=
  box27031_3_gram53_run0_eq

def box27031_3_gram53 : Tree 12 := .close 5 0xa471a4707140a4977194
private theorem box27031_3_gram53_checked : box27031_3_gram53.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram52_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram53_run (by decide +kernel)

private def box27031_3_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram52_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_3_gram54_run0 : Option (Grid 12) := box27031_3_gram54_run0Rows.map Grid.ofRows
private theorem box27031_3_gram54_run0_eq : (box27031_3_gram52_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_3_gram54_run0 := by decide +kernel

private theorem box27031_3_gram54_run : box27031_3_gram52_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_3_gram54_run0 :=
  box27031_3_gram54_run0_eq

def box27031_3_gram54 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_3_gram54_checked : box27031_3_gram54.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram52_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram54_run (by decide +kernel)

def box27031_3_gram52 : Tree 12 := .split 0 0x0 4 7 (-181710956565045) box27031_3_gram53 box27031_3_gram54
private theorem box27031_3_gram52_checked : box27031_3_gram52.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram51_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram52_run box27031_3_gram52_left_eq box27031_3_gram52_right_eq box27031_3_gram53_checked box27031_3_gram54_checked

private def box27031_3_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram51_right.bind (run row27031Orientation.signs 3 0xa130a320a270))).map Grid.toRows)
private def box27031_3_gram55_run0 : Option (Grid 12) := box27031_3_gram55_run0Rows.map Grid.ofRows
private theorem box27031_3_gram55_run0_eq : (box27031_3_gram51_right.bind (run row27031Orientation.signs 3 0xa130a320a270)) = box27031_3_gram55_run0 := by decide +kernel

private theorem box27031_3_gram55_run : box27031_3_gram51_right.bind (run row27031Orientation.signs 3 0xa130a320a270) = box27031_3_gram55_run0 :=
  box27031_3_gram55_run0_eq

private def box27031_3_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram55_run0 0 0 4 7 (-181710956565045) false).map Grid.toRows)
private def box27031_3_gram55_left : Option (Grid 12) := box27031_3_gram55_leftRows.map Grid.ofRows
private theorem box27031_3_gram55_left_eq : splitChild? row27031Orientation.signs box27031_3_gram55_run0 0 0 4 7 (-181710956565045) false = box27031_3_gram55_left := by decide +kernel

private def box27031_3_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram55_run0 0 0 4 7 (-181710956565045) true).map Grid.toRows)
private def box27031_3_gram55_right : Option (Grid 12) := box27031_3_gram55_rightRows.map Grid.ofRows
private theorem box27031_3_gram55_right_eq : splitChild? row27031Orientation.signs box27031_3_gram55_run0 0 0 4 7 (-181710956565045) true = box27031_3_gram55_right := by decide +kernel

private def box27031_3_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram55_left.bind (run row27031Orientation.signs 20 0x90439372907292a1a971934173402130a17491749071734173a032a0a3407140a497719491747140))).map Grid.toRows)
private def box27031_3_gram56_run0 : Option (Grid 12) := box27031_3_gram56_run0Rows.map Grid.ofRows
private theorem box27031_3_gram56_run0_eq : (box27031_3_gram55_left.bind (run row27031Orientation.signs 20 0x90439372907292a1a971934173402130a17491749071734173a032a0a3407140a497719491747140)) = box27031_3_gram56_run0 := by decide +kernel

private theorem box27031_3_gram56_run : box27031_3_gram55_left.bind (run row27031Orientation.signs 20 0x90439372907292a1a971934173402130a17491749071734173a032a0a3407140a497719491747140) = box27031_3_gram56_run0 :=
  box27031_3_gram56_run0_eq

def box27031_3_gram56 : Tree 12 := .close 20 0x90439372907292a1a971934173402130a17491749071734173a032a0a3407140a497719491747140
private theorem box27031_3_gram56_checked : box27031_3_gram56.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram55_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram56_run (by decide +kernel)

private def box27031_3_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram55_right.bind (run row27031Orientation.signs 4 0xa470a074a4717140))).map Grid.toRows)
private def box27031_3_gram57_run0 : Option (Grid 12) := box27031_3_gram57_run0Rows.map Grid.ofRows
private theorem box27031_3_gram57_run0_eq : (box27031_3_gram55_right.bind (run row27031Orientation.signs 4 0xa470a074a4717140)) = box27031_3_gram57_run0 := by decide +kernel

private theorem box27031_3_gram57_run : box27031_3_gram55_right.bind (run row27031Orientation.signs 4 0xa470a074a4717140) = box27031_3_gram57_run0 :=
  box27031_3_gram57_run0_eq

def box27031_3_gram57 : Tree 12 := .close 4 0xa470a074a4717140
private theorem box27031_3_gram57_checked : box27031_3_gram57.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram55_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram57_run (by decide +kernel)

def box27031_3_gram55 : Tree 12 := .split 3 0xa130a320a270 4 7 (-181710956565045) box27031_3_gram56 box27031_3_gram57
private theorem box27031_3_gram55_checked : box27031_3_gram55.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram51_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram55_run box27031_3_gram55_left_eq box27031_3_gram55_right_eq box27031_3_gram56_checked box27031_3_gram57_checked

def box27031_3_gram51 : Tree 12 := .split 1 0xa130 0 7 (87492275760242) box27031_3_gram52 box27031_3_gram55
private theorem box27031_3_gram51_checked : box27031_3_gram51.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram43_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram51_run box27031_3_gram51_left_eq box27031_3_gram51_right_eq box27031_3_gram52_checked box27031_3_gram55_checked

def box27031_3_gram43 : Tree 12 := .split 2 0xa4977194 0 10 (-133869401074027) box27031_3_gram44 box27031_3_gram51
private theorem box27031_3_gram43_checked : box27031_3_gram43.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram42_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram43_run box27031_3_gram43_left_eq box27031_3_gram43_right_eq box27031_3_gram44_checked box27031_3_gram51_checked

private theorem box27031_3_gram58_run : box27031_3_gram42_right.bind (run row27031Orientation.signs 0 0x0) = box27031_3_gram42_right :=
  run_from_zero row27031Orientation.signs 0 box27031_3_gram42_right

private def box27031_3_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram42_right 0 0 0 10 (-133869401074027) false).map Grid.toRows)
private def box27031_3_gram58_left : Option (Grid 12) := box27031_3_gram58_leftRows.map Grid.ofRows
private theorem box27031_3_gram58_left_eq : splitChild? row27031Orientation.signs box27031_3_gram42_right 0 0 0 10 (-133869401074027) false = box27031_3_gram58_left := by decide +kernel

private def box27031_3_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram42_right 0 0 0 10 (-133869401074027) true).map Grid.toRows)
private def box27031_3_gram58_right : Option (Grid 12) := box27031_3_gram58_rightRows.map Grid.ofRows
private theorem box27031_3_gram58_right_eq : splitChild? row27031Orientation.signs box27031_3_gram42_right 0 0 0 10 (-133869401074027) true = box27031_3_gram58_right := by decide +kernel

private def box27031_3_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram58_left.bind (run row27031Orientation.signs 8 0x4230213073a032a0a270a130a410a310))).map Grid.toRows)
private def box27031_3_gram59_run0 : Option (Grid 12) := box27031_3_gram59_run0Rows.map Grid.ofRows
private theorem box27031_3_gram59_run0_eq : (box27031_3_gram58_left.bind (run row27031Orientation.signs 8 0x4230213073a032a0a270a130a410a310)) = box27031_3_gram59_run0 := by decide +kernel

private theorem box27031_3_gram59_run : box27031_3_gram58_left.bind (run row27031Orientation.signs 8 0x4230213073a032a0a270a130a410a310) = box27031_3_gram59_run0 :=
  box27031_3_gram59_run0_eq

private def box27031_3_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram59_run0 0 0 0 7 (87492275760242) false).map Grid.toRows)
private def box27031_3_gram59_left : Option (Grid 12) := box27031_3_gram59_leftRows.map Grid.ofRows
private theorem box27031_3_gram59_left_eq : splitChild? row27031Orientation.signs box27031_3_gram59_run0 0 0 0 7 (87492275760242) false = box27031_3_gram59_left := by decide +kernel

private def box27031_3_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram59_run0 0 0 0 7 (87492275760242) true).map Grid.toRows)
private def box27031_3_gram59_right : Option (Grid 12) := box27031_3_gram59_rightRows.map Grid.ofRows
private theorem box27031_3_gram59_right_eq : splitChild? row27031Orientation.signs box27031_3_gram59_run0 0 0 0 7 (87492275760242) true = box27031_3_gram59_right := by decide +kernel

private def box27031_3_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram59_left.bind (run row27031Orientation.signs 6 0x742042a7423132a0a470a270))).map Grid.toRows)
private def box27031_3_gram60_run0 : Option (Grid 12) := box27031_3_gram60_run0Rows.map Grid.ofRows
private theorem box27031_3_gram60_run0_eq : (box27031_3_gram59_left.bind (run row27031Orientation.signs 6 0x742042a7423132a0a470a270)) = box27031_3_gram60_run0 := by decide +kernel

private theorem box27031_3_gram60_run : box27031_3_gram59_left.bind (run row27031Orientation.signs 6 0x742042a7423132a0a470a270) = box27031_3_gram60_run0 :=
  box27031_3_gram60_run0_eq

def box27031_3_gram60 : Tree 12 := .close 6 0x742042a7423132a0a470a270
private theorem box27031_3_gram60_checked : box27031_3_gram60.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram59_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram60_run (by decide +kernel)

private def box27031_3_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram59_right.bind (run row27031Orientation.signs 5 0xa471a470714071307320))).map Grid.toRows)
private def box27031_3_gram61_run0 : Option (Grid 12) := box27031_3_gram61_run0Rows.map Grid.ofRows
private theorem box27031_3_gram61_run0_eq : (box27031_3_gram59_right.bind (run row27031Orientation.signs 5 0xa471a470714071307320)) = box27031_3_gram61_run0 := by decide +kernel

private theorem box27031_3_gram61_run : box27031_3_gram59_right.bind (run row27031Orientation.signs 5 0xa471a470714071307320) = box27031_3_gram61_run0 :=
  box27031_3_gram61_run0_eq

def box27031_3_gram61 : Tree 12 := .close 5 0xa471a470714071307320
private theorem box27031_3_gram61_checked : box27031_3_gram61.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram59_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram61_run (by decide +kernel)

def box27031_3_gram59 : Tree 12 := .split 8 0x4230213073a032a0a270a130a410a310 0 7 (87492275760242) box27031_3_gram60 box27031_3_gram61
private theorem box27031_3_gram59_checked : box27031_3_gram59.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram58_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram59_run box27031_3_gram59_left_eq box27031_3_gram59_right_eq box27031_3_gram60_checked box27031_3_gram61_checked

private def box27031_3_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram58_right.bind (run row27031Orientation.signs 2 0xa410a310))).map Grid.toRows)
private def box27031_3_gram62_run0 : Option (Grid 12) := box27031_3_gram62_run0Rows.map Grid.ofRows
private theorem box27031_3_gram62_run0_eq : (box27031_3_gram58_right.bind (run row27031Orientation.signs 2 0xa410a310)) = box27031_3_gram62_run0 := by decide +kernel

private theorem box27031_3_gram62_run : box27031_3_gram58_right.bind (run row27031Orientation.signs 2 0xa410a310) = box27031_3_gram62_run0 :=
  box27031_3_gram62_run0_eq

private def box27031_3_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram62_run0 0 0 0 7 (87492275760242) false).map Grid.toRows)
private def box27031_3_gram62_left : Option (Grid 12) := box27031_3_gram62_leftRows.map Grid.ofRows
private theorem box27031_3_gram62_left_eq : splitChild? row27031Orientation.signs box27031_3_gram62_run0 0 0 0 7 (87492275760242) false = box27031_3_gram62_left := by decide +kernel

private def box27031_3_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram62_run0 0 0 0 7 (87492275760242) true).map Grid.toRows)
private def box27031_3_gram62_right : Option (Grid 12) := box27031_3_gram62_rightRows.map Grid.ofRows
private theorem box27031_3_gram62_right_eq : splitChild? row27031Orientation.signs box27031_3_gram62_run0 0 0 0 7 (87492275760242) true = box27031_3_gram62_right := by decide +kernel

private def box27031_3_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram62_left.bind (run row27031Orientation.signs 9 0x423187a07130213042a773a032a0a2704270))).map Grid.toRows)
private def box27031_3_gram63_run0 : Option (Grid 12) := box27031_3_gram63_run0Rows.map Grid.ofRows
private theorem box27031_3_gram63_run0_eq : (box27031_3_gram62_left.bind (run row27031Orientation.signs 9 0x423187a07130213042a773a032a0a2704270)) = box27031_3_gram63_run0 := by decide +kernel

private theorem box27031_3_gram63_run : box27031_3_gram62_left.bind (run row27031Orientation.signs 9 0x423187a07130213042a773a032a0a2704270) = box27031_3_gram63_run0 :=
  box27031_3_gram63_run0_eq

private def box27031_3_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram63_run0 0 0 4 7 (-134601616162645) false).map Grid.toRows)
private def box27031_3_gram63_left : Option (Grid 12) := box27031_3_gram63_leftRows.map Grid.ofRows
private theorem box27031_3_gram63_left_eq : splitChild? row27031Orientation.signs box27031_3_gram63_run0 0 0 4 7 (-134601616162645) false = box27031_3_gram63_left := by decide +kernel

private def box27031_3_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram63_run0 0 0 4 7 (-134601616162645) true).map Grid.toRows)
private def box27031_3_gram63_right : Option (Grid 12) := box27031_3_gram63_rightRows.map Grid.ofRows
private theorem box27031_3_gram63_right_eq : splitChild? row27031Orientation.signs box27031_3_gram63_run0 0 0 4 7 (-134601616162645) true = box27031_3_gram63_right := by decide +kernel

private def box27031_3_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram63_left.bind (run row27031Orientation.signs 3 0x429792744270))).map Grid.toRows)
private def box27031_3_gram64_run0 : Option (Grid 12) := box27031_3_gram64_run0Rows.map Grid.ofRows
private theorem box27031_3_gram64_run0_eq : (box27031_3_gram63_left.bind (run row27031Orientation.signs 3 0x429792744270)) = box27031_3_gram64_run0 := by decide +kernel

private theorem box27031_3_gram64_run : box27031_3_gram63_left.bind (run row27031Orientation.signs 3 0x429792744270) = box27031_3_gram64_run0 :=
  box27031_3_gram64_run0_eq

def box27031_3_gram64 : Tree 12 := .close 3 0x429792744270
private theorem box27031_3_gram64_checked : box27031_3_gram64.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram63_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram64_run (by decide +kernel)

private def box27031_3_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram63_right.bind (run row27031Orientation.signs 4 0x874184a0a4707140))).map Grid.toRows)
private def box27031_3_gram65_run0 : Option (Grid 12) := box27031_3_gram65_run0Rows.map Grid.ofRows
private theorem box27031_3_gram65_run0_eq : (box27031_3_gram63_right.bind (run row27031Orientation.signs 4 0x874184a0a4707140)) = box27031_3_gram65_run0 := by decide +kernel

private theorem box27031_3_gram65_run : box27031_3_gram63_right.bind (run row27031Orientation.signs 4 0x874184a0a4707140) = box27031_3_gram65_run0 :=
  box27031_3_gram65_run0_eq

def box27031_3_gram65 : Tree 12 := .close 4 0x874184a0a4707140
private theorem box27031_3_gram65_checked : box27031_3_gram65.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram63_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram65_run (by decide +kernel)

def box27031_3_gram63 : Tree 12 := .split 9 0x423187a07130213042a773a032a0a2704270 4 7 (-134601616162645) box27031_3_gram64 box27031_3_gram65
private theorem box27031_3_gram63_checked : box27031_3_gram63.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram62_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram63_run box27031_3_gram63_left_eq box27031_3_gram63_right_eq box27031_3_gram64_checked box27031_3_gram65_checked

private def box27031_3_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram62_right.bind (run row27031Orientation.signs 17 0x109491749074907292a1a97174a0a470a1409174a4717140a130713073a0a2707320))).map Grid.toRows)
private def box27031_3_gram66_run0 : Option (Grid 12) := box27031_3_gram66_run0Rows.map Grid.ofRows
private theorem box27031_3_gram66_run0_eq : (box27031_3_gram62_right.bind (run row27031Orientation.signs 17 0x109491749074907292a1a97174a0a470a1409174a4717140a130713073a0a2707320)) = box27031_3_gram66_run0 := by decide +kernel

private theorem box27031_3_gram66_run : box27031_3_gram62_right.bind (run row27031Orientation.signs 17 0x109491749074907292a1a97174a0a470a1409174a4717140a130713073a0a2707320) = box27031_3_gram66_run0 :=
  box27031_3_gram66_run0_eq

def box27031_3_gram66 : Tree 12 := .close 17 0x109491749074907292a1a97174a0a470a1409174a4717140a130713073a0a2707320
private theorem box27031_3_gram66_checked : box27031_3_gram66.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram62_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram66_run (by decide +kernel)

def box27031_3_gram62 : Tree 12 := .split 2 0xa410a310 0 7 (87492275760242) box27031_3_gram63 box27031_3_gram66
private theorem box27031_3_gram62_checked : box27031_3_gram62.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram58_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram62_run box27031_3_gram62_left_eq box27031_3_gram62_right_eq box27031_3_gram63_checked box27031_3_gram66_checked

def box27031_3_gram58 : Tree 12 := .split 0 0x0 0 10 (-133869401074027) box27031_3_gram59 box27031_3_gram62
private theorem box27031_3_gram58_checked : box27031_3_gram58.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram42_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram58_run box27031_3_gram58_left_eq box27031_3_gram58_right_eq box27031_3_gram59_checked box27031_3_gram62_checked

def box27031_3_gram42 : Tree 12 := .split 1 0x7320 4 7 (-158156286363845) box27031_3_gram43 box27031_3_gram58
private theorem box27031_3_gram42_checked : box27031_3_gram42.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram20_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram42_run box27031_3_gram42_left_eq box27031_3_gram42_right_eq box27031_3_gram43_checked box27031_3_gram58_checked

def box27031_3_gram20 : Tree 12 := .split 0 0x0 0 7 (63937605559042) box27031_3_gram21 box27031_3_gram42
private theorem box27031_3_gram20_checked : box27031_3_gram20.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram20_run box27031_3_gram20_left_eq box27031_3_gram20_right_eq box27031_3_gram21_checked box27031_3_gram42_checked

def box27031_3_gram4 : Tree 12 := .split 0 0x0 0 10 (-157668142971433) box27031_3_gram5 box27031_3_gram20
private theorem box27031_3_gram4_checked : box27031_3_gram4.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram3_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram4_run box27031_3_gram4_left_eq box27031_3_gram4_right_eq box27031_3_gram5_checked box27031_3_gram20_checked

private theorem box27031_3_gram67_run : box27031_3_gram3_right.bind (run row27031Orientation.signs 0 0x0) = box27031_3_gram3_right :=
  run_from_zero row27031Orientation.signs 0 box27031_3_gram3_right

private def box27031_3_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram3_right 0 0 0 10 (-157668142971433) false).map Grid.toRows)
private def box27031_3_gram67_left : Option (Grid 12) := box27031_3_gram67_leftRows.map Grid.ofRows
private theorem box27031_3_gram67_left_eq : splitChild? row27031Orientation.signs box27031_3_gram3_right 0 0 0 10 (-157668142971433) false = box27031_3_gram67_left := by decide +kernel

private def box27031_3_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram3_right 0 0 0 10 (-157668142971433) true).map Grid.toRows)
private def box27031_3_gram67_right : Option (Grid 12) := box27031_3_gram67_rightRows.map Grid.ofRows
private theorem box27031_3_gram67_right_eq : splitChild? row27031Orientation.signs box27031_3_gram3_right 0 0 0 10 (-157668142971433) true = box27031_3_gram67_right := by decide +kernel

private def box27031_3_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram67_left.bind (run row27031Orientation.signs 12 0x7120423142302130325052a77540541050a1a270a130a410))).map Grid.toRows)
private def box27031_3_gram68_run0 : Option (Grid 12) := box27031_3_gram68_run0Rows.map Grid.ofRows
private theorem box27031_3_gram68_run0_eq : (box27031_3_gram67_left.bind (run row27031Orientation.signs 12 0x7120423142302130325052a77540541050a1a270a130a410)) = box27031_3_gram68_run0 := by decide +kernel

private theorem box27031_3_gram68_run : box27031_3_gram67_left.bind (run row27031Orientation.signs 12 0x7120423142302130325052a77540541050a1a270a130a410) = box27031_3_gram68_run0 :=
  box27031_3_gram68_run0_eq

private def box27031_3_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram68_run0 0 0 4 7 (-63937605559043) false).map Grid.toRows)
private def box27031_3_gram68_left : Option (Grid 12) := box27031_3_gram68_leftRows.map Grid.ofRows
private theorem box27031_3_gram68_left_eq : splitChild? row27031Orientation.signs box27031_3_gram68_run0 0 0 4 7 (-63937605559043) false = box27031_3_gram68_left := by decide +kernel

private def box27031_3_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram68_run0 0 0 4 7 (-63937605559043) true).map Grid.toRows)
private def box27031_3_gram68_right : Option (Grid 12) := box27031_3_gram68_rightRows.map Grid.ofRows
private theorem box27031_3_gram68_right_eq : splitChild? row27031Orientation.signs box27031_3_gram68_run0 0 0 4 7 (-63937605559043) true = box27031_3_gram68_right := by decide +kernel

private def box27031_3_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram68_left.bind (run row27031Orientation.signs 4 0x43213240214042a7))).map Grid.toRows)
private def box27031_3_gram69_run0 : Option (Grid 12) := box27031_3_gram69_run0Rows.map Grid.ofRows
private theorem box27031_3_gram69_run0_eq : (box27031_3_gram68_left.bind (run row27031Orientation.signs 4 0x43213240214042a7)) = box27031_3_gram69_run0 := by decide +kernel

private theorem box27031_3_gram69_run : box27031_3_gram68_left.bind (run row27031Orientation.signs 4 0x43213240214042a7) = box27031_3_gram69_run0 :=
  box27031_3_gram69_run0_eq

def box27031_3_gram69 : Tree 12 := .close 4 0x43213240214042a7
private theorem box27031_3_gram69_checked : box27031_3_gram69.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram68_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram69_run (by decide +kernel)

private def box27031_3_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram68_right.bind (run row27031Orientation.signs 3 0x42a7a4717140))).map Grid.toRows)
private def box27031_3_gram70_run0 : Option (Grid 12) := box27031_3_gram70_run0Rows.map Grid.ofRows
private theorem box27031_3_gram70_run0_eq : (box27031_3_gram68_right.bind (run row27031Orientation.signs 3 0x42a7a4717140)) = box27031_3_gram70_run0 := by decide +kernel

private theorem box27031_3_gram70_run : box27031_3_gram68_right.bind (run row27031Orientation.signs 3 0x42a7a4717140) = box27031_3_gram70_run0 :=
  box27031_3_gram70_run0_eq

def box27031_3_gram70 : Tree 12 := .close 3 0x42a7a4717140
private theorem box27031_3_gram70_checked : box27031_3_gram70.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram68_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram70_run (by decide +kernel)

def box27031_3_gram68 : Tree 12 := .split 12 0x7120423142302130325052a77540541050a1a270a130a410 4 7 (-63937605559043) box27031_3_gram69 box27031_3_gram70
private theorem box27031_3_gram68_checked : box27031_3_gram68.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram67_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram68_run box27031_3_gram68_left_eq box27031_3_gram68_right_eq box27031_3_gram69_checked box27031_3_gram70_checked

private def box27031_3_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram67_right.bind (run row27031Orientation.signs 3 0x73a0a130a410))).map Grid.toRows)
private def box27031_3_gram71_run0 : Option (Grid 12) := box27031_3_gram71_run0Rows.map Grid.ofRows
private theorem box27031_3_gram71_run0_eq : (box27031_3_gram67_right.bind (run row27031Orientation.signs 3 0x73a0a130a410)) = box27031_3_gram71_run0 := by decide +kernel

private theorem box27031_3_gram71_run : box27031_3_gram67_right.bind (run row27031Orientation.signs 3 0x73a0a130a410) = box27031_3_gram71_run0 :=
  box27031_3_gram71_run0_eq

private def box27031_3_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram71_run0 0 0 4 7 (-63937605559043) false).map Grid.toRows)
private def box27031_3_gram71_left : Option (Grid 12) := box27031_3_gram71_leftRows.map Grid.ofRows
private theorem box27031_3_gram71_left_eq : splitChild? row27031Orientation.signs box27031_3_gram71_run0 0 0 4 7 (-63937605559043) false = box27031_3_gram71_left := by decide +kernel

private def box27031_3_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram71_run0 0 0 4 7 (-63937605559043) true).map Grid.toRows)
private def box27031_3_gram71_right : Option (Grid 12) := box27031_3_gram71_rightRows.map Grid.ofRows
private theorem box27031_3_gram71_right_eq : splitChild? row27031Orientation.signs box27031_3_gram71_run0 0 0 4 7 (-63937605559043) true = box27031_3_gram71_right := by decide +kernel

private theorem box27031_3_gram72_run : box27031_3_gram71_left.bind (run row27031Orientation.signs 0 0x0) = box27031_3_gram71_left :=
  run_from_zero row27031Orientation.signs 0 box27031_3_gram71_left

private def box27031_3_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram71_left 0 0 0 7 (63937605559042) false).map Grid.toRows)
private def box27031_3_gram72_left : Option (Grid 12) := box27031_3_gram72_leftRows.map Grid.ofRows
private theorem box27031_3_gram72_left_eq : splitChild? row27031Orientation.signs box27031_3_gram71_left 0 0 0 7 (63937605559042) false = box27031_3_gram72_left := by decide +kernel

private def box27031_3_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram71_left 0 0 0 7 (63937605559042) true).map Grid.toRows)
private def box27031_3_gram72_right : Option (Grid 12) := box27031_3_gram72_rightRows.map Grid.ofRows
private theorem box27031_3_gram72_right_eq : splitChild? row27031Orientation.signs box27031_3_gram71_left 0 0 0 7 (63937605559042) true = box27031_3_gram72_right := by decide +kernel

private def box27031_3_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram72_left.bind (run row27031Orientation.signs 7 0x40a7a47171407130734171407120))).map Grid.toRows)
private def box27031_3_gram73_run0 : Option (Grid 12) := box27031_3_gram73_run0Rows.map Grid.ofRows
private theorem box27031_3_gram73_run0_eq : (box27031_3_gram72_left.bind (run row27031Orientation.signs 7 0x40a7a47171407130734171407120)) = box27031_3_gram73_run0 := by decide +kernel

private theorem box27031_3_gram73_run : box27031_3_gram72_left.bind (run row27031Orientation.signs 7 0x40a7a47171407130734171407120) = box27031_3_gram73_run0 :=
  box27031_3_gram73_run0_eq

def box27031_3_gram73 : Tree 12 := .close 7 0x40a7a47171407130734171407120
private theorem box27031_3_gram73_checked : box27031_3_gram73.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram72_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram73_run (by decide +kernel)

private def box27031_3_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram72_right.bind (run row27031Orientation.signs 12 0x109391439043934193409140907490a7a9749174a4707140))).map Grid.toRows)
private def box27031_3_gram74_run0 : Option (Grid 12) := box27031_3_gram74_run0Rows.map Grid.ofRows
private theorem box27031_3_gram74_run0_eq : (box27031_3_gram72_right.bind (run row27031Orientation.signs 12 0x109391439043934193409140907490a7a9749174a4707140)) = box27031_3_gram74_run0 := by decide +kernel

private theorem box27031_3_gram74_run : box27031_3_gram72_right.bind (run row27031Orientation.signs 12 0x109391439043934193409140907490a7a9749174a4707140) = box27031_3_gram74_run0 :=
  box27031_3_gram74_run0_eq

def box27031_3_gram74 : Tree 12 := .close 12 0x109391439043934193409140907490a7a9749174a4707140
private theorem box27031_3_gram74_checked : box27031_3_gram74.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram72_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram74_run (by decide +kernel)

def box27031_3_gram72 : Tree 12 := .split 0 0x0 0 7 (63937605559042) box27031_3_gram73 box27031_3_gram74
private theorem box27031_3_gram72_checked : box27031_3_gram72.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram71_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram72_run box27031_3_gram72_left_eq box27031_3_gram72_right_eq box27031_3_gram73_checked box27031_3_gram74_checked

private def box27031_3_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram71_right.bind (run row27031Orientation.signs 10 0xa0737043734173a0a340714071307341a4707140))).map Grid.toRows)
private def box27031_3_gram75_run0 : Option (Grid 12) := box27031_3_gram75_run0Rows.map Grid.ofRows
private theorem box27031_3_gram75_run0_eq : (box27031_3_gram71_right.bind (run row27031Orientation.signs 10 0xa0737043734173a0a340714071307341a4707140)) = box27031_3_gram75_run0 := by decide +kernel

private theorem box27031_3_gram75_run : box27031_3_gram71_right.bind (run row27031Orientation.signs 10 0xa0737043734173a0a340714071307341a4707140) = box27031_3_gram75_run0 :=
  box27031_3_gram75_run0_eq

def box27031_3_gram75 : Tree 12 := .close 10 0xa0737043734173a0a340714071307341a4707140
private theorem box27031_3_gram75_checked : box27031_3_gram75.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram71_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram75_run (by decide +kernel)

def box27031_3_gram71 : Tree 12 := .split 3 0x73a0a130a410 4 7 (-63937605559043) box27031_3_gram72 box27031_3_gram75
private theorem box27031_3_gram71_checked : box27031_3_gram71.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram67_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram71_run box27031_3_gram71_left_eq box27031_3_gram71_right_eq box27031_3_gram72_checked box27031_3_gram75_checked

def box27031_3_gram67 : Tree 12 := .split 0 0x0 0 10 (-157668142971433) box27031_3_gram68 box27031_3_gram71
private theorem box27031_3_gram67_checked : box27031_3_gram67.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram3_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram67_run box27031_3_gram67_left_eq box27031_3_gram67_right_eq box27031_3_gram68_checked box27031_3_gram71_checked

def box27031_3_gram3 : Tree 12 := .split 1 0x7120 4 7 (-111046945961444) box27031_3_gram4 box27031_3_gram67
theorem box27031_3_gram3_checked : box27031_3_gram3.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram3_run box27031_3_gram3_left_eq box27031_3_gram3_right_eq box27031_3_gram4_checked box27031_3_gram67_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
