module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box07.Bounds

/-! # Gram checks for row 12133 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram3_left.bind (run row12133Orientation.signs 1 0xa041))).map Grid.toRows)
private def box12133_7_gram4_run0 : Option (Grid 12) := box12133_7_gram4_run0Rows.map Grid.ofRows
private theorem box12133_7_gram4_run0_eq : (box12133_7_gram3_left.bind (run row12133Orientation.signs 1 0xa041)) = box12133_7_gram4_run0 := by decide +kernel

private theorem box12133_7_gram4_run : box12133_7_gram3_left.bind (run row12133Orientation.signs 1 0xa041) = box12133_7_gram4_run0 :=
  box12133_7_gram4_run0_eq

private def box12133_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram4_run0 0 0 1 8 (70838004121503) false).map Grid.toRows)
private def box12133_7_gram4_left : Option (Grid 12) := box12133_7_gram4_leftRows.map Grid.ofRows
private theorem box12133_7_gram4_left_eq : splitChild? row12133Orientation.signs box12133_7_gram4_run0 0 0 1 8 (70838004121503) false = box12133_7_gram4_left := by decide +kernel

private def box12133_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram4_run0 0 0 1 8 (70838004121503) true).map Grid.toRows)
private def box12133_7_gram4_right : Option (Grid 12) := box12133_7_gram4_rightRows.map Grid.ofRows
private theorem box12133_7_gram4_right_eq : splitChild? row12133Orientation.signs box12133_7_gram4_run0 0 0 1 8 (70838004121503) true = box12133_7_gram4_right := by decide +kernel

private def box12133_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram4_left.bind (run row12133Orientation.signs 5 0xa850a210a081a8418731))).map Grid.toRows)
private def box12133_7_gram5_run0 : Option (Grid 12) := box12133_7_gram5_run0Rows.map Grid.ofRows
private theorem box12133_7_gram5_run0_eq : (box12133_7_gram4_left.bind (run row12133Orientation.signs 5 0xa850a210a081a8418731)) = box12133_7_gram5_run0 := by decide +kernel

private theorem box12133_7_gram5_run : box12133_7_gram4_left.bind (run row12133Orientation.signs 5 0xa850a210a081a8418731) = box12133_7_gram5_run0 :=
  box12133_7_gram5_run0_eq

private def box12133_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram5_run0 0 0 4 8 (59749611115153) false).map Grid.toRows)
private def box12133_7_gram5_left : Option (Grid 12) := box12133_7_gram5_leftRows.map Grid.ofRows
private theorem box12133_7_gram5_left_eq : splitChild? row12133Orientation.signs box12133_7_gram5_run0 0 0 4 8 (59749611115153) false = box12133_7_gram5_left := by decide +kernel

private def box12133_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram5_run0 0 0 4 8 (59749611115153) true).map Grid.toRows)
private def box12133_7_gram5_right : Option (Grid 12) := box12133_7_gram5_rightRows.map Grid.ofRows
private theorem box12133_7_gram5_right_eq : splitChild? row12133Orientation.signs box12133_7_gram5_run0 0 0 4 8 (59749611115153) true = box12133_7_gram5_right := by decide +kernel

private def box12133_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram5_left.bind (run row12133Orientation.signs 27 0xa87387a1a87387a1a320a87387a13240a2104210a8732130a32087a13240421042a121303240421042a12130324042a1431042104081))).map Grid.toRows)
private def box12133_7_gram6_run0 : Option (Grid 12) := box12133_7_gram6_run0Rows.map Grid.ofRows
private theorem box12133_7_gram6_run0_eq : (box12133_7_gram5_left.bind (run row12133Orientation.signs 27 0xa87387a1a87387a1a320a87387a13240a2104210a8732130a32087a13240421042a121303240421042a12130324042a1431042104081)) = box12133_7_gram6_run0 := by decide +kernel

private theorem box12133_7_gram6_run : box12133_7_gram5_left.bind (run row12133Orientation.signs 27 0xa87387a1a87387a1a320a87387a13240a2104210a8732130a32087a13240421042a121303240421042a12130324042a1431042104081) = box12133_7_gram6_run0 :=
  box12133_7_gram6_run0_eq

private def box12133_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram6_run0 0 0 1 10 (44346197587929) false).map Grid.toRows)
private def box12133_7_gram6_left : Option (Grid 12) := box12133_7_gram6_leftRows.map Grid.ofRows
private theorem box12133_7_gram6_left_eq : splitChild? row12133Orientation.signs box12133_7_gram6_run0 0 0 1 10 (44346197587929) false = box12133_7_gram6_left := by decide +kernel

private def box12133_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram6_run0 0 0 1 10 (44346197587929) true).map Grid.toRows)
private def box12133_7_gram6_right : Option (Grid 12) := box12133_7_gram6_rightRows.map Grid.ofRows
private theorem box12133_7_gram6_right_eq : splitChild? row12133Orientation.signs box12133_7_gram6_run0 0 0 1 10 (44346197587929) true = box12133_7_gram6_right := by decide +kernel

private def box12133_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram6_left.bind (run row12133Orientation.signs 5 0xa87287a182a1a871a841))).map Grid.toRows)
private def box12133_7_gram7_run0 : Option (Grid 12) := box12133_7_gram7_run0Rows.map Grid.ofRows
private theorem box12133_7_gram7_run0_eq : (box12133_7_gram6_left.bind (run row12133Orientation.signs 5 0xa87287a182a1a871a841)) = box12133_7_gram7_run0 := by decide +kernel

private theorem box12133_7_gram7_run : box12133_7_gram6_left.bind (run row12133Orientation.signs 5 0xa87287a182a1a871a841) = box12133_7_gram7_run0 :=
  box12133_7_gram7_run0_eq

def box12133_7_gram7 : Tree 12 := .close 5 0xa87287a182a1a871a841
private theorem box12133_7_gram7_checked : box12133_7_gram7.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box12133_7_gram7_run (by decide +kernel)

private def box12133_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram6_right.bind (run row12133Orientation.signs 8 0x87a1a87181a7a87387a1a87387a1a841))).map Grid.toRows)
private def box12133_7_gram8_run0 : Option (Grid 12) := box12133_7_gram8_run0Rows.map Grid.ofRows
private theorem box12133_7_gram8_run0_eq : (box12133_7_gram6_right.bind (run row12133Orientation.signs 8 0x87a1a87181a7a87387a1a87387a1a841)) = box12133_7_gram8_run0 := by decide +kernel

private theorem box12133_7_gram8_run : box12133_7_gram6_right.bind (run row12133Orientation.signs 8 0x87a1a87181a7a87387a1a87387a1a841) = box12133_7_gram8_run0 :=
  box12133_7_gram8_run0_eq

def box12133_7_gram8 : Tree 12 := .close 8 0x87a1a87181a7a87387a1a87387a1a841
private theorem box12133_7_gram8_checked : box12133_7_gram8.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram8_run (by decide +kernel)

def box12133_7_gram6 : Tree 12 := .split 27 0xa87387a1a87387a1a320a87387a13240a2104210a8732130a32087a13240421042a121303240421042a12130324042a1431042104081 1 10 (44346197587929) box12133_7_gram7 box12133_7_gram8
private theorem box12133_7_gram6_checked : box12133_7_gram6.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram5_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram6_run box12133_7_gram6_left_eq box12133_7_gram6_right_eq box12133_7_gram7_checked box12133_7_gram8_checked

private def box12133_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram5_right.bind (run row12133Orientation.signs 10 0xa320321021a8a387a28587a182a1a081a871a841))).map Grid.toRows)
private def box12133_7_gram9_run0 : Option (Grid 12) := box12133_7_gram9_run0Rows.map Grid.ofRows
private theorem box12133_7_gram9_run0_eq : (box12133_7_gram5_right.bind (run row12133Orientation.signs 10 0xa320321021a8a387a28587a182a1a081a871a841)) = box12133_7_gram9_run0 := by decide +kernel

private theorem box12133_7_gram9_run : box12133_7_gram5_right.bind (run row12133Orientation.signs 10 0xa320321021a8a387a28587a182a1a081a871a841) = box12133_7_gram9_run0 :=
  box12133_7_gram9_run0_eq

def box12133_7_gram9 : Tree 12 := .close 10 0xa320321021a8a387a28587a182a1a081a871a841
private theorem box12133_7_gram9_checked : box12133_7_gram9.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram9_run (by decide +kernel)

def box12133_7_gram5 : Tree 12 := .split 5 0xa850a210a081a8418731 4 8 (59749611115153) box12133_7_gram6 box12133_7_gram9
private theorem box12133_7_gram5_checked : box12133_7_gram5.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram5_run box12133_7_gram5_left_eq box12133_7_gram5_right_eq box12133_7_gram6_checked box12133_7_gram9_checked

private def box12133_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram4_right.bind (run row12133Orientation.signs 2 0x40818731))).map Grid.toRows)
private def box12133_7_gram10_run0 : Option (Grid 12) := box12133_7_gram10_run0Rows.map Grid.ofRows
private theorem box12133_7_gram10_run0_eq : (box12133_7_gram4_right.bind (run row12133Orientation.signs 2 0x40818731)) = box12133_7_gram10_run0 := by decide +kernel

private theorem box12133_7_gram10_run : box12133_7_gram4_right.bind (run row12133Orientation.signs 2 0x40818731) = box12133_7_gram10_run0 :=
  box12133_7_gram10_run0_eq

private def box12133_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram10_run0 0 0 4 8 (59749611115153) false).map Grid.toRows)
private def box12133_7_gram10_left : Option (Grid 12) := box12133_7_gram10_leftRows.map Grid.ofRows
private theorem box12133_7_gram10_left_eq : splitChild? row12133Orientation.signs box12133_7_gram10_run0 0 0 4 8 (59749611115153) false = box12133_7_gram10_left := by decide +kernel

private def box12133_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram10_run0 0 0 4 8 (59749611115153) true).map Grid.toRows)
private def box12133_7_gram10_right : Option (Grid 12) := box12133_7_gram10_rightRows.map Grid.ofRows
private theorem box12133_7_gram10_right_eq : splitChild? row12133Orientation.signs box12133_7_gram10_run0 0 0 4 8 (59749611115153) true = box12133_7_gram10_right := by decide +kernel

private def box12133_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram10_left.bind (run row12133Orientation.signs 2 0xb4984381))).map Grid.toRows)
private def box12133_7_gram11_run0 : Option (Grid 12) := box12133_7_gram11_run0Rows.map Grid.ofRows
private theorem box12133_7_gram11_run0_eq : (box12133_7_gram10_left.bind (run row12133Orientation.signs 2 0xb4984381)) = box12133_7_gram11_run0 := by decide +kernel

private theorem box12133_7_gram11_run : box12133_7_gram10_left.bind (run row12133Orientation.signs 2 0xb4984381) = box12133_7_gram11_run0 :=
  box12133_7_gram11_run0_eq

private def box12133_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram11_run0 0 0 1 10 (44346197587929) false).map Grid.toRows)
private def box12133_7_gram11_left : Option (Grid 12) := box12133_7_gram11_leftRows.map Grid.ofRows
private theorem box12133_7_gram11_left_eq : splitChild? row12133Orientation.signs box12133_7_gram11_run0 0 0 1 10 (44346197587929) false = box12133_7_gram11_left := by decide +kernel

private def box12133_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram11_run0 0 0 1 10 (44346197587929) true).map Grid.toRows)
private def box12133_7_gram11_right : Option (Grid 12) := box12133_7_gram11_rightRows.map Grid.ofRows
private theorem box12133_7_gram11_right_eq : splitChild? row12133Orientation.signs box12133_7_gram11_run0 0 0 1 10 (44346197587929) true = box12133_7_gram11_right := by decide +kernel

private def box12133_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram11_left.bind (run row12133Orientation.signs 13 0x3240421042a121303240421021303240421021303240421042a1))).map Grid.toRows)
private def box12133_7_gram12_run0 : Option (Grid 12) := box12133_7_gram12_run0Rows.map Grid.ofRows
private theorem box12133_7_gram12_run0_eq : (box12133_7_gram11_left.bind (run row12133Orientation.signs 13 0x3240421042a121303240421021303240421021303240421042a1)) = box12133_7_gram12_run0 := by decide +kernel

private theorem box12133_7_gram12_run : box12133_7_gram11_left.bind (run row12133Orientation.signs 13 0x3240421042a121303240421021303240421021303240421042a1) = box12133_7_gram12_run0 :=
  box12133_7_gram12_run0_eq

private def box12133_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram12_run0 0 0 1 8 (93488898500248) false).map Grid.toRows)
private def box12133_7_gram12_left : Option (Grid 12) := box12133_7_gram12_leftRows.map Grid.ofRows
private theorem box12133_7_gram12_left_eq : splitChild? row12133Orientation.signs box12133_7_gram12_run0 0 0 1 8 (93488898500248) false = box12133_7_gram12_left := by decide +kernel

private def box12133_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram12_run0 0 0 1 8 (93488898500248) true).map Grid.toRows)
private def box12133_7_gram12_right : Option (Grid 12) := box12133_7_gram12_rightRows.map Grid.ofRows
private theorem box12133_7_gram12_right_eq : splitChild? row12133Orientation.signs box12133_7_gram12_run0 0 0 1 8 (93488898500248) true = box12133_7_gram12_right := by decide +kernel

private def box12133_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram12_left.bind (run row12133Orientation.signs 8 0x81a7a87387a1a850a320a081a8418731))).map Grid.toRows)
private def box12133_7_gram13_run0 : Option (Grid 12) := box12133_7_gram13_run0Rows.map Grid.ofRows
private theorem box12133_7_gram13_run0_eq : (box12133_7_gram12_left.bind (run row12133Orientation.signs 8 0x81a7a87387a1a850a320a081a8418731)) = box12133_7_gram13_run0 := by decide +kernel

private theorem box12133_7_gram13_run : box12133_7_gram12_left.bind (run row12133Orientation.signs 8 0x81a7a87387a1a850a320a081a8418731) = box12133_7_gram13_run0 :=
  box12133_7_gram13_run0_eq

def box12133_7_gram13 : Tree 12 := .close 8 0x81a7a87387a1a850a320a081a8418731
private theorem box12133_7_gram13_checked : box12133_7_gram13.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram12_left = true :=
  Tree.checkToFrom_close_eq box12133_7_gram13_run (by decide +kernel)

private def box12133_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram12_right.bind (run row12133Orientation.signs 32 0x831080b990b8b06260329081b231918032402140213043204210321090b8b184b08442b3b062b43260324321214021304210321042b332402140213042b3b24332404210b1989184908442a14381408180312130))).map Grid.toRows)
private def box12133_7_gram14_run0 : Option (Grid 12) := box12133_7_gram14_run0Rows.map Grid.ofRows
private theorem box12133_7_gram14_run0_eq : (box12133_7_gram12_right.bind (run row12133Orientation.signs 32 0x831080b990b8b06260329081b231918032402140213043204210321090b8b184b08442b3b062b43260324321214021304210321042b332402140213042b3b24332404210b1989184908442a14381408180312130)) = box12133_7_gram14_run0 := by decide +kernel

private def box12133_7_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram14_run0.bind (run row12133Orientation.signs 10 0x831080b990b8b06260329081b231918032402140))).map Grid.toRows)
private def box12133_7_gram14_run32 : Option (Grid 12) := box12133_7_gram14_run32Rows.map Grid.ofRows
private theorem box12133_7_gram14_run32_eq : (box12133_7_gram14_run0.bind (run row12133Orientation.signs 10 0x831080b990b8b06260329081b231918032402140)) = box12133_7_gram14_run32 := by decide +kernel

private theorem box12133_7_gram14_run : box12133_7_gram12_right.bind (run row12133Orientation.signs 42 0x831080b990b8b06260329081b231918032402140213043204210321090b8b184b08442b3b062b43260324321214021304210321042b332402140213042b3b24332404210b1989184908442a14381408180312130) = box12133_7_gram14_run32 :=
  run_from_eq row12133Orientation.signs 32 10 0x831080b990b8b06260329081b231918032402140213043204210321090b8b184b08442b3b062b43260324321214021304210321042b332402140213042b3b24332404210b1989184908442a14381408180312130 box12133_7_gram14_run0_eq (box12133_7_gram14_run32_eq)

def box12133_7_gram14 : Tree 12 := .close 42 0x831080b990b8b06260329081b231918032402140213043204210321090b8b184b08442b3b062b43260324321214021304210321042b332402140213042b3b24332404210b1989184908442a14381408180312130
private theorem box12133_7_gram14_checked : box12133_7_gram14.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram12_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram14_run (by decide +kernel)

def box12133_7_gram12 : Tree 12 := .split 13 0x3240421042a121303240421021303240421021303240421042a1 1 8 (93488898500248) box12133_7_gram13 box12133_7_gram14
private theorem box12133_7_gram12_checked : box12133_7_gram12.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram11_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram12_run box12133_7_gram12_left_eq box12133_7_gram12_right_eq box12133_7_gram13_checked box12133_7_gram14_checked

private theorem box12133_7_gram15_run : box12133_7_gram11_right.bind (run row12133Orientation.signs 0 0x0) = box12133_7_gram11_right :=
  run_from_zero row12133Orientation.signs 0 box12133_7_gram11_right

private def box12133_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram11_right 0 0 1 8 (93488898500248) false).map Grid.toRows)
private def box12133_7_gram15_left : Option (Grid 12) := box12133_7_gram15_leftRows.map Grid.ofRows
private theorem box12133_7_gram15_left_eq : splitChild? row12133Orientation.signs box12133_7_gram11_right 0 0 1 8 (93488898500248) false = box12133_7_gram15_left := by decide +kernel

private def box12133_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram11_right 0 0 1 8 (93488898500248) true).map Grid.toRows)
private def box12133_7_gram15_right : Option (Grid 12) := box12133_7_gram15_rightRows.map Grid.ofRows
private theorem box12133_7_gram15_right_eq : splitChild? row12133Orientation.signs box12133_7_gram11_right 0 0 1 8 (93488898500248) true = box12133_7_gram15_right := by decide +kernel

private def box12133_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram15_left.bind (run row12133Orientation.signs 9 0xb58032404210b08442a14381408187318031))).map Grid.toRows)
private def box12133_7_gram16_run0 : Option (Grid 12) := box12133_7_gram16_run0Rows.map Grid.ofRows
private theorem box12133_7_gram16_run0_eq : (box12133_7_gram15_left.bind (run row12133Orientation.signs 9 0xb58032404210b08442a14381408187318031)) = box12133_7_gram16_run0 := by decide +kernel

private theorem box12133_7_gram16_run : box12133_7_gram15_left.bind (run row12133Orientation.signs 9 0xb58032404210b08442a14381408187318031) = box12133_7_gram16_run0 :=
  box12133_7_gram16_run0_eq

private def box12133_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram16_run0 0 0 4 8 (40448106293966) false).map Grid.toRows)
private def box12133_7_gram16_left : Option (Grid 12) := box12133_7_gram16_leftRows.map Grid.ofRows
private theorem box12133_7_gram16_left_eq : splitChild? row12133Orientation.signs box12133_7_gram16_run0 0 0 4 8 (40448106293966) false = box12133_7_gram16_left := by decide +kernel

private def box12133_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram16_run0 0 0 4 8 (40448106293966) true).map Grid.toRows)
private def box12133_7_gram16_right : Option (Grid 12) := box12133_7_gram16_rightRows.map Grid.ofRows
private theorem box12133_7_gram16_right_eq : splitChild? row12133Orientation.signs box12133_7_gram16_run0 0 0 4 8 (40448106293966) true = box12133_7_gram16_right := by decide +kernel

private def box12133_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram16_left.bind (run row12133Orientation.signs 19 0xb0626032b240324042b8b084b2a1ba814210b498b198ba85a28591844381a871a84182402130))).map Grid.toRows)
private def box12133_7_gram17_run0 : Option (Grid 12) := box12133_7_gram17_run0Rows.map Grid.ofRows
private theorem box12133_7_gram17_run0_eq : (box12133_7_gram16_left.bind (run row12133Orientation.signs 19 0xb0626032b240324042b8b084b2a1ba814210b498b198ba85a28591844381a871a84182402130)) = box12133_7_gram17_run0 := by decide +kernel

private theorem box12133_7_gram17_run : box12133_7_gram16_left.bind (run row12133Orientation.signs 19 0xb0626032b240324042b8b084b2a1ba814210b498b198ba85a28591844381a871a84182402130) = box12133_7_gram17_run0 :=
  box12133_7_gram17_run0_eq

def box12133_7_gram17 : Tree 12 := .close 19 0xb0626032b240324042b8b084b2a1ba814210b498b198ba85a28591844381a871a84182402130
private theorem box12133_7_gram17_checked : box12133_7_gram17.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram16_left = true :=
  Tree.checkToFrom_close_eq box12133_7_gram17_run (by decide +kernel)

private def box12133_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram16_right.bind (run row12133Orientation.signs 18 0xb7a1ba81ba71b731ba21b2404210b498b198ba85a2859184b084b2434081a84182402130))).map Grid.toRows)
private def box12133_7_gram18_run0 : Option (Grid 12) := box12133_7_gram18_run0Rows.map Grid.ofRows
private theorem box12133_7_gram18_run0_eq : (box12133_7_gram16_right.bind (run row12133Orientation.signs 18 0xb7a1ba81ba71b731ba21b2404210b498b198ba85a2859184b084b2434081a84182402130)) = box12133_7_gram18_run0 := by decide +kernel

private theorem box12133_7_gram18_run : box12133_7_gram16_right.bind (run row12133Orientation.signs 18 0xb7a1ba81ba71b731ba21b2404210b498b198ba85a2859184b084b2434081a84182402130) = box12133_7_gram18_run0 :=
  box12133_7_gram18_run0_eq

def box12133_7_gram18 : Tree 12 := .close 18 0xb7a1ba81ba71b731ba21b2404210b498b198ba85a2859184b084b2434081a84182402130
private theorem box12133_7_gram18_checked : box12133_7_gram18.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram16_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram18_run (by decide +kernel)

def box12133_7_gram16 : Tree 12 := .split 9 0xb58032404210b08442a14381408187318031 4 8 (40448106293966) box12133_7_gram17 box12133_7_gram18
private theorem box12133_7_gram16_checked : box12133_7_gram16.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram15_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram16_run box12133_7_gram16_left_eq box12133_7_gram16_right_eq box12133_7_gram17_checked box12133_7_gram18_checked

private def box12133_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram15_right.bind (run row12133Orientation.signs 7 0x32404210b198918442a143814081))).map Grid.toRows)
private def box12133_7_gram19_run0 : Option (Grid 12) := box12133_7_gram19_run0Rows.map Grid.ofRows
private theorem box12133_7_gram19_run0_eq : (box12133_7_gram15_right.bind (run row12133Orientation.signs 7 0x32404210b198918442a143814081)) = box12133_7_gram19_run0 := by decide +kernel

private theorem box12133_7_gram19_run : box12133_7_gram15_right.bind (run row12133Orientation.signs 7 0x32404210b198918442a143814081) = box12133_7_gram19_run0 :=
  box12133_7_gram19_run0_eq

private def box12133_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram19_run0 0 0 4 8 (40448106293966) false).map Grid.toRows)
private def box12133_7_gram19_left : Option (Grid 12) := box12133_7_gram19_leftRows.map Grid.ofRows
private theorem box12133_7_gram19_left_eq : splitChild? row12133Orientation.signs box12133_7_gram19_run0 0 0 4 8 (40448106293966) false = box12133_7_gram19_left := by decide +kernel

private def box12133_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram19_run0 0 0 4 8 (40448106293966) true).map Grid.toRows)
private def box12133_7_gram19_right : Option (Grid 12) := box12133_7_gram19_rightRows.map Grid.ofRows
private theorem box12133_7_gram19_right_eq : splitChild? row12133Orientation.signs box12133_7_gram19_run0 0 0 4 8 (40448106293966) true = box12133_7_gram19_right := by decide +kernel

private def box12133_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram19_left.bind (run row12133Orientation.signs 25 0xa2858240324042102130324042a1b5802130ba85b084b731b58032404210b498b1989184b084804342a1ba814381a8412130))).map Grid.toRows)
private def box12133_7_gram20_run0 : Option (Grid 12) := box12133_7_gram20_run0Rows.map Grid.ofRows
private theorem box12133_7_gram20_run0_eq : (box12133_7_gram19_left.bind (run row12133Orientation.signs 25 0xa2858240324042102130324042a1b5802130ba85b084b731b58032404210b498b1989184b084804342a1ba814381a8412130)) = box12133_7_gram20_run0 := by decide +kernel

private theorem box12133_7_gram20_run : box12133_7_gram19_left.bind (run row12133Orientation.signs 25 0xa2858240324042102130324042a1b5802130ba85b084b731b58032404210b498b1989184b084804342a1ba814381a8412130) = box12133_7_gram20_run0 :=
  box12133_7_gram20_run0_eq

private def box12133_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram20_run0 0 0 1 10 (55945995645504) false).map Grid.toRows)
private def box12133_7_gram20_left : Option (Grid 12) := box12133_7_gram20_leftRows.map Grid.ofRows
private theorem box12133_7_gram20_left_eq : splitChild? row12133Orientation.signs box12133_7_gram20_run0 0 0 1 10 (55945995645504) false = box12133_7_gram20_left := by decide +kernel

private def box12133_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram20_run0 0 0 1 10 (55945995645504) true).map Grid.toRows)
private def box12133_7_gram20_right : Option (Grid 12) := box12133_7_gram20_rightRows.map Grid.ofRows
private theorem box12133_7_gram20_right_eq : splitChild? row12133Orientation.signs box12133_7_gram20_run0 0 0 1 10 (55945995645504) true = box12133_7_gram20_right := by decide +kernel

private def box12133_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram20_left.bind (run row12133Orientation.signs 14 0xa2b1ba71b731b3212130321021baba85a285b1a2b2a1ba71a8412130))).map Grid.toRows)
private def box12133_7_gram21_run0 : Option (Grid 12) := box12133_7_gram21_run0Rows.map Grid.ofRows
private theorem box12133_7_gram21_run0_eq : (box12133_7_gram20_left.bind (run row12133Orientation.signs 14 0xa2b1ba71b731b3212130321021baba85a285b1a2b2a1ba71a8412130)) = box12133_7_gram21_run0 := by decide +kernel

private theorem box12133_7_gram21_run : box12133_7_gram20_left.bind (run row12133Orientation.signs 14 0xa2b1ba71b731b3212130321021baba85a285b1a2b2a1ba71a8412130) = box12133_7_gram21_run0 :=
  box12133_7_gram21_run0_eq

def box12133_7_gram21 : Tree 12 := .close 14 0xa2b1ba71b731b3212130321021baba85a285b1a2b2a1ba71a8412130
private theorem box12133_7_gram21_checked : box12133_7_gram21.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram20_left = true :=
  Tree.checkToFrom_close_eq box12133_7_gram21_run (by decide +kernel)

private def box12133_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram20_right.bind (run row12133Orientation.signs 17 0x21b02130b12021b3b1a2b0626032b2a1ba71324042b882a5ba85a285b2a1ba81a841))).map Grid.toRows)
private def box12133_7_gram22_run0 : Option (Grid 12) := box12133_7_gram22_run0Rows.map Grid.ofRows
private theorem box12133_7_gram22_run0_eq : (box12133_7_gram20_right.bind (run row12133Orientation.signs 17 0x21b02130b12021b3b1a2b0626032b2a1ba71324042b882a5ba85a285b2a1ba81a841)) = box12133_7_gram22_run0 := by decide +kernel

private theorem box12133_7_gram22_run : box12133_7_gram20_right.bind (run row12133Orientation.signs 17 0x21b02130b12021b3b1a2b0626032b2a1ba71324042b882a5ba85a285b2a1ba81a841) = box12133_7_gram22_run0 :=
  box12133_7_gram22_run0_eq

def box12133_7_gram22 : Tree 12 := .close 17 0x21b02130b12021b3b1a2b0626032b2a1ba71324042b882a5ba85a285b2a1ba81a841
private theorem box12133_7_gram22_checked : box12133_7_gram22.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram20_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram22_run (by decide +kernel)

def box12133_7_gram20 : Tree 12 := .split 25 0xa2858240324042102130324042a1b5802130ba85b084b731b58032404210b498b1989184b084804342a1ba814381a8412130 1 10 (55945995645504) box12133_7_gram21 box12133_7_gram22
private theorem box12133_7_gram20_checked : box12133_7_gram20.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram19_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram20_run box12133_7_gram20_left_eq box12133_7_gram20_right_eq box12133_7_gram21_checked box12133_7_gram22_checked

private def box12133_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram19_right.bind (run row12133Orientation.signs 16 0x312021b772b632b4b384b243b73132404210b498b198918442a1438140812130))).map Grid.toRows)
private def box12133_7_gram23_run0 : Option (Grid 12) := box12133_7_gram23_run0Rows.map Grid.ofRows
private theorem box12133_7_gram23_run0_eq : (box12133_7_gram19_right.bind (run row12133Orientation.signs 16 0x312021b772b632b4b384b243b73132404210b498b198918442a1438140812130)) = box12133_7_gram23_run0 := by decide +kernel

private theorem box12133_7_gram23_run : box12133_7_gram19_right.bind (run row12133Orientation.signs 16 0x312021b772b632b4b384b243b73132404210b498b198918442a1438140812130) = box12133_7_gram23_run0 :=
  box12133_7_gram23_run0_eq

def box12133_7_gram23 : Tree 12 := .close 16 0x312021b772b632b4b384b243b73132404210b498b198918442a1438140812130
private theorem box12133_7_gram23_checked : box12133_7_gram23.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram19_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram23_run (by decide +kernel)

def box12133_7_gram19 : Tree 12 := .split 7 0x32404210b198918442a143814081 4 8 (40448106293966) box12133_7_gram20 box12133_7_gram23
private theorem box12133_7_gram19_checked : box12133_7_gram19.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram15_right = true :=
  Tree.checkToFrom_split_eq box12133_7_gram19_run box12133_7_gram19_left_eq box12133_7_gram19_right_eq box12133_7_gram20_checked box12133_7_gram23_checked

def box12133_7_gram15 : Tree 12 := .split 0 0x0 1 8 (93488898500248) box12133_7_gram16 box12133_7_gram19
private theorem box12133_7_gram15_checked : box12133_7_gram15.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram11_right = true :=
  Tree.checkToFrom_split_eq box12133_7_gram15_run box12133_7_gram15_left_eq box12133_7_gram15_right_eq box12133_7_gram16_checked box12133_7_gram19_checked

def box12133_7_gram11 : Tree 12 := .split 2 0xb4984381 1 10 (44346197587929) box12133_7_gram12 box12133_7_gram15
private theorem box12133_7_gram11_checked : box12133_7_gram11.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram10_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram11_run box12133_7_gram11_left_eq box12133_7_gram11_right_eq box12133_7_gram12_checked box12133_7_gram15_checked

private def box12133_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram10_right.bind (run row12133Orientation.signs 4 0xba84b184b498b198))).map Grid.toRows)
private def box12133_7_gram24_run0 : Option (Grid 12) := box12133_7_gram24_run0Rows.map Grid.ofRows
private theorem box12133_7_gram24_run0_eq : (box12133_7_gram10_right.bind (run row12133Orientation.signs 4 0xba84b184b498b198)) = box12133_7_gram24_run0 := by decide +kernel

private theorem box12133_7_gram24_run : box12133_7_gram10_right.bind (run row12133Orientation.signs 4 0xba84b184b498b198) = box12133_7_gram24_run0 :=
  box12133_7_gram24_run0_eq

private def box12133_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram24_run0 0 0 1 10 (44346197587929) false).map Grid.toRows)
private def box12133_7_gram24_left : Option (Grid 12) := box12133_7_gram24_leftRows.map Grid.ofRows
private theorem box12133_7_gram24_left_eq : splitChild? row12133Orientation.signs box12133_7_gram24_run0 0 0 1 10 (44346197587929) false = box12133_7_gram24_left := by decide +kernel

private def box12133_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram24_run0 0 0 1 10 (44346197587929) true).map Grid.toRows)
private def box12133_7_gram24_right : Option (Grid 12) := box12133_7_gram24_rightRows.map Grid.ofRows
private theorem box12133_7_gram24_right_eq : splitChild? row12133Orientation.signs box12133_7_gram24_run0 0 0 1 10 (44346197587929) true = box12133_7_gram24_right := by decide +kernel

private def box12133_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram24_left.bind (run row12133Orientation.signs 9 0xa18787b4a873b7a187a174a1a381ba41a841))).map Grid.toRows)
private def box12133_7_gram25_run0 : Option (Grid 12) := box12133_7_gram25_run0Rows.map Grid.ofRows
private theorem box12133_7_gram25_run0_eq : (box12133_7_gram24_left.bind (run row12133Orientation.signs 9 0xa18787b4a873b7a187a174a1a381ba41a841)) = box12133_7_gram25_run0 := by decide +kernel

private theorem box12133_7_gram25_run : box12133_7_gram24_left.bind (run row12133Orientation.signs 9 0xa18787b4a873b7a187a174a1a381ba41a841) = box12133_7_gram25_run0 :=
  box12133_7_gram25_run0_eq

def box12133_7_gram25 : Tree 12 := .close 9 0xa18787b4a873b7a187a174a1a381ba41a841
private theorem box12133_7_gram25_checked : box12133_7_gram25.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram24_left = true :=
  Tree.checkToFrom_close_eq box12133_7_gram25_run (by decide +kernel)

private def box12133_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram24_right.bind (run row12133Orientation.signs 3 0xa850a081a841))).map Grid.toRows)
private def box12133_7_gram26_run0 : Option (Grid 12) := box12133_7_gram26_run0Rows.map Grid.ofRows
private theorem box12133_7_gram26_run0_eq : (box12133_7_gram24_right.bind (run row12133Orientation.signs 3 0xa850a081a841)) = box12133_7_gram26_run0 := by decide +kernel

private theorem box12133_7_gram26_run : box12133_7_gram24_right.bind (run row12133Orientation.signs 3 0xa850a081a841) = box12133_7_gram26_run0 :=
  box12133_7_gram26_run0_eq

private def box12133_7_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram26_run0 0 0 1 8 (93488898500248) false).map Grid.toRows)
private def box12133_7_gram26_left : Option (Grid 12) := box12133_7_gram26_leftRows.map Grid.ofRows
private theorem box12133_7_gram26_left_eq : splitChild? row12133Orientation.signs box12133_7_gram26_run0 0 0 1 8 (93488898500248) false = box12133_7_gram26_left := by decide +kernel

private def box12133_7_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram26_run0 0 0 1 8 (93488898500248) true).map Grid.toRows)
private def box12133_7_gram26_right : Option (Grid 12) := box12133_7_gram26_rightRows.map Grid.ofRows
private theorem box12133_7_gram26_right_eq : splitChild? row12133Orientation.signs box12133_7_gram26_run0 0 0 1 8 (93488898500248) true = box12133_7_gram26_right := by decide +kernel

private def box12133_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram26_left.bind (run row12133Orientation.signs 9 0xa87187b47483a87387a1a3814381a8418731))).map Grid.toRows)
private def box12133_7_gram27_run0 : Option (Grid 12) := box12133_7_gram27_run0Rows.map Grid.ofRows
private theorem box12133_7_gram27_run0_eq : (box12133_7_gram26_left.bind (run row12133Orientation.signs 9 0xa87187b47483a87387a1a3814381a8418731)) = box12133_7_gram27_run0 := by decide +kernel

private theorem box12133_7_gram27_run : box12133_7_gram26_left.bind (run row12133Orientation.signs 9 0xa87187b47483a87387a1a3814381a8418731) = box12133_7_gram27_run0 :=
  box12133_7_gram27_run0_eq

def box12133_7_gram27 : Tree 12 := .close 9 0xa87187b47483a87387a1a3814381a8418731
private theorem box12133_7_gram27_checked : box12133_7_gram27.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram26_left = true :=
  Tree.checkToFrom_close_eq box12133_7_gram27_run (by decide +kernel)

private def box12133_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram26_right.bind (run row12133Orientation.signs 11 0x40b8b06260b3b24332404210b08442a1438140818031))).map Grid.toRows)
private def box12133_7_gram28_run0 : Option (Grid 12) := box12133_7_gram28_run0Rows.map Grid.ofRows
private theorem box12133_7_gram28_run0_eq : (box12133_7_gram26_right.bind (run row12133Orientation.signs 11 0x40b8b06260b3b24332404210b08442a1438140818031)) = box12133_7_gram28_run0 := by decide +kernel

private theorem box12133_7_gram28_run : box12133_7_gram26_right.bind (run row12133Orientation.signs 11 0x40b8b06260b3b24332404210b08442a1438140818031) = box12133_7_gram28_run0 :=
  box12133_7_gram28_run0_eq

def box12133_7_gram28 : Tree 12 := .close 11 0x40b8b06260b3b24332404210b08442a1438140818031
private theorem box12133_7_gram28_checked : box12133_7_gram28.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram26_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram28_run (by decide +kernel)

def box12133_7_gram26 : Tree 12 := .split 3 0xa850a081a841 1 8 (93488898500248) box12133_7_gram27 box12133_7_gram28
private theorem box12133_7_gram26_checked : box12133_7_gram26.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram24_right = true :=
  Tree.checkToFrom_split_eq box12133_7_gram26_run box12133_7_gram26_left_eq box12133_7_gram26_right_eq box12133_7_gram27_checked box12133_7_gram28_checked

def box12133_7_gram24 : Tree 12 := .split 4 0xba84b184b498b198 1 10 (44346197587929) box12133_7_gram25 box12133_7_gram26
private theorem box12133_7_gram24_checked : box12133_7_gram24.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram10_right = true :=
  Tree.checkToFrom_split_eq box12133_7_gram24_run box12133_7_gram24_left_eq box12133_7_gram24_right_eq box12133_7_gram25_checked box12133_7_gram26_checked

def box12133_7_gram10 : Tree 12 := .split 2 0x40818731 4 8 (59749611115153) box12133_7_gram11 box12133_7_gram24
private theorem box12133_7_gram10_checked : box12133_7_gram10.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box12133_7_gram10_run box12133_7_gram10_left_eq box12133_7_gram10_right_eq box12133_7_gram11_checked box12133_7_gram24_checked

def box12133_7_gram4 : Tree 12 := .split 1 0xa041 1 8 (70838004121503) box12133_7_gram5 box12133_7_gram10
theorem box12133_7_gram4_checked : box12133_7_gram4.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram4_run box12133_7_gram4_left_eq box12133_7_gram4_right_eq box12133_7_gram5_checked box12133_7_gram10_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
