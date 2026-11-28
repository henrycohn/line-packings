module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box06.Bounds

/-! # Gram checks for row 12133 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram3_left.bind (run row12133Orientation.signs 2 0x42a1a041))).map Grid.toRows)
private def box12133_6_gram4_run0 : Option (Grid 12) := box12133_6_gram4_run0Rows.map Grid.ofRows
private theorem box12133_6_gram4_run0_eq : (box12133_6_gram3_left.bind (run row12133Orientation.signs 2 0x42a1a041)) = box12133_6_gram4_run0 := by decide +kernel

private theorem box12133_6_gram4_run : box12133_6_gram3_left.bind (run row12133Orientation.signs 2 0x42a1a041) = box12133_6_gram4_run0 :=
  box12133_6_gram4_run0_eq

private def box12133_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram4_run0 0 0 1 8 (69984104083915) false).map Grid.toRows)
private def box12133_6_gram4_left : Option (Grid 12) := box12133_6_gram4_leftRows.map Grid.ofRows
private theorem box12133_6_gram4_left_eq : splitChild? row12133Orientation.signs box12133_6_gram4_run0 0 0 1 8 (69984104083915) false = box12133_6_gram4_left := by decide +kernel

private def box12133_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram4_run0 0 0 1 8 (69984104083915) true).map Grid.toRows)
private def box12133_6_gram4_right : Option (Grid 12) := box12133_6_gram4_rightRows.map Grid.ofRows
private theorem box12133_6_gram4_right_eq : splitChild? row12133Orientation.signs box12133_6_gram4_run0 0 0 1 8 (69984104083915) true = box12133_6_gram4_right := by decide +kernel

private def box12133_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram4_left.bind (run row12133Orientation.signs 6 0x87a1a850a210a081a8418731))).map Grid.toRows)
private def box12133_6_gram5_run0 : Option (Grid 12) := box12133_6_gram5_run0Rows.map Grid.ofRows
private theorem box12133_6_gram5_run0_eq : (box12133_6_gram4_left.bind (run row12133Orientation.signs 6 0x87a1a850a210a081a8418731)) = box12133_6_gram5_run0 := by decide +kernel

private theorem box12133_6_gram5_run : box12133_6_gram4_left.bind (run row12133Orientation.signs 6 0x87a1a850a210a081a8418731) = box12133_6_gram5_run0 :=
  box12133_6_gram5_run0_eq

private def box12133_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram5_run0 0 0 4 8 (58814140639893) false).map Grid.toRows)
private def box12133_6_gram5_left : Option (Grid 12) := box12133_6_gram5_leftRows.map Grid.ofRows
private theorem box12133_6_gram5_left_eq : splitChild? row12133Orientation.signs box12133_6_gram5_run0 0 0 4 8 (58814140639893) false = box12133_6_gram5_left := by decide +kernel

private def box12133_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram5_run0 0 0 4 8 (58814140639893) true).map Grid.toRows)
private def box12133_6_gram5_right : Option (Grid 12) := box12133_6_gram5_rightRows.map Grid.ofRows
private theorem box12133_6_gram5_right_eq : splitChild? row12133Orientation.signs box12133_6_gram5_run0 0 0 4 8 (58814140639893) true = box12133_6_gram5_right := by decide +kernel

private def box12133_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram5_left.bind (run row12133Orientation.signs 32 0x87a1a87181a7a87387a1a87387a1a320a87387a132404210a87387a142a12130a320a87387a132404210a87342a12130a3203240421042a121303240431042104081))).map Grid.toRows)
private def box12133_6_gram6_run0 : Option (Grid 12) := box12133_6_gram6_run0Rows.map Grid.ofRows
private theorem box12133_6_gram6_run0_eq : (box12133_6_gram5_left.bind (run row12133Orientation.signs 32 0x87a1a87181a7a87387a1a87387a1a320a87387a132404210a87387a142a12130a320a87387a132404210a87342a12130a3203240421042a121303240431042104081)) = box12133_6_gram6_run0 := by decide +kernel

private def box12133_6_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram6_run0.bind (run row12133Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box12133_6_gram6_run32 : Option (Grid 12) := box12133_6_gram6_run32Rows.map Grid.ofRows
private theorem box12133_6_gram6_run32_eq : (box12133_6_gram6_run0.bind (run row12133Orientation.signs 1 0x87a1)) = box12133_6_gram6_run32 := by decide +kernel

private theorem box12133_6_gram6_run : box12133_6_gram5_left.bind (run row12133Orientation.signs 33 0x87a1a87181a7a87387a1a87387a1a320a87387a132404210a87387a142a12130a320a87387a132404210a87342a12130a3203240421042a121303240431042104081) = box12133_6_gram6_run32 :=
  run_from_eq row12133Orientation.signs 32 1 0x87a1a87181a7a87387a1a87387a1a320a87387a132404210a87387a142a12130a320a87387a132404210a87342a12130a3203240421042a121303240431042104081 box12133_6_gram6_run0_eq (box12133_6_gram6_run32_eq)

def box12133_6_gram6 : Tree 12 := .close 33 0x87a1a87181a7a87387a1a87387a1a320a87387a132404210a87387a142a12130a320a87387a132404210a87342a12130a3203240421042a121303240431042104081
private theorem box12133_6_gram6_checked : box12133_6_gram6.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box12133_6_gram6_run (by decide +kernel)

private def box12133_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram5_right.bind (run row12133Orientation.signs 10 0xa320321021a882a7a38787a182a1a081a871a841))).map Grid.toRows)
private def box12133_6_gram7_run0 : Option (Grid 12) := box12133_6_gram7_run0Rows.map Grid.ofRows
private theorem box12133_6_gram7_run0_eq : (box12133_6_gram5_right.bind (run row12133Orientation.signs 10 0xa320321021a882a7a38787a182a1a081a871a841)) = box12133_6_gram7_run0 := by decide +kernel

private theorem box12133_6_gram7_run : box12133_6_gram5_right.bind (run row12133Orientation.signs 10 0xa320321021a882a7a38787a182a1a081a871a841) = box12133_6_gram7_run0 :=
  box12133_6_gram7_run0_eq

def box12133_6_gram7 : Tree 12 := .close 10 0xa320321021a882a7a38787a182a1a081a871a841
private theorem box12133_6_gram7_checked : box12133_6_gram7.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram7_run (by decide +kernel)

def box12133_6_gram5 : Tree 12 := .split 6 0x87a1a850a210a081a8418731 4 8 (58814140639893) box12133_6_gram6 box12133_6_gram7
private theorem box12133_6_gram5_checked : box12133_6_gram5.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram5_run box12133_6_gram5_left_eq box12133_6_gram5_right_eq box12133_6_gram6_checked box12133_6_gram7_checked

private def box12133_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram4_right.bind (run row12133Orientation.signs 2 0x40818731))).map Grid.toRows)
private def box12133_6_gram8_run0 : Option (Grid 12) := box12133_6_gram8_run0Rows.map Grid.ofRows
private theorem box12133_6_gram8_run0_eq : (box12133_6_gram4_right.bind (run row12133Orientation.signs 2 0x40818731)) = box12133_6_gram8_run0 := by decide +kernel

private theorem box12133_6_gram8_run : box12133_6_gram4_right.bind (run row12133Orientation.signs 2 0x40818731) = box12133_6_gram8_run0 :=
  box12133_6_gram8_run0_eq

private def box12133_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram8_run0 0 0 4 8 (58814140639893) false).map Grid.toRows)
private def box12133_6_gram8_left : Option (Grid 12) := box12133_6_gram8_leftRows.map Grid.ofRows
private theorem box12133_6_gram8_left_eq : splitChild? row12133Orientation.signs box12133_6_gram8_run0 0 0 4 8 (58814140639893) false = box12133_6_gram8_left := by decide +kernel

private def box12133_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram8_run0 0 0 4 8 (58814140639893) true).map Grid.toRows)
private def box12133_6_gram8_right : Option (Grid 12) := box12133_6_gram8_rightRows.map Grid.ofRows
private theorem box12133_6_gram8_right_eq : splitChild? row12133Orientation.signs box12133_6_gram8_run0 0 0 4 8 (58814140639893) true = box12133_6_gram8_right := by decide +kernel

private def box12133_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram8_left.bind (run row12133Orientation.signs 2 0xb4984381))).map Grid.toRows)
private def box12133_6_gram9_run0 : Option (Grid 12) := box12133_6_gram9_run0Rows.map Grid.ofRows
private theorem box12133_6_gram9_run0_eq : (box12133_6_gram8_left.bind (run row12133Orientation.signs 2 0xb4984381)) = box12133_6_gram9_run0 := by decide +kernel

private theorem box12133_6_gram9_run : box12133_6_gram8_left.bind (run row12133Orientation.signs 2 0xb4984381) = box12133_6_gram9_run0 :=
  box12133_6_gram9_run0_eq

private def box12133_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram9_run0 0 0 1 10 (43352836386111) false).map Grid.toRows)
private def box12133_6_gram9_left : Option (Grid 12) := box12133_6_gram9_leftRows.map Grid.ofRows
private theorem box12133_6_gram9_left_eq : splitChild? row12133Orientation.signs box12133_6_gram9_run0 0 0 1 10 (43352836386111) false = box12133_6_gram9_left := by decide +kernel

private def box12133_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram9_run0 0 0 1 10 (43352836386111) true).map Grid.toRows)
private def box12133_6_gram9_right : Option (Grid 12) := box12133_6_gram9_rightRows.map Grid.ofRows
private theorem box12133_6_gram9_right_eq : splitChild? row12133Orientation.signs box12133_6_gram9_run0 0 0 1 10 (43352836386111) true = box12133_6_gram9_right := by decide +kernel

private def box12133_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram9_left.bind (run row12133Orientation.signs 6 0x3240421021303240421042a1))).map Grid.toRows)
private def box12133_6_gram10_run0 : Option (Grid 12) := box12133_6_gram10_run0Rows.map Grid.ofRows
private theorem box12133_6_gram10_run0_eq : (box12133_6_gram9_left.bind (run row12133Orientation.signs 6 0x3240421021303240421042a1)) = box12133_6_gram10_run0 := by decide +kernel

private theorem box12133_6_gram10_run : box12133_6_gram9_left.bind (run row12133Orientation.signs 6 0x3240421021303240421042a1) = box12133_6_gram10_run0 :=
  box12133_6_gram10_run0_eq

private def box12133_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram10_run0 0 0 1 8 (92715742484436) false).map Grid.toRows)
private def box12133_6_gram10_left : Option (Grid 12) := box12133_6_gram10_leftRows.map Grid.ofRows
private theorem box12133_6_gram10_left_eq : splitChild? row12133Orientation.signs box12133_6_gram10_run0 0 0 1 8 (92715742484436) false = box12133_6_gram10_left := by decide +kernel

private def box12133_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram10_run0 0 0 1 8 (92715742484436) true).map Grid.toRows)
private def box12133_6_gram10_right : Option (Grid 12) := box12133_6_gram10_rightRows.map Grid.ofRows
private theorem box12133_6_gram10_right_eq : splitChild? row12133Orientation.signs box12133_6_gram10_run0 0 0 1 8 (92715742484436) true = box12133_6_gram10_right := by decide +kernel

private def box12133_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram10_left.bind (run row12133Orientation.signs 8 0x81a7a87387a1a850a320a081a8418731))).map Grid.toRows)
private def box12133_6_gram11_run0 : Option (Grid 12) := box12133_6_gram11_run0Rows.map Grid.ofRows
private theorem box12133_6_gram11_run0_eq : (box12133_6_gram10_left.bind (run row12133Orientation.signs 8 0x81a7a87387a1a850a320a081a8418731)) = box12133_6_gram11_run0 := by decide +kernel

private theorem box12133_6_gram11_run : box12133_6_gram10_left.bind (run row12133Orientation.signs 8 0x81a7a87387a1a850a320a081a8418731) = box12133_6_gram11_run0 :=
  box12133_6_gram11_run0_eq

def box12133_6_gram11 : Tree 12 := .close 8 0x81a7a87387a1a850a320a081a8418731
private theorem box12133_6_gram11_checked : box12133_6_gram11.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box12133_6_gram11_run (by decide +kernel)

private def box12133_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram10_right.bind (run row12133Orientation.signs 32 0xb098b06260329081b2319180324021404320421090b8b184b08442b3b062b4326032213042103210b2432140213042b332404210b198918490844381408180312130))).map Grid.toRows)
private def box12133_6_gram12_run0 : Option (Grid 12) := box12133_6_gram12_run0Rows.map Grid.ofRows
private theorem box12133_6_gram12_run0_eq : (box12133_6_gram10_right.bind (run row12133Orientation.signs 32 0xb098b06260329081b2319180324021404320421090b8b184b08442b3b062b4326032213042103210b2432140213042b332404210b198918490844381408180312130)) = box12133_6_gram12_run0 := by decide +kernel

private def box12133_6_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram12_run0.bind (run row12133Orientation.signs 1 0xb098))).map Grid.toRows)
private def box12133_6_gram12_run32 : Option (Grid 12) := box12133_6_gram12_run32Rows.map Grid.ofRows
private theorem box12133_6_gram12_run32_eq : (box12133_6_gram12_run0.bind (run row12133Orientation.signs 1 0xb098)) = box12133_6_gram12_run32 := by decide +kernel

private theorem box12133_6_gram12_run : box12133_6_gram10_right.bind (run row12133Orientation.signs 33 0xb098b06260329081b2319180324021404320421090b8b184b08442b3b062b4326032213042103210b2432140213042b332404210b198918490844381408180312130) = box12133_6_gram12_run32 :=
  run_from_eq row12133Orientation.signs 32 1 0xb098b06260329081b2319180324021404320421090b8b184b08442b3b062b4326032213042103210b2432140213042b332404210b198918490844381408180312130 box12133_6_gram12_run0_eq (box12133_6_gram12_run32_eq)

def box12133_6_gram12 : Tree 12 := .close 33 0xb098b06260329081b2319180324021404320421090b8b184b08442b3b062b4326032213042103210b2432140213042b332404210b198918490844381408180312130
private theorem box12133_6_gram12_checked : box12133_6_gram12.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram12_run (by decide +kernel)

def box12133_6_gram10 : Tree 12 := .split 6 0x3240421021303240421042a1 1 8 (92715742484436) box12133_6_gram11 box12133_6_gram12
private theorem box12133_6_gram10_checked : box12133_6_gram10.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram9_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram10_run box12133_6_gram10_left_eq box12133_6_gram10_right_eq box12133_6_gram11_checked box12133_6_gram12_checked

private theorem box12133_6_gram13_run : box12133_6_gram9_right.bind (run row12133Orientation.signs 0 0x0) = box12133_6_gram9_right :=
  run_from_zero row12133Orientation.signs 0 box12133_6_gram9_right

private def box12133_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram9_right 0 0 1 8 (92715742484436) false).map Grid.toRows)
private def box12133_6_gram13_left : Option (Grid 12) := box12133_6_gram13_leftRows.map Grid.ofRows
private theorem box12133_6_gram13_left_eq : splitChild? row12133Orientation.signs box12133_6_gram9_right 0 0 1 8 (92715742484436) false = box12133_6_gram13_left := by decide +kernel

private def box12133_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram9_right 0 0 1 8 (92715742484436) true).map Grid.toRows)
private def box12133_6_gram13_right : Option (Grid 12) := box12133_6_gram13_rightRows.map Grid.ofRows
private theorem box12133_6_gram13_right_eq : splitChild? row12133Orientation.signs box12133_6_gram9_right 0 0 1 8 (92715742484436) true = box12133_6_gram13_right := by decide +kernel

private def box12133_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram13_left.bind (run row12133Orientation.signs 24 0x3240421042a121303240421042a121303240421021303240421042a12130a041b58032404210b0844381408187318031))).map Grid.toRows)
private def box12133_6_gram14_run0 : Option (Grid 12) := box12133_6_gram14_run0Rows.map Grid.ofRows
private theorem box12133_6_gram14_run0_eq : (box12133_6_gram13_left.bind (run row12133Orientation.signs 24 0x3240421042a121303240421042a121303240421021303240421042a12130a041b58032404210b0844381408187318031)) = box12133_6_gram14_run0 := by decide +kernel

private theorem box12133_6_gram14_run : box12133_6_gram13_left.bind (run row12133Orientation.signs 24 0x3240421042a121303240421042a121303240421021303240421042a12130a041b58032404210b0844381408187318031) = box12133_6_gram14_run0 :=
  box12133_6_gram14_run0_eq

private def box12133_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram14_run0 0 0 4 8 (39439124362935) false).map Grid.toRows)
private def box12133_6_gram14_left : Option (Grid 12) := box12133_6_gram14_leftRows.map Grid.ofRows
private theorem box12133_6_gram14_left_eq : splitChild? row12133Orientation.signs box12133_6_gram14_run0 0 0 4 8 (39439124362935) false = box12133_6_gram14_left := by decide +kernel

private def box12133_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram14_run0 0 0 4 8 (39439124362935) true).map Grid.toRows)
private def box12133_6_gram14_right : Option (Grid 12) := box12133_6_gram14_rightRows.map Grid.ofRows
private theorem box12133_6_gram14_right_eq : splitChild? row12133Orientation.signs box12133_6_gram14_run0 0 0 4 8 (39439124362935) true = box12133_6_gram14_right := by decide +kernel

private def box12133_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram14_left.bind (run row12133Orientation.signs 31 0xba71ba21ba4021402130b42042b8b184b084b762b062b4326032b2a172a1ba8132404210b498b19872b682a5ba85a2859184b2434381a871a84182402130))).map Grid.toRows)
private def box12133_6_gram15_run0 : Option (Grid 12) := box12133_6_gram15_run0Rows.map Grid.ofRows
private theorem box12133_6_gram15_run0_eq : (box12133_6_gram14_left.bind (run row12133Orientation.signs 31 0xba71ba21ba4021402130b42042b8b184b084b762b062b4326032b2a172a1ba8132404210b498b19872b682a5ba85a2859184b2434381a871a84182402130)) = box12133_6_gram15_run0 := by decide +kernel

private theorem box12133_6_gram15_run : box12133_6_gram14_left.bind (run row12133Orientation.signs 31 0xba71ba21ba4021402130b42042b8b184b084b762b062b4326032b2a172a1ba8132404210b498b19872b682a5ba85a2859184b2434381a871a84182402130) = box12133_6_gram15_run0 :=
  box12133_6_gram15_run0_eq

def box12133_6_gram15 : Tree 12 := .close 31 0xba71ba21ba4021402130b42042b8b184b084b762b062b4326032b2a172a1ba8132404210b498b19872b682a5ba85a2859184b2434381a871a84182402130
private theorem box12133_6_gram15_checked : box12133_6_gram15.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram14_left = true :=
  Tree.checkToFrom_close_eq box12133_6_gram15_run (by decide +kernel)

private def box12133_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram14_right.bind (run row12133Orientation.signs 10 0xb7a1ba81b731ba21b198ba85a2859184a8418240))).map Grid.toRows)
private def box12133_6_gram16_run0 : Option (Grid 12) := box12133_6_gram16_run0Rows.map Grid.ofRows
private theorem box12133_6_gram16_run0_eq : (box12133_6_gram14_right.bind (run row12133Orientation.signs 10 0xb7a1ba81b731ba21b198ba85a2859184a8418240)) = box12133_6_gram16_run0 := by decide +kernel

private theorem box12133_6_gram16_run : box12133_6_gram14_right.bind (run row12133Orientation.signs 10 0xb7a1ba81b731ba21b198ba85a2859184a8418240) = box12133_6_gram16_run0 :=
  box12133_6_gram16_run0_eq

def box12133_6_gram16 : Tree 12 := .close 10 0xb7a1ba81b731ba21b198ba85a2859184a8418240
private theorem box12133_6_gram16_checked : box12133_6_gram16.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram14_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram16_run (by decide +kernel)

def box12133_6_gram14 : Tree 12 := .split 24 0x3240421042a121303240421042a121303240421021303240421042a12130a041b58032404210b0844381408187318031 4 8 (39439124362935) box12133_6_gram15 box12133_6_gram16
private theorem box12133_6_gram14_checked : box12133_6_gram14.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram13_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram14_run box12133_6_gram14_left_eq box12133_6_gram14_right_eq box12133_6_gram15_checked box12133_6_gram16_checked

private def box12133_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram13_right.bind (run row12133Orientation.signs 7 0x32404210b198918442a143814081))).map Grid.toRows)
private def box12133_6_gram17_run0 : Option (Grid 12) := box12133_6_gram17_run0Rows.map Grid.ofRows
private theorem box12133_6_gram17_run0_eq : (box12133_6_gram13_right.bind (run row12133Orientation.signs 7 0x32404210b198918442a143814081)) = box12133_6_gram17_run0 := by decide +kernel

private theorem box12133_6_gram17_run : box12133_6_gram13_right.bind (run row12133Orientation.signs 7 0x32404210b198918442a143814081) = box12133_6_gram17_run0 :=
  box12133_6_gram17_run0_eq

private def box12133_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram17_run0 0 0 4 8 (39439124362935) false).map Grid.toRows)
private def box12133_6_gram17_left : Option (Grid 12) := box12133_6_gram17_leftRows.map Grid.ofRows
private theorem box12133_6_gram17_left_eq : splitChild? row12133Orientation.signs box12133_6_gram17_run0 0 0 4 8 (39439124362935) false = box12133_6_gram17_left := by decide +kernel

private def box12133_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram17_run0 0 0 4 8 (39439124362935) true).map Grid.toRows)
private def box12133_6_gram17_right : Option (Grid 12) := box12133_6_gram17_rightRows.map Grid.ofRows
private theorem box12133_6_gram17_right_eq : splitChild? row12133Orientation.signs box12133_6_gram17_run0 0 0 4 8 (39439124362935) true = box12133_6_gram17_right := by decide +kernel

private def box12133_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram17_left.bind (run row12133Orientation.signs 24 0x824032404210ba8542a1b5802130a285b084b731824032404210b498b398b19893849184804342a1ba814381a8412130))).map Grid.toRows)
private def box12133_6_gram18_run0 : Option (Grid 12) := box12133_6_gram18_run0Rows.map Grid.ofRows
private theorem box12133_6_gram18_run0_eq : (box12133_6_gram17_left.bind (run row12133Orientation.signs 24 0x824032404210ba8542a1b5802130a285b084b731824032404210b498b398b19893849184804342a1ba814381a8412130)) = box12133_6_gram18_run0 := by decide +kernel

private theorem box12133_6_gram18_run : box12133_6_gram17_left.bind (run row12133Orientation.signs 24 0x824032404210ba8542a1b5802130a285b084b731824032404210b498b398b19893849184804342a1ba814381a8412130) = box12133_6_gram18_run0 :=
  box12133_6_gram18_run0_eq

private def box12133_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram18_run0 0 0 1 10 (54997200536177) false).map Grid.toRows)
private def box12133_6_gram18_left : Option (Grid 12) := box12133_6_gram18_leftRows.map Grid.ofRows
private theorem box12133_6_gram18_left_eq : splitChild? row12133Orientation.signs box12133_6_gram18_run0 0 0 1 10 (54997200536177) false = box12133_6_gram18_left := by decide +kernel

private def box12133_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram18_run0 0 0 1 10 (54997200536177) true).map Grid.toRows)
private def box12133_6_gram18_right : Option (Grid 12) := box12133_6_gram18_rightRows.map Grid.ofRows
private theorem box12133_6_gram18_right_eq : splitChild? row12133Orientation.signs box12133_6_gram18_run0 0 0 1 10 (54997200536177) true = box12133_6_gram18_right := by decide +kernel

private def box12133_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram18_left.bind (run row12133Orientation.signs 10 0x32b12130321021baba85a285b1a2b2a1ba71a841))).map Grid.toRows)
private def box12133_6_gram19_run0 : Option (Grid 12) := box12133_6_gram19_run0Rows.map Grid.ofRows
private theorem box12133_6_gram19_run0_eq : (box12133_6_gram18_left.bind (run row12133Orientation.signs 10 0x32b12130321021baba85a285b1a2b2a1ba71a841)) = box12133_6_gram19_run0 := by decide +kernel

private theorem box12133_6_gram19_run : box12133_6_gram18_left.bind (run row12133Orientation.signs 10 0x32b12130321021baba85a285b1a2b2a1ba71a841) = box12133_6_gram19_run0 :=
  box12133_6_gram19_run0_eq

def box12133_6_gram19 : Tree 12 := .close 10 0x32b12130321021baba85a285b1a2b2a1ba71a841
private theorem box12133_6_gram19_checked : box12133_6_gram19.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram18_left = true :=
  Tree.checkToFrom_close_eq box12133_6_gram19_run (by decide +kernel)

private def box12133_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram18_right.bind (run row12133Orientation.signs 24 0xb120b21021a442b3b1a2b0626032b2a1ba71b731324021304210321021ba42b882a5ba85a285b1a2b2a1ba81a8412130))).map Grid.toRows)
private def box12133_6_gram20_run0 : Option (Grid 12) := box12133_6_gram20_run0Rows.map Grid.ofRows
private theorem box12133_6_gram20_run0_eq : (box12133_6_gram18_right.bind (run row12133Orientation.signs 24 0xb120b21021a442b3b1a2b0626032b2a1ba71b731324021304210321021ba42b882a5ba85a285b1a2b2a1ba81a8412130)) = box12133_6_gram20_run0 := by decide +kernel

private theorem box12133_6_gram20_run : box12133_6_gram18_right.bind (run row12133Orientation.signs 24 0xb120b21021a442b3b1a2b0626032b2a1ba71b731324021304210321021ba42b882a5ba85a285b1a2b2a1ba81a8412130) = box12133_6_gram20_run0 :=
  box12133_6_gram20_run0_eq

def box12133_6_gram20 : Tree 12 := .close 24 0xb120b21021a442b3b1a2b0626032b2a1ba71b731324021304210321021ba42b882a5ba85a285b1a2b2a1ba81a8412130
private theorem box12133_6_gram20_checked : box12133_6_gram20.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram18_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram20_run (by decide +kernel)

def box12133_6_gram18 : Tree 12 := .split 24 0x824032404210ba8542a1b5802130a285b084b731824032404210b498b398b19893849184804342a1ba814381a8412130 1 10 (54997200536177) box12133_6_gram19 box12133_6_gram20
private theorem box12133_6_gram18_checked : box12133_6_gram18.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram17_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram18_run box12133_6_gram18_left_eq box12133_6_gram18_right_eq box12133_6_gram19_checked box12133_6_gram20_checked

private def box12133_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram17_right.bind (run row12133Orientation.signs 17 0x312021b772b632b4b384b184b243b73132404210b498b198918442a1438140812130))).map Grid.toRows)
private def box12133_6_gram21_run0 : Option (Grid 12) := box12133_6_gram21_run0Rows.map Grid.ofRows
private theorem box12133_6_gram21_run0_eq : (box12133_6_gram17_right.bind (run row12133Orientation.signs 17 0x312021b772b632b4b384b184b243b73132404210b498b198918442a1438140812130)) = box12133_6_gram21_run0 := by decide +kernel

private theorem box12133_6_gram21_run : box12133_6_gram17_right.bind (run row12133Orientation.signs 17 0x312021b772b632b4b384b184b243b73132404210b498b198918442a1438140812130) = box12133_6_gram21_run0 :=
  box12133_6_gram21_run0_eq

def box12133_6_gram21 : Tree 12 := .close 17 0x312021b772b632b4b384b184b243b73132404210b498b198918442a1438140812130
private theorem box12133_6_gram21_checked : box12133_6_gram21.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram17_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram21_run (by decide +kernel)

def box12133_6_gram17 : Tree 12 := .split 7 0x32404210b198918442a143814081 4 8 (39439124362935) box12133_6_gram18 box12133_6_gram21
private theorem box12133_6_gram17_checked : box12133_6_gram17.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram13_right = true :=
  Tree.checkToFrom_split_eq box12133_6_gram17_run box12133_6_gram17_left_eq box12133_6_gram17_right_eq box12133_6_gram18_checked box12133_6_gram21_checked

def box12133_6_gram13 : Tree 12 := .split 0 0x0 1 8 (92715742484436) box12133_6_gram14 box12133_6_gram17
private theorem box12133_6_gram13_checked : box12133_6_gram13.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram9_right = true :=
  Tree.checkToFrom_split_eq box12133_6_gram13_run box12133_6_gram13_left_eq box12133_6_gram13_right_eq box12133_6_gram14_checked box12133_6_gram17_checked

def box12133_6_gram9 : Tree 12 := .split 2 0xb4984381 1 10 (43352836386111) box12133_6_gram10 box12133_6_gram13
private theorem box12133_6_gram9_checked : box12133_6_gram9.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram8_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram9_run box12133_6_gram9_left_eq box12133_6_gram9_right_eq box12133_6_gram10_checked box12133_6_gram13_checked

private def box12133_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram8_right.bind (run row12133Orientation.signs 10 0xba84a850b184a041b7314310b498b19891844081))).map Grid.toRows)
private def box12133_6_gram22_run0 : Option (Grid 12) := box12133_6_gram22_run0Rows.map Grid.ofRows
private theorem box12133_6_gram22_run0_eq : (box12133_6_gram8_right.bind (run row12133Orientation.signs 10 0xba84a850b184a041b7314310b498b19891844081)) = box12133_6_gram22_run0 := by decide +kernel

private theorem box12133_6_gram22_run : box12133_6_gram8_right.bind (run row12133Orientation.signs 10 0xba84a850b184a041b7314310b498b19891844081) = box12133_6_gram22_run0 :=
  box12133_6_gram22_run0_eq

private def box12133_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram22_run0 0 0 1 10 (43352836386111) false).map Grid.toRows)
private def box12133_6_gram22_left : Option (Grid 12) := box12133_6_gram22_leftRows.map Grid.ofRows
private theorem box12133_6_gram22_left_eq : splitChild? row12133Orientation.signs box12133_6_gram22_run0 0 0 1 10 (43352836386111) false = box12133_6_gram22_left := by decide +kernel

private def box12133_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram22_run0 0 0 1 10 (43352836386111) true).map Grid.toRows)
private def box12133_6_gram22_right : Option (Grid 12) := box12133_6_gram22_rightRows.map Grid.ofRows
private theorem box12133_6_gram22_right_eq : splitChild? row12133Orientation.signs box12133_6_gram22_run0 0 0 1 10 (43352836386111) true = box12133_6_gram22_right := by decide +kernel

private def box12133_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram22_left.bind (run row12133Orientation.signs 10 0x81a787b4b78471b3748374b1b7a187a1ba41a841))).map Grid.toRows)
private def box12133_6_gram23_run0 : Option (Grid 12) := box12133_6_gram23_run0Rows.map Grid.ofRows
private theorem box12133_6_gram23_run0_eq : (box12133_6_gram22_left.bind (run row12133Orientation.signs 10 0x81a787b4b78471b3748374b1b7a187a1ba41a841)) = box12133_6_gram23_run0 := by decide +kernel

private theorem box12133_6_gram23_run : box12133_6_gram22_left.bind (run row12133Orientation.signs 10 0x81a787b4b78471b3748374b1b7a187a1ba41a841) = box12133_6_gram23_run0 :=
  box12133_6_gram23_run0_eq

def box12133_6_gram23 : Tree 12 := .close 10 0x81a787b4b78471b3748374b1b7a187a1ba41a841
private theorem box12133_6_gram23_checked : box12133_6_gram23.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram22_left = true :=
  Tree.checkToFrom_close_eq box12133_6_gram23_run (by decide +kernel)

private def box12133_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram22_right.bind (run row12133Orientation.signs 7 0x3240421042a121303240421042a1))).map Grid.toRows)
private def box12133_6_gram24_run0 : Option (Grid 12) := box12133_6_gram24_run0Rows.map Grid.ofRows
private theorem box12133_6_gram24_run0_eq : (box12133_6_gram22_right.bind (run row12133Orientation.signs 7 0x3240421042a121303240421042a1)) = box12133_6_gram24_run0 := by decide +kernel

private theorem box12133_6_gram24_run : box12133_6_gram22_right.bind (run row12133Orientation.signs 7 0x3240421042a121303240421042a1) = box12133_6_gram24_run0 :=
  box12133_6_gram24_run0_eq

private def box12133_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram24_run0 0 0 1 8 (92715742484436) false).map Grid.toRows)
private def box12133_6_gram24_left : Option (Grid 12) := box12133_6_gram24_leftRows.map Grid.ofRows
private theorem box12133_6_gram24_left_eq : splitChild? row12133Orientation.signs box12133_6_gram24_run0 0 0 1 8 (92715742484436) false = box12133_6_gram24_left := by decide +kernel

private def box12133_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram24_run0 0 0 1 8 (92715742484436) true).map Grid.toRows)
private def box12133_6_gram24_right : Option (Grid 12) := box12133_6_gram24_rightRows.map Grid.ofRows
private theorem box12133_6_gram24_right_eq : splitChild? row12133Orientation.signs box12133_6_gram24_run0 0 0 1 8 (92715742484436) true = box12133_6_gram24_right := by decide +kernel

private def box12133_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram24_left.bind (run row12133Orientation.signs 7 0xa87181a7a87387a1a381a8418731))).map Grid.toRows)
private def box12133_6_gram25_run0 : Option (Grid 12) := box12133_6_gram25_run0Rows.map Grid.ofRows
private theorem box12133_6_gram25_run0_eq : (box12133_6_gram24_left.bind (run row12133Orientation.signs 7 0xa87181a7a87387a1a381a8418731)) = box12133_6_gram25_run0 := by decide +kernel

private theorem box12133_6_gram25_run : box12133_6_gram24_left.bind (run row12133Orientation.signs 7 0xa87181a7a87387a1a381a8418731) = box12133_6_gram25_run0 :=
  box12133_6_gram25_run0_eq

def box12133_6_gram25 : Tree 12 := .close 7 0xa87181a7a87387a1a381a8418731
private theorem box12133_6_gram25_checked : box12133_6_gram25.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram24_left = true :=
  Tree.checkToFrom_close_eq box12133_6_gram25_run (by decide +kernel)

private def box12133_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram24_right.bind (run row12133Orientation.signs 24 0xb172b15272b1b2715140213054b8519872b632b4b243b731b58032404210b198b3849184b08442a14381408180312130))).map Grid.toRows)
private def box12133_6_gram26_run0 : Option (Grid 12) := box12133_6_gram26_run0Rows.map Grid.ofRows
private theorem box12133_6_gram26_run0_eq : (box12133_6_gram24_right.bind (run row12133Orientation.signs 24 0xb172b15272b1b2715140213054b8519872b632b4b243b731b58032404210b198b3849184b08442a14381408180312130)) = box12133_6_gram26_run0 := by decide +kernel

private theorem box12133_6_gram26_run : box12133_6_gram24_right.bind (run row12133Orientation.signs 24 0xb172b15272b1b2715140213054b8519872b632b4b243b731b58032404210b198b3849184b08442a14381408180312130) = box12133_6_gram26_run0 :=
  box12133_6_gram26_run0_eq

def box12133_6_gram26 : Tree 12 := .close 24 0xb172b15272b1b2715140213054b8519872b632b4b243b731b58032404210b198b3849184b08442a14381408180312130
private theorem box12133_6_gram26_checked : box12133_6_gram26.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram24_right = true :=
  Tree.checkToFrom_close_eq box12133_6_gram26_run (by decide +kernel)

def box12133_6_gram24 : Tree 12 := .split 7 0x3240421042a121303240421042a1 1 8 (92715742484436) box12133_6_gram25 box12133_6_gram26
private theorem box12133_6_gram24_checked : box12133_6_gram24.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram22_right = true :=
  Tree.checkToFrom_split_eq box12133_6_gram24_run box12133_6_gram24_left_eq box12133_6_gram24_right_eq box12133_6_gram25_checked box12133_6_gram26_checked

def box12133_6_gram22 : Tree 12 := .split 10 0xba84a850b184a041b7314310b498b19891844081 1 10 (43352836386111) box12133_6_gram23 box12133_6_gram24
private theorem box12133_6_gram22_checked : box12133_6_gram22.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram8_right = true :=
  Tree.checkToFrom_split_eq box12133_6_gram22_run box12133_6_gram22_left_eq box12133_6_gram22_right_eq box12133_6_gram23_checked box12133_6_gram24_checked

def box12133_6_gram8 : Tree 12 := .split 2 0x40818731 4 8 (58814140639893) box12133_6_gram9 box12133_6_gram22
private theorem box12133_6_gram8_checked : box12133_6_gram8.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box12133_6_gram8_run box12133_6_gram8_left_eq box12133_6_gram8_right_eq box12133_6_gram9_checked box12133_6_gram22_checked

def box12133_6_gram4 : Tree 12 := .split 2 0x42a1a041 1 8 (69984104083915) box12133_6_gram5 box12133_6_gram8
theorem box12133_6_gram4_checked : box12133_6_gram4.checkToFrom row12133Orientation.signs (fun _ => false) box12133_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box12133_6_gram4_run box12133_6_gram4_left_eq box12133_6_gram4_right_eq box12133_6_gram5_checked box12133_6_gram8_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
