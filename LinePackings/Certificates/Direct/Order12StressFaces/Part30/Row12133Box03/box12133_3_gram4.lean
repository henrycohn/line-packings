module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box03.Bounds

/-! # Gram checks for row 12133 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram3_left.bind (run row12133Orientation.signs 2 0x42a1a041))).map Grid.toRows)
private def box12133_3_gram4_run0 : Option (Grid 12) := box12133_3_gram4_run0Rows.map Grid.ofRows
private theorem box12133_3_gram4_run0_eq : (box12133_3_gram3_left.bind (run row12133Orientation.signs 2 0x42a1a041)) = box12133_3_gram4_run0 := by decide +kernel

private theorem box12133_3_gram4_run : box12133_3_gram3_left.bind (run row12133Orientation.signs 2 0x42a1a041) = box12133_3_gram4_run0 :=
  box12133_3_gram4_run0_eq

private def box12133_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram4_run0 0 0 1 8 (67434296973385) false).map Grid.toRows)
private def box12133_3_gram4_left : Option (Grid 12) := box12133_3_gram4_leftRows.map Grid.ofRows
private theorem box12133_3_gram4_left_eq : splitChild? row12133Orientation.signs box12133_3_gram4_run0 0 0 1 8 (67434296973385) false = box12133_3_gram4_left := by decide +kernel

private def box12133_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram4_run0 0 0 1 8 (67434296973385) true).map Grid.toRows)
private def box12133_3_gram4_right : Option (Grid 12) := box12133_3_gram4_rightRows.map Grid.ofRows
private theorem box12133_3_gram4_right_eq : splitChild? row12133Orientation.signs box12133_3_gram4_run0 0 0 1 8 (67434296973385) true = box12133_3_gram4_right := by decide +kernel

private def box12133_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram4_left.bind (run row12133Orientation.signs 6 0x87a1a850a320a081a8418731))).map Grid.toRows)
private def box12133_3_gram5_run0 : Option (Grid 12) := box12133_3_gram5_run0Rows.map Grid.ofRows
private theorem box12133_3_gram5_run0_eq : (box12133_3_gram4_left.bind (run row12133Orientation.signs 6 0x87a1a850a320a081a8418731)) = box12133_3_gram5_run0 := by decide +kernel

private theorem box12133_3_gram5_run : box12133_3_gram4_left.bind (run row12133Orientation.signs 6 0x87a1a850a320a081a8418731) = box12133_3_gram5_run0 :=
  box12133_3_gram5_run0_eq

private def box12133_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram5_run0 0 0 4 8 (56017018513603) false).map Grid.toRows)
private def box12133_3_gram5_left : Option (Grid 12) := box12133_3_gram5_leftRows.map Grid.ofRows
private theorem box12133_3_gram5_left_eq : splitChild? row12133Orientation.signs box12133_3_gram5_run0 0 0 4 8 (56017018513603) false = box12133_3_gram5_left := by decide +kernel

private def box12133_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram5_run0 0 0 4 8 (56017018513603) true).map Grid.toRows)
private def box12133_3_gram5_right : Option (Grid 12) := box12133_3_gram5_rightRows.map Grid.ofRows
private theorem box12133_3_gram5_right_eq : splitChild? row12133Orientation.signs box12133_3_gram5_run0 0 0 4 8 (56017018513603) true = box12133_3_gram5_right := by decide +kernel

private def box12133_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram5_left.bind (run row12133Orientation.signs 16 0x87a1a871a87387a1a320a87387a132404210a8732130a3203240431042104081))).map Grid.toRows)
private def box12133_3_gram6_run0 : Option (Grid 12) := box12133_3_gram6_run0Rows.map Grid.ofRows
private theorem box12133_3_gram6_run0_eq : (box12133_3_gram5_left.bind (run row12133Orientation.signs 16 0x87a1a871a87387a1a320a87387a132404210a8732130a3203240431042104081)) = box12133_3_gram6_run0 := by decide +kernel

private theorem box12133_3_gram6_run : box12133_3_gram5_left.bind (run row12133Orientation.signs 16 0x87a1a871a87387a1a320a87387a132404210a8732130a3203240431042104081) = box12133_3_gram6_run0 :=
  box12133_3_gram6_run0_eq

def box12133_3_gram6 : Tree 12 := .close 16 0x87a1a871a87387a1a320a87387a132404210a8732130a3203240431042104081
private theorem box12133_3_gram6_checked : box12133_3_gram6.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box12133_3_gram6_run (by decide +kernel)

private def box12133_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram5_right.bind (run row12133Orientation.signs 6 0x81a7a87387a1a381a871a841))).map Grid.toRows)
private def box12133_3_gram7_run0 : Option (Grid 12) := box12133_3_gram7_run0Rows.map Grid.ofRows
private theorem box12133_3_gram7_run0_eq : (box12133_3_gram5_right.bind (run row12133Orientation.signs 6 0x81a7a87387a1a381a871a841)) = box12133_3_gram7_run0 := by decide +kernel

private theorem box12133_3_gram7_run : box12133_3_gram5_right.bind (run row12133Orientation.signs 6 0x81a7a87387a1a381a871a841) = box12133_3_gram7_run0 :=
  box12133_3_gram7_run0_eq

def box12133_3_gram7 : Tree 12 := .close 6 0x81a7a87387a1a381a871a841
private theorem box12133_3_gram7_checked : box12133_3_gram7.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram5_right = true :=
  Tree.checkToFrom_close_eq box12133_3_gram7_run (by decide +kernel)

def box12133_3_gram5 : Tree 12 := .split 6 0x87a1a850a320a081a8418731 4 8 (56017018513603) box12133_3_gram6 box12133_3_gram7
private theorem box12133_3_gram5_checked : box12133_3_gram5.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram4_left = true :=
  Tree.checkToFrom_split_eq box12133_3_gram5_run box12133_3_gram5_left_eq box12133_3_gram5_right_eq box12133_3_gram6_checked box12133_3_gram7_checked

private def box12133_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram4_right.bind (run row12133Orientation.signs 2 0x40818731))).map Grid.toRows)
private def box12133_3_gram8_run0 : Option (Grid 12) := box12133_3_gram8_run0Rows.map Grid.ofRows
private theorem box12133_3_gram8_run0_eq : (box12133_3_gram4_right.bind (run row12133Orientation.signs 2 0x40818731)) = box12133_3_gram8_run0 := by decide +kernel

private theorem box12133_3_gram8_run : box12133_3_gram4_right.bind (run row12133Orientation.signs 2 0x40818731) = box12133_3_gram8_run0 :=
  box12133_3_gram8_run0_eq

private def box12133_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram8_run0 0 0 4 8 (56017018513603) false).map Grid.toRows)
private def box12133_3_gram8_left : Option (Grid 12) := box12133_3_gram8_leftRows.map Grid.ofRows
private theorem box12133_3_gram8_left_eq : splitChild? row12133Orientation.signs box12133_3_gram8_run0 0 0 4 8 (56017018513603) false = box12133_3_gram8_left := by decide +kernel

private def box12133_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram8_run0 0 0 4 8 (56017018513603) true).map Grid.toRows)
private def box12133_3_gram8_right : Option (Grid 12) := box12133_3_gram8_rightRows.map Grid.ofRows
private theorem box12133_3_gram8_right_eq : splitChild? row12133Orientation.signs box12133_3_gram8_run0 0 0 4 8 (56017018513603) true = box12133_3_gram8_right := by decide +kernel

private def box12133_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram8_left.bind (run row12133Orientation.signs 2 0xb4984381))).map Grid.toRows)
private def box12133_3_gram9_run0 : Option (Grid 12) := box12133_3_gram9_run0Rows.map Grid.ofRows
private theorem box12133_3_gram9_run0_eq : (box12133_3_gram8_left.bind (run row12133Orientation.signs 2 0xb4984381)) = box12133_3_gram9_run0 := by decide +kernel

private theorem box12133_3_gram9_run : box12133_3_gram8_left.bind (run row12133Orientation.signs 2 0xb4984381) = box12133_3_gram9_run0 :=
  box12133_3_gram9_run0_eq

private def box12133_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram9_run0 0 0 1 10 (40382935357842) false).map Grid.toRows)
private def box12133_3_gram9_left : Option (Grid 12) := box12133_3_gram9_leftRows.map Grid.ofRows
private theorem box12133_3_gram9_left_eq : splitChild? row12133Orientation.signs box12133_3_gram9_run0 0 0 1 10 (40382935357842) false = box12133_3_gram9_left := by decide +kernel

private def box12133_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram9_run0 0 0 1 10 (40382935357842) true).map Grid.toRows)
private def box12133_3_gram9_right : Option (Grid 12) := box12133_3_gram9_rightRows.map Grid.ofRows
private theorem box12133_3_gram9_right_eq : splitChild? row12133Orientation.signs box12133_3_gram9_run0 0 0 1 10 (40382935357842) true = box12133_3_gram9_right := by decide +kernel

private def box12133_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram9_left.bind (run row12133Orientation.signs 9 0x32404210213032404210a85042a1a341a041))).map Grid.toRows)
private def box12133_3_gram10_run0 : Option (Grid 12) := box12133_3_gram10_run0Rows.map Grid.ofRows
private theorem box12133_3_gram10_run0_eq : (box12133_3_gram9_left.bind (run row12133Orientation.signs 9 0x32404210213032404210a85042a1a341a041)) = box12133_3_gram10_run0 := by decide +kernel

private theorem box12133_3_gram10_run : box12133_3_gram9_left.bind (run row12133Orientation.signs 9 0x32404210213032404210a85042a1a341a041) = box12133_3_gram10_run0 :=
  box12133_3_gram10_run0_eq

private def box12133_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram10_run0 0 0 1 8 (90406185272195) false).map Grid.toRows)
private def box12133_3_gram10_left : Option (Grid 12) := box12133_3_gram10_leftRows.map Grid.ofRows
private theorem box12133_3_gram10_left_eq : splitChild? row12133Orientation.signs box12133_3_gram10_run0 0 0 1 8 (90406185272195) false = box12133_3_gram10_left := by decide +kernel

private def box12133_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram10_run0 0 0 1 8 (90406185272195) true).map Grid.toRows)
private def box12133_3_gram10_right : Option (Grid 12) := box12133_3_gram10_rightRows.map Grid.ofRows
private theorem box12133_3_gram10_right_eq : splitChild? row12133Orientation.signs box12133_3_gram10_run0 0 0 1 8 (90406185272195) true = box12133_3_gram10_right := by decide +kernel

private def box12133_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram10_left.bind (run row12133Orientation.signs 7 0x84a1a87181a7a87387a1a8418731))).map Grid.toRows)
private def box12133_3_gram11_run0 : Option (Grid 12) := box12133_3_gram11_run0Rows.map Grid.ofRows
private theorem box12133_3_gram11_run0_eq : (box12133_3_gram10_left.bind (run row12133Orientation.signs 7 0x84a1a87181a7a87387a1a8418731)) = box12133_3_gram11_run0 := by decide +kernel

private theorem box12133_3_gram11_run : box12133_3_gram10_left.bind (run row12133Orientation.signs 7 0x84a1a87181a7a87387a1a8418731) = box12133_3_gram11_run0 :=
  box12133_3_gram11_run0_eq

def box12133_3_gram11 : Tree 12 := .close 7 0x84a1a87181a7a87387a1a8418731
private theorem box12133_3_gram11_checked : box12133_3_gram11.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram10_left = true :=
  Tree.checkToFrom_close_eq box12133_3_gram11_run (by decide +kernel)

private def box12133_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram10_right.bind (run row12133Orientation.signs 25 0xb098b062603290819180321090b8b243b0626032324021404320b08442b3b243324042109184908442a14381408180312130))).map Grid.toRows)
private def box12133_3_gram12_run0 : Option (Grid 12) := box12133_3_gram12_run0Rows.map Grid.ofRows
private theorem box12133_3_gram12_run0_eq : (box12133_3_gram10_right.bind (run row12133Orientation.signs 25 0xb098b062603290819180321090b8b243b0626032324021404320b08442b3b243324042109184908442a14381408180312130)) = box12133_3_gram12_run0 := by decide +kernel

private theorem box12133_3_gram12_run : box12133_3_gram10_right.bind (run row12133Orientation.signs 25 0xb098b062603290819180321090b8b243b0626032324021404320b08442b3b243324042109184908442a14381408180312130) = box12133_3_gram12_run0 :=
  box12133_3_gram12_run0_eq

def box12133_3_gram12 : Tree 12 := .close 25 0xb098b062603290819180321090b8b243b0626032324021404320b08442b3b243324042109184908442a14381408180312130
private theorem box12133_3_gram12_checked : box12133_3_gram12.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram10_right = true :=
  Tree.checkToFrom_close_eq box12133_3_gram12_run (by decide +kernel)

def box12133_3_gram10 : Tree 12 := .split 9 0x32404210213032404210a85042a1a341a041 1 8 (90406185272195) box12133_3_gram11 box12133_3_gram12
private theorem box12133_3_gram10_checked : box12133_3_gram10.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram9_left = true :=
  Tree.checkToFrom_split_eq box12133_3_gram10_run box12133_3_gram10_left_eq box12133_3_gram10_right_eq box12133_3_gram11_checked box12133_3_gram12_checked

private theorem box12133_3_gram13_run : box12133_3_gram9_right.bind (run row12133Orientation.signs 0 0x0) = box12133_3_gram9_right :=
  run_from_zero row12133Orientation.signs 0 box12133_3_gram9_right

private def box12133_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram9_right 0 0 1 8 (90406185272195) false).map Grid.toRows)
private def box12133_3_gram13_left : Option (Grid 12) := box12133_3_gram13_leftRows.map Grid.ofRows
private theorem box12133_3_gram13_left_eq : splitChild? row12133Orientation.signs box12133_3_gram9_right 0 0 1 8 (90406185272195) false = box12133_3_gram13_left := by decide +kernel

private def box12133_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram9_right 0 0 1 8 (90406185272195) true).map Grid.toRows)
private def box12133_3_gram13_right : Option (Grid 12) := box12133_3_gram13_rightRows.map Grid.ofRows
private theorem box12133_3_gram13_right_eq : splitChild? row12133Orientation.signs box12133_3_gram9_right 0 0 1 8 (90406185272195) true = box12133_3_gram13_right := by decide +kernel

private def box12133_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram13_left.bind (run row12133Orientation.signs 32 0xb3212130321021b8b1a2ba71b19891a2b762b2a192a172a12130a28582403240421092b872b6b2a142a12130ba85a285ba81b781b580824032404210b19882a5a984b184b08442a143814081a871a84187318031))).map Grid.toRows)
private def box12133_3_gram14_run0 : Option (Grid 12) := box12133_3_gram14_run0Rows.map Grid.ofRows
private theorem box12133_3_gram14_run0_eq : (box12133_3_gram13_left.bind (run row12133Orientation.signs 32 0xb3212130321021b8b1a2ba71b19891a2b762b2a192a172a12130a28582403240421092b872b6b2a142a12130ba85a285ba81b781b580824032404210b19882a5a984b184b08442a143814081a871a84187318031)) = box12133_3_gram14_run0 := by decide +kernel

private def box12133_3_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram14_run0.bind (run row12133Orientation.signs 10 0xb3212130321021b8b1a2ba71b19891a2b762b2a1))).map Grid.toRows)
private def box12133_3_gram14_run32 : Option (Grid 12) := box12133_3_gram14_run32Rows.map Grid.ofRows
private theorem box12133_3_gram14_run32_eq : (box12133_3_gram14_run0.bind (run row12133Orientation.signs 10 0xb3212130321021b8b1a2ba71b19891a2b762b2a1)) = box12133_3_gram14_run32 := by decide +kernel

private theorem box12133_3_gram14_run : box12133_3_gram13_left.bind (run row12133Orientation.signs 42 0xb3212130321021b8b1a2ba71b19891a2b762b2a192a172a12130a28582403240421092b872b6b2a142a12130ba85a285ba81b781b580824032404210b19882a5a984b184b08442a143814081a871a84187318031) = box12133_3_gram14_run32 :=
  run_from_eq row12133Orientation.signs 32 10 0xb3212130321021b8b1a2ba71b19891a2b762b2a192a172a12130a28582403240421092b872b6b2a142a12130ba85a285ba81b781b580824032404210b19882a5a984b184b08442a143814081a871a84187318031 box12133_3_gram14_run0_eq (box12133_3_gram14_run32_eq)

def box12133_3_gram14 : Tree 12 := .close 42 0xb3212130321021b8b1a2ba71b19891a2b762b2a192a172a12130a28582403240421092b872b6b2a142a12130ba85a285ba81b781b580824032404210b19882a5a984b184b08442a143814081a871a84187318031
private theorem box12133_3_gram14_checked : box12133_3_gram14.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram13_left = true :=
  Tree.checkToFrom_close_eq box12133_3_gram14_run (by decide +kernel)

private def box12133_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram13_right.bind (run row12133Orientation.signs 17 0x3240421042a121303240421042a12130b58032404210b1989184b084438140818031))).map Grid.toRows)
private def box12133_3_gram15_run0 : Option (Grid 12) := box12133_3_gram15_run0Rows.map Grid.ofRows
private theorem box12133_3_gram15_run0_eq : (box12133_3_gram13_right.bind (run row12133Orientation.signs 17 0x3240421042a121303240421042a12130b58032404210b1989184b084438140818031)) = box12133_3_gram15_run0 := by decide +kernel

private theorem box12133_3_gram15_run : box12133_3_gram13_right.bind (run row12133Orientation.signs 17 0x3240421042a121303240421042a12130b58032404210b1989184b084438140818031) = box12133_3_gram15_run0 :=
  box12133_3_gram15_run0_eq

private def box12133_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram15_run0 0 0 4 8 (36422641835122) false).map Grid.toRows)
private def box12133_3_gram15_left : Option (Grid 12) := box12133_3_gram15_leftRows.map Grid.ofRows
private theorem box12133_3_gram15_left_eq : splitChild? row12133Orientation.signs box12133_3_gram15_run0 0 0 4 8 (36422641835122) false = box12133_3_gram15_left := by decide +kernel

private def box12133_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram15_run0 0 0 4 8 (36422641835122) true).map Grid.toRows)
private def box12133_3_gram15_right : Option (Grid 12) := box12133_3_gram15_rightRows.map Grid.ofRows
private theorem box12133_3_gram15_right_eq : splitChild? row12133Orientation.signs box12133_3_gram15_run0 0 0 4 8 (36422641835122) true = box12133_3_gram15_right := by decide +kernel

private def box12133_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram15_left.bind (run row12133Orientation.signs 32 0x90b880b440b3b062b4326032b2a1ba7132402140213042b8a285b762b2a182403240421072b6ba85b2a172a142a1b5802130ba85a285b0849081b7319031b58082403240b498b398b19882a593849184b0848043ba814381a841))).map Grid.toRows)
private def box12133_3_gram16_run0 : Option (Grid 12) := box12133_3_gram16_run0Rows.map Grid.ofRows
private theorem box12133_3_gram16_run0_eq : (box12133_3_gram15_left.bind (run row12133Orientation.signs 32 0x90b880b440b3b062b4326032b2a1ba7132402140213042b8a285b762b2a182403240421072b6ba85b2a172a142a1b5802130ba85a285b0849081b7319031b58082403240b498b398b19882a593849184b0848043ba814381a841)) = box12133_3_gram16_run0 := by decide +kernel

private def box12133_3_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram16_run0.bind (run row12133Orientation.signs 13 0x90b880b440b3b062b4326032b2a1ba7132402140213042b8a285))).map Grid.toRows)
private def box12133_3_gram16_run32 : Option (Grid 12) := box12133_3_gram16_run32Rows.map Grid.ofRows
private theorem box12133_3_gram16_run32_eq : (box12133_3_gram16_run0.bind (run row12133Orientation.signs 13 0x90b880b440b3b062b4326032b2a1ba7132402140213042b8a285)) = box12133_3_gram16_run32 := by decide +kernel

private theorem box12133_3_gram16_run : box12133_3_gram15_left.bind (run row12133Orientation.signs 45 0x90b880b440b3b062b4326032b2a1ba7132402140213042b8a285b762b2a182403240421072b6ba85b2a172a142a1b5802130ba85a285b0849081b7319031b58082403240b498b398b19882a593849184b0848043ba814381a841) = box12133_3_gram16_run32 :=
  run_from_eq row12133Orientation.signs 32 13 0x90b880b440b3b062b4326032b2a1ba7132402140213042b8a285b762b2a182403240421072b6ba85b2a172a142a1b5802130ba85a285b0849081b7319031b58082403240b498b398b19882a593849184b0848043ba814381a841 box12133_3_gram16_run0_eq (box12133_3_gram16_run32_eq)

def box12133_3_gram16 : Tree 12 := .close 45 0x90b880b440b3b062b4326032b2a1ba7132402140213042b8a285b762b2a182403240421072b6ba85b2a172a142a1b5802130ba85a285b0849081b7319031b58082403240b498b398b19882a593849184b0848043ba814381a841
private theorem box12133_3_gram16_checked : box12133_3_gram16.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram15_left = true :=
  Tree.checkToFrom_close_eq box12133_3_gram16_run (by decide +kernel)

private def box12133_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram15_right.bind (run row12133Orientation.signs 16 0xb276b24372b1b7a1b2a172a1ba81b731b498b198ba85a2859184a84182402130))).map Grid.toRows)
private def box12133_3_gram17_run0 : Option (Grid 12) := box12133_3_gram17_run0Rows.map Grid.ofRows
private theorem box12133_3_gram17_run0_eq : (box12133_3_gram15_right.bind (run row12133Orientation.signs 16 0xb276b24372b1b7a1b2a172a1ba81b731b498b198ba85a2859184a84182402130)) = box12133_3_gram17_run0 := by decide +kernel

private theorem box12133_3_gram17_run : box12133_3_gram15_right.bind (run row12133Orientation.signs 16 0xb276b24372b1b7a1b2a172a1ba81b731b498b198ba85a2859184a84182402130) = box12133_3_gram17_run0 :=
  box12133_3_gram17_run0_eq

def box12133_3_gram17 : Tree 12 := .close 16 0xb276b24372b1b7a1b2a172a1ba81b731b498b198ba85a2859184a84182402130
private theorem box12133_3_gram17_checked : box12133_3_gram17.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram15_right = true :=
  Tree.checkToFrom_close_eq box12133_3_gram17_run (by decide +kernel)

def box12133_3_gram15 : Tree 12 := .split 17 0x3240421042a121303240421042a12130b58032404210b1989184b084438140818031 4 8 (36422641835122) box12133_3_gram16 box12133_3_gram17
private theorem box12133_3_gram15_checked : box12133_3_gram15.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram13_right = true :=
  Tree.checkToFrom_split_eq box12133_3_gram15_run box12133_3_gram15_left_eq box12133_3_gram15_right_eq box12133_3_gram16_checked box12133_3_gram17_checked

def box12133_3_gram13 : Tree 12 := .split 0 0x0 1 8 (90406185272195) box12133_3_gram14 box12133_3_gram15
private theorem box12133_3_gram13_checked : box12133_3_gram13.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram9_right = true :=
  Tree.checkToFrom_split_eq box12133_3_gram13_run box12133_3_gram13_left_eq box12133_3_gram13_right_eq box12133_3_gram14_checked box12133_3_gram15_checked

def box12133_3_gram9 : Tree 12 := .split 2 0xb4984381 1 10 (40382935357842) box12133_3_gram10 box12133_3_gram13
private theorem box12133_3_gram9_checked : box12133_3_gram9.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram8_left = true :=
  Tree.checkToFrom_split_eq box12133_3_gram9_run box12133_3_gram9_left_eq box12133_3_gram9_right_eq box12133_3_gram10_checked box12133_3_gram13_checked

private def box12133_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram8_right.bind (run row12133Orientation.signs 12 0x324042102130a850b184a041324043104210b498b1984081))).map Grid.toRows)
private def box12133_3_gram18_run0 : Option (Grid 12) := box12133_3_gram18_run0Rows.map Grid.ofRows
private theorem box12133_3_gram18_run0_eq : (box12133_3_gram8_right.bind (run row12133Orientation.signs 12 0x324042102130a850b184a041324043104210b498b1984081)) = box12133_3_gram18_run0 := by decide +kernel

private theorem box12133_3_gram18_run : box12133_3_gram8_right.bind (run row12133Orientation.signs 12 0x324042102130a850b184a041324043104210b498b1984081) = box12133_3_gram18_run0 :=
  box12133_3_gram18_run0_eq

private def box12133_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram18_run0 0 0 1 10 (40382935357842) false).map Grid.toRows)
private def box12133_3_gram18_left : Option (Grid 12) := box12133_3_gram18_leftRows.map Grid.ofRows
private theorem box12133_3_gram18_left_eq : splitChild? row12133Orientation.signs box12133_3_gram18_run0 0 0 1 10 (40382935357842) false = box12133_3_gram18_left := by decide +kernel

private def box12133_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram18_run0 0 0 1 10 (40382935357842) true).map Grid.toRows)
private def box12133_3_gram18_right : Option (Grid 12) := box12133_3_gram18_rightRows.map Grid.ofRows
private theorem box12133_3_gram18_right_eq : splitChild? row12133Orientation.signs box12133_3_gram18_run0 0 0 1 10 (40382935357842) true = box12133_3_gram18_right := by decide +kernel

private def box12133_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram18_left.bind (run row12133Orientation.signs 14 0xa87272b187a182a1b781a871a2107183b24387a142a1a841a0412130))).map Grid.toRows)
private def box12133_3_gram19_run0 : Option (Grid 12) := box12133_3_gram19_run0Rows.map Grid.ofRows
private theorem box12133_3_gram19_run0_eq : (box12133_3_gram18_left.bind (run row12133Orientation.signs 14 0xa87272b187a182a1b781a871a2107183b24387a142a1a841a0412130)) = box12133_3_gram19_run0 := by decide +kernel

private theorem box12133_3_gram19_run : box12133_3_gram18_left.bind (run row12133Orientation.signs 14 0xa87272b187a182a1b781a871a2107183b24387a142a1a841a0412130) = box12133_3_gram19_run0 :=
  box12133_3_gram19_run0_eq

def box12133_3_gram19 : Tree 12 := .close 14 0xa87272b187a182a1b781a871a2107183b24387a142a1a841a0412130
private theorem box12133_3_gram19_checked : box12133_3_gram19.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram18_left = true :=
  Tree.checkToFrom_close_eq box12133_3_gram19_run (by decide +kernel)

private theorem box12133_3_gram20_run : box12133_3_gram18_right.bind (run row12133Orientation.signs 0 0x0) = box12133_3_gram18_right :=
  run_from_zero row12133Orientation.signs 0 box12133_3_gram18_right

private def box12133_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram18_right 0 0 1 8 (90406185272195) false).map Grid.toRows)
private def box12133_3_gram20_left : Option (Grid 12) := box12133_3_gram20_leftRows.map Grid.ofRows
private theorem box12133_3_gram20_left_eq : splitChild? row12133Orientation.signs box12133_3_gram18_right 0 0 1 8 (90406185272195) false = box12133_3_gram20_left := by decide +kernel

private def box12133_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram18_right 0 0 1 8 (90406185272195) true).map Grid.toRows)
private def box12133_3_gram20_right : Option (Grid 12) := box12133_3_gram20_rightRows.map Grid.ofRows
private theorem box12133_3_gram20_right_eq : splitChild? row12133Orientation.signs box12133_3_gram18_right 0 0 1 8 (90406185272195) true = box12133_3_gram20_right := by decide +kernel

private def box12133_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram20_left.bind (run row12133Orientation.signs 8 0x81a787b47483a87387a1a3814381a841))).map Grid.toRows)
private def box12133_3_gram21_run0 : Option (Grid 12) := box12133_3_gram21_run0Rows.map Grid.ofRows
private theorem box12133_3_gram21_run0_eq : (box12133_3_gram20_left.bind (run row12133Orientation.signs 8 0x81a787b47483a87387a1a3814381a841)) = box12133_3_gram21_run0 := by decide +kernel

private theorem box12133_3_gram21_run : box12133_3_gram20_left.bind (run row12133Orientation.signs 8 0x81a787b47483a87387a1a3814381a841) = box12133_3_gram21_run0 :=
  box12133_3_gram21_run0_eq

def box12133_3_gram21 : Tree 12 := .close 8 0x81a787b47483a87387a1a3814381a841
private theorem box12133_3_gram21_checked : box12133_3_gram21.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram20_left = true :=
  Tree.checkToFrom_close_eq box12133_3_gram21_run (by decide +kernel)

private def box12133_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram20_right.bind (run row12133Orientation.signs 15 0x72b1b721213072b632b4b243b73132404210b384b18442a1438140812130))).map Grid.toRows)
private def box12133_3_gram22_run0 : Option (Grid 12) := box12133_3_gram22_run0Rows.map Grid.ofRows
private theorem box12133_3_gram22_run0_eq : (box12133_3_gram20_right.bind (run row12133Orientation.signs 15 0x72b1b721213072b632b4b243b73132404210b384b18442a1438140812130)) = box12133_3_gram22_run0 := by decide +kernel

private theorem box12133_3_gram22_run : box12133_3_gram20_right.bind (run row12133Orientation.signs 15 0x72b1b721213072b632b4b243b73132404210b384b18442a1438140812130) = box12133_3_gram22_run0 :=
  box12133_3_gram22_run0_eq

def box12133_3_gram22 : Tree 12 := .close 15 0x72b1b721213072b632b4b243b73132404210b384b18442a1438140812130
private theorem box12133_3_gram22_checked : box12133_3_gram22.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram20_right = true :=
  Tree.checkToFrom_close_eq box12133_3_gram22_run (by decide +kernel)

def box12133_3_gram20 : Tree 12 := .split 0 0x0 1 8 (90406185272195) box12133_3_gram21 box12133_3_gram22
private theorem box12133_3_gram20_checked : box12133_3_gram20.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram18_right = true :=
  Tree.checkToFrom_split_eq box12133_3_gram20_run box12133_3_gram20_left_eq box12133_3_gram20_right_eq box12133_3_gram21_checked box12133_3_gram22_checked

def box12133_3_gram18 : Tree 12 := .split 12 0x324042102130a850b184a041324043104210b498b1984081 1 10 (40382935357842) box12133_3_gram19 box12133_3_gram20
private theorem box12133_3_gram18_checked : box12133_3_gram18.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram8_right = true :=
  Tree.checkToFrom_split_eq box12133_3_gram18_run box12133_3_gram18_left_eq box12133_3_gram18_right_eq box12133_3_gram19_checked box12133_3_gram20_checked

def box12133_3_gram8 : Tree 12 := .split 2 0x40818731 4 8 (56017018513603) box12133_3_gram9 box12133_3_gram18
private theorem box12133_3_gram8_checked : box12133_3_gram8.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box12133_3_gram8_run box12133_3_gram8_left_eq box12133_3_gram8_right_eq box12133_3_gram9_checked box12133_3_gram18_checked

def box12133_3_gram4 : Tree 12 := .split 2 0x42a1a041 1 8 (67434296973385) box12133_3_gram5 box12133_3_gram8
theorem box12133_3_gram4_checked : box12133_3_gram4.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram3_left = true :=
  Tree.checkToFrom_split_eq box12133_3_gram4_run box12133_3_gram4_left_eq box12133_3_gram4_right_eq box12133_3_gram5_checked box12133_3_gram8_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
