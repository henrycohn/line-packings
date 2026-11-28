module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box13.Bounds

/-! # Gram checks for row 12133 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram29_left.bind (run row12133Orientation.signs 7 0x96b88671a0416183807370818731))).map Grid.toRows)
private def box12133_13_gram30_run0 : Option (Grid 12) := box12133_13_gram30_run0Rows.map Grid.ofRows
private theorem box12133_13_gram30_run0_eq : (box12133_13_gram29_left.bind (run row12133Orientation.signs 7 0x96b88671a0416183807370818731)) = box12133_13_gram30_run0 := by decide +kernel

private theorem box12133_13_gram30_run : box12133_13_gram29_left.bind (run row12133Orientation.signs 7 0x96b88671a0416183807370818731) = box12133_13_gram30_run0 :=
  box12133_13_gram30_run0_eq

private def box12133_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram30_run0 0 0 4 8 (65394931767721) false).map Grid.toRows)
private def box12133_13_gram30_left : Option (Grid 12) := box12133_13_gram30_leftRows.map Grid.ofRows
private theorem box12133_13_gram30_left_eq : splitChild? row12133Orientation.signs box12133_13_gram30_run0 0 0 4 8 (65394931767721) false = box12133_13_gram30_left := by decide +kernel

private def box12133_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram30_run0 0 0 4 8 (65394931767721) true).map Grid.toRows)
private def box12133_13_gram30_right : Option (Grid 12) := box12133_13_gram30_rightRows.map Grid.ofRows
private theorem box12133_13_gram30_right_eq : splitChild? row12133Orientation.signs box12133_13_gram30_run0 0 0 4 8 (65394931767721) true = box12133_13_gram30_right := by decide +kernel

private def box12133_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram30_left.bind (run row12133Orientation.signs 6 0xb58064a7b0844310b4984081))).map Grid.toRows)
private def box12133_13_gram31_run0 : Option (Grid 12) := box12133_13_gram31_run0Rows.map Grid.ofRows
private theorem box12133_13_gram31_run0_eq : (box12133_13_gram30_left.bind (run row12133Orientation.signs 6 0xb58064a7b0844310b4984081)) = box12133_13_gram31_run0 := by decide +kernel

private theorem box12133_13_gram31_run : box12133_13_gram30_left.bind (run row12133Orientation.signs 6 0xb58064a7b0844310b4984081) = box12133_13_gram31_run0 :=
  box12133_13_gram31_run0_eq

private def box12133_13_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram31_run0 0 0 1 10 (95661427252294) false).map Grid.toRows)
private def box12133_13_gram31_left : Option (Grid 12) := box12133_13_gram31_leftRows.map Grid.ofRows
private theorem box12133_13_gram31_left_eq : splitChild? row12133Orientation.signs box12133_13_gram31_run0 0 0 1 10 (95661427252294) false = box12133_13_gram31_left := by decide +kernel

private def box12133_13_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram31_run0 0 0 1 10 (95661427252294) true).map Grid.toRows)
private def box12133_13_gram31_right : Option (Grid 12) := box12133_13_gram31_rightRows.map Grid.ofRows
private theorem box12133_13_gram31_right_eq : splitChild? row12133Orientation.signs box12133_13_gram31_run0 0 0 1 10 (95661427252294) true = box12133_13_gram31_right := by decide +kernel

private def box12133_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram31_left.bind (run row12133Orientation.signs 10 0x21303240421021303240421042a0a081a841a041))).map Grid.toRows)
private def box12133_13_gram32_run0 : Option (Grid 12) := box12133_13_gram32_run0Rows.map Grid.ofRows
private theorem box12133_13_gram32_run0_eq : (box12133_13_gram31_left.bind (run row12133Orientation.signs 10 0x21303240421021303240421042a0a081a841a041)) = box12133_13_gram32_run0 := by decide +kernel

private theorem box12133_13_gram32_run : box12133_13_gram31_left.bind (run row12133Orientation.signs 10 0x21303240421021303240421042a0a081a841a041) = box12133_13_gram32_run0 :=
  box12133_13_gram32_run0_eq

private def box12133_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram32_run0 0 0 1 8 (53843290103756) false).map Grid.toRows)
private def box12133_13_gram32_left : Option (Grid 12) := box12133_13_gram32_leftRows.map Grid.ofRows
private theorem box12133_13_gram32_left_eq : splitChild? row12133Orientation.signs box12133_13_gram32_run0 0 0 1 8 (53843290103756) false = box12133_13_gram32_left := by decide +kernel

private def box12133_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram32_run0 0 0 1 8 (53843290103756) true).map Grid.toRows)
private def box12133_13_gram32_right : Option (Grid 12) := box12133_13_gram32_rightRows.map Grid.ofRows
private theorem box12133_13_gram32_right_eq : splitChild? row12133Orientation.signs box12133_13_gram32_run0 0 0 1 8 (53843290103756) true = box12133_13_gram32_right := by decide +kernel

private def box12133_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram32_left.bind (run row12133Orientation.signs 32 0xb21021b772b6b276b284b08440b38273b06272b1b2a182a1ba81b781a8418431423142a021a04310a210ba85608471b3b1834381a08140818671a8418041873164206120))).map Grid.toRows)
private def box12133_13_gram33_run0 : Option (Grid 12) := box12133_13_gram33_run0Rows.map Grid.ofRows
private theorem box12133_13_gram33_run0_eq : (box12133_13_gram32_left.bind (run row12133Orientation.signs 32 0xb21021b772b6b276b284b08440b38273b06272b1b2a182a1ba81b781a8418431423142a021a04310a210ba85608471b3b1834381a08140818671a8418041873164206120)) = box12133_13_gram33_run0 := by decide +kernel

private def box12133_13_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram33_run0.bind (run row12133Orientation.signs 2 0xb21021b7))).map Grid.toRows)
private def box12133_13_gram33_run32 : Option (Grid 12) := box12133_13_gram33_run32Rows.map Grid.ofRows
private theorem box12133_13_gram33_run32_eq : (box12133_13_gram33_run0.bind (run row12133Orientation.signs 2 0xb21021b7)) = box12133_13_gram33_run32 := by decide +kernel

private theorem box12133_13_gram33_run : box12133_13_gram32_left.bind (run row12133Orientation.signs 34 0xb21021b772b6b276b284b08440b38273b06272b1b2a182a1ba81b781a8418431423142a021a04310a210ba85608471b3b1834381a08140818671a8418041873164206120) = box12133_13_gram33_run32 :=
  run_from_eq row12133Orientation.signs 32 2 0xb21021b772b6b276b284b08440b38273b06272b1b2a182a1ba81b781a8418431423142a021a04310a210ba85608471b3b1834381a08140818671a8418041873164206120 box12133_13_gram33_run0_eq (box12133_13_gram33_run32_eq)

def box12133_13_gram33 : Tree 12 := .close 34 0xb21021b772b6b276b284b08440b38273b06272b1b2a182a1ba81b781a8418431423142a021a04310a210ba85608471b3b1834381a08140818671a8418041873164206120
private theorem box12133_13_gram33_checked : box12133_13_gram33.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram32_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram33_run (by decide +kernel)

private def box12133_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram32_right.bind (run row12133Orientation.signs 32 0x312032b4218442b3b43242318240213042b8b24382403240b420b243b0626032423142a032402130b243b043a04142a03240431042104381a0814081a8418031))).map Grid.toRows)
private def box12133_13_gram34_run0 : Option (Grid 12) := box12133_13_gram34_run0Rows.map Grid.ofRows
private theorem box12133_13_gram34_run0_eq : (box12133_13_gram32_right.bind (run row12133Orientation.signs 32 0x312032b4218442b3b43242318240213042b8b24382403240b420b243b0626032423142a032402130b243b043a04142a03240431042104381a0814081a8418031)) = box12133_13_gram34_run0 := by decide +kernel

private theorem box12133_13_gram34_run : box12133_13_gram32_right.bind (run row12133Orientation.signs 32 0x312032b4218442b3b43242318240213042b8b24382403240b420b243b0626032423142a032402130b243b043a04142a03240431042104381a0814081a8418031) = box12133_13_gram34_run0 :=
  box12133_13_gram34_run0_eq

def box12133_13_gram34 : Tree 12 := .close 32 0x312032b4218442b3b43242318240213042b8b24382403240b420b243b0626032423142a032402130b243b043a04142a03240431042104381a0814081a8418031
private theorem box12133_13_gram34_checked : box12133_13_gram34.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram32_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram34_run (by decide +kernel)

def box12133_13_gram32 : Tree 12 := .split 10 0x21303240421021303240421042a0a081a841a041 1 8 (53843290103756) box12133_13_gram33 box12133_13_gram34
private theorem box12133_13_gram32_checked : box12133_13_gram32.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram31_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram32_run box12133_13_gram32_left_eq box12133_13_gram32_right_eq box12133_13_gram33_checked box12133_13_gram34_checked

private def box12133_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram31_right.bind (run row12133Orientation.signs 2 0x42a0a041))).map Grid.toRows)
private def box12133_13_gram35_run0 : Option (Grid 12) := box12133_13_gram35_run0Rows.map Grid.ofRows
private theorem box12133_13_gram35_run0_eq : (box12133_13_gram31_right.bind (run row12133Orientation.signs 2 0x42a0a041)) = box12133_13_gram35_run0 := by decide +kernel

private theorem box12133_13_gram35_run : box12133_13_gram31_right.bind (run row12133Orientation.signs 2 0x42a0a041) = box12133_13_gram35_run0 :=
  box12133_13_gram35_run0_eq

private def box12133_13_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram35_run0 0 0 1 8 (53843290103756) false).map Grid.toRows)
private def box12133_13_gram35_left : Option (Grid 12) := box12133_13_gram35_leftRows.map Grid.ofRows
private theorem box12133_13_gram35_left_eq : splitChild? row12133Orientation.signs box12133_13_gram35_run0 0 0 1 8 (53843290103756) false = box12133_13_gram35_left := by decide +kernel

private def box12133_13_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram35_run0 0 0 1 8 (53843290103756) true).map Grid.toRows)
private def box12133_13_gram35_right : Option (Grid 12) := box12133_13_gram35_rightRows.map Grid.ofRows
private theorem box12133_13_gram35_right_eq : splitChild? row12133Orientation.signs box12133_13_gram35_run0 0 0 1 8 (53843290103756) true = box12133_13_gram35_right := by decide +kernel

private def box12133_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram35_left.bind (run row12133Orientation.signs 32 0xb062b042b4324231b24032402130b42043103210b498b084b243b062b2a1ba8140818431423142a021a032404310a2104210ba856084b1834381a08140818671a84180418731))).map Grid.toRows)
private def box12133_13_gram36_run0 : Option (Grid 12) := box12133_13_gram36_run0Rows.map Grid.ofRows
private theorem box12133_13_gram36_run0_eq : (box12133_13_gram35_left.bind (run row12133Orientation.signs 32 0xb062b042b4324231b24032402130b42043103210b498b084b243b062b2a1ba8140818431423142a021a032404310a2104210ba856084b1834381a08140818671a84180418731)) = box12133_13_gram36_run0 := by decide +kernel

private def box12133_13_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram36_run0.bind (run row12133Orientation.signs 3 0xb062b042b432))).map Grid.toRows)
private def box12133_13_gram36_run32 : Option (Grid 12) := box12133_13_gram36_run32Rows.map Grid.ofRows
private theorem box12133_13_gram36_run32_eq : (box12133_13_gram36_run0.bind (run row12133Orientation.signs 3 0xb062b042b432)) = box12133_13_gram36_run32 := by decide +kernel

private theorem box12133_13_gram36_run : box12133_13_gram35_left.bind (run row12133Orientation.signs 35 0xb062b042b4324231b24032402130b42043103210b498b084b243b062b2a1ba8140818431423142a021a032404310a2104210ba856084b1834381a08140818671a84180418731) = box12133_13_gram36_run32 :=
  run_from_eq row12133Orientation.signs 32 3 0xb062b042b4324231b24032402130b42043103210b498b084b243b062b2a1ba8140818431423142a021a032404310a2104210ba856084b1834381a08140818671a84180418731 box12133_13_gram36_run0_eq (box12133_13_gram36_run32_eq)

def box12133_13_gram36 : Tree 12 := .close 35 0xb062b042b4324231b24032402130b42043103210b498b084b243b062b2a1ba8140818431423142a021a032404310a2104210ba856084b1834381a08140818671a84180418731
private theorem box12133_13_gram36_checked : box12133_13_gram36.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram35_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram36_run (by decide +kernel)

private def box12133_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram35_right.bind (run row12133Orientation.signs 32 0x6084b243867142313240213064206120608486714231324021306420612060848671423132402130642061204210608432402130642042106084867132402130612042106084867142a021a0b580324021306420ba81a041904142a0324043104210b1989184b0844381a0814081a84187318031))).map Grid.toRows)
private def box12133_13_gram37_run0 : Option (Grid 12) := box12133_13_gram37_run0Rows.map Grid.ofRows
private theorem box12133_13_gram37_run0_eq : (box12133_13_gram35_right.bind (run row12133Orientation.signs 32 0x6084b243867142313240213064206120608486714231324021306420612060848671423132402130642061204210608432402130642042106084867132402130612042106084867142a021a0b580324021306420ba81a041904142a0324043104210b1989184b0844381a0814081a84187318031)) = box12133_13_gram37_run0 := by decide +kernel

private def box12133_13_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram37_run0.bind (run row12133Orientation.signs 26 0x6084b243867142313240213064206120608486714231324021306420612060848671423132402130642061204210608432402130))).map Grid.toRows)
private def box12133_13_gram37_run32 : Option (Grid 12) := box12133_13_gram37_run32Rows.map Grid.ofRows
private theorem box12133_13_gram37_run32_eq : (box12133_13_gram37_run0.bind (run row12133Orientation.signs 26 0x6084b243867142313240213064206120608486714231324021306420612060848671423132402130642061204210608432402130)) = box12133_13_gram37_run32 := by decide +kernel

private theorem box12133_13_gram37_run : box12133_13_gram35_right.bind (run row12133Orientation.signs 58 0x6084b243867142313240213064206120608486714231324021306420612060848671423132402130642061204210608432402130642042106084867132402130612042106084867142a021a0b580324021306420ba81a041904142a0324043104210b1989184b0844381a0814081a84187318031) = box12133_13_gram37_run32 :=
  run_from_eq row12133Orientation.signs 32 26 0x6084b243867142313240213064206120608486714231324021306420612060848671423132402130642061204210608432402130642042106084867132402130612042106084867142a021a0b580324021306420ba81a041904142a0324043104210b1989184b0844381a0814081a84187318031 box12133_13_gram37_run0_eq (box12133_13_gram37_run32_eq)

private def box12133_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram37_run32 0 0 4 8 (46538611935024) false).map Grid.toRows)
private def box12133_13_gram37_left : Option (Grid 12) := box12133_13_gram37_leftRows.map Grid.ofRows
private theorem box12133_13_gram37_left_eq : splitChild? row12133Orientation.signs box12133_13_gram37_run32 0 0 4 8 (46538611935024) false = box12133_13_gram37_left := by decide +kernel

private def box12133_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram37_run32 0 0 4 8 (46538611935024) true).map Grid.toRows)
private def box12133_13_gram37_right : Option (Grid 12) := box12133_13_gram37_rightRows.map Grid.ofRows
private theorem box12133_13_gram37_right_eq : splitChild? row12133Orientation.signs box12133_13_gram37_run32 0 0 4 8 (46538611935024) true = box12133_13_gram37_right := by decide +kernel

private def box12133_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram37_left.bind (run row12133Orientation.signs 32 0xb4324281432142b0b340b2408240324021402130b4204320321021ba42b88295ba85a285b184b084b062b2a192a14231b580ba40a9408240213092b8b498b198ba85a2859184b08490846084b0628671a8414231a84082403240213064206120))).map Grid.toRows)
private def box12133_13_gram38_run0 : Option (Grid 12) := box12133_13_gram38_run0Rows.map Grid.ofRows
private theorem box12133_13_gram38_run0_eq : (box12133_13_gram37_left.bind (run row12133Orientation.signs 32 0xb4324281432142b0b340b2408240324021402130b4204320321021ba42b88295ba85a285b184b084b062b2a192a14231b580ba40a9408240213092b8b498b198ba85a2859184b08490846084b0628671a8414231a84082403240213064206120)) = box12133_13_gram38_run0 := by decide +kernel

private def box12133_13_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram38_run0.bind (run row12133Orientation.signs 16 0xb4324281432142b0b340b2408240324021402130b4204320321021ba42b88295))).map Grid.toRows)
private def box12133_13_gram38_run32 : Option (Grid 12) := box12133_13_gram38_run32Rows.map Grid.ofRows
private theorem box12133_13_gram38_run32_eq : (box12133_13_gram38_run0.bind (run row12133Orientation.signs 16 0xb4324281432142b0b340b2408240324021402130b4204320321021ba42b88295)) = box12133_13_gram38_run32 := by decide +kernel

private theorem box12133_13_gram38_run : box12133_13_gram37_left.bind (run row12133Orientation.signs 48 0xb4324281432142b0b340b2408240324021402130b4204320321021ba42b88295ba85a285b184b084b062b2a192a14231b580ba40a9408240213092b8b498b198ba85a2859184b08490846084b0628671a8414231a84082403240213064206120) = box12133_13_gram38_run32 :=
  run_from_eq row12133Orientation.signs 32 16 0xb4324281432142b0b340b2408240324021402130b4204320321021ba42b88295ba85a285b184b084b062b2a192a14231b580ba40a9408240213092b8b498b198ba85a2859184b08490846084b0628671a8414231a84082403240213064206120 box12133_13_gram38_run0_eq (box12133_13_gram38_run32_eq)

def box12133_13_gram38 : Tree 12 := .close 48 0xb4324281432142b0b340b2408240324021402130b4204320321021ba42b88295ba85a285b184b084b062b2a192a14231b580ba40a9408240213092b8b498b198ba85a2859184b08490846084b0628671a8414231a84082403240213064206120
private theorem box12133_13_gram38_checked : box12133_13_gram38.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram37_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram38_run (by decide +kernel)

private def box12133_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram37_right.bind (run row12133Orientation.signs 10 0xba21ba40b498b198ba85a2859184b062a8418240))).map Grid.toRows)
private def box12133_13_gram39_run0 : Option (Grid 12) := box12133_13_gram39_run0Rows.map Grid.ofRows
private theorem box12133_13_gram39_run0_eq : (box12133_13_gram37_right.bind (run row12133Orientation.signs 10 0xba21ba40b498b198ba85a2859184b062a8418240)) = box12133_13_gram39_run0 := by decide +kernel

private theorem box12133_13_gram39_run : box12133_13_gram37_right.bind (run row12133Orientation.signs 10 0xba21ba40b498b198ba85a2859184b062a8418240) = box12133_13_gram39_run0 :=
  box12133_13_gram39_run0_eq

def box12133_13_gram39 : Tree 12 := .close 10 0xba21ba40b498b198ba85a2859184b062a8418240
private theorem box12133_13_gram39_checked : box12133_13_gram39.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram37_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram39_run (by decide +kernel)

def box12133_13_gram37 : Tree 12 := .split 58 0x6084b243867142313240213064206120608486714231324021306420612060848671423132402130642061204210608432402130642042106084867132402130612042106084867142a021a0b580324021306420ba81a041904142a0324043104210b1989184b0844381a0814081a84187318031 4 8 (46538611935024) box12133_13_gram38 box12133_13_gram39
private theorem box12133_13_gram37_checked : box12133_13_gram37.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram35_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram37_run box12133_13_gram37_left_eq box12133_13_gram37_right_eq box12133_13_gram38_checked box12133_13_gram39_checked

def box12133_13_gram35 : Tree 12 := .split 2 0x42a0a041 1 8 (53843290103756) box12133_13_gram36 box12133_13_gram37
private theorem box12133_13_gram35_checked : box12133_13_gram35.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram31_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram35_run box12133_13_gram35_left_eq box12133_13_gram35_right_eq box12133_13_gram36_checked box12133_13_gram37_checked

def box12133_13_gram31 : Tree 12 := .split 6 0xb58064a7b0844310b4984081 1 10 (95661427252294) box12133_13_gram32 box12133_13_gram35
private theorem box12133_13_gram31_checked : box12133_13_gram31.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram30_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram31_run box12133_13_gram31_left_eq box12133_13_gram31_right_eq box12133_13_gram32_checked box12133_13_gram35_checked

private def box12133_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram30_right.bind (run row12133Orientation.signs 32 0xb062b2404210b076b08460848671b271804187317031403142a04310648787b471b361b374b1b7314031431064b9b498b198918474834381a0814081a8418041))).map Grid.toRows)
private def box12133_13_gram40_run0 : Option (Grid 12) := box12133_13_gram40_run0Rows.map Grid.ofRows
private theorem box12133_13_gram40_run0_eq : (box12133_13_gram30_right.bind (run row12133Orientation.signs 32 0xb062b2404210b076b08460848671b271804187317031403142a04310648787b471b361b374b1b7314031431064b9b498b198918474834381a0814081a8418041)) = box12133_13_gram40_run0 := by decide +kernel

private theorem box12133_13_gram40_run : box12133_13_gram30_right.bind (run row12133Orientation.signs 32 0xb062b2404210b076b08460848671b271804187317031403142a04310648787b471b361b374b1b7314031431064b9b498b198918474834381a0814081a8418041) = box12133_13_gram40_run0 :=
  box12133_13_gram40_run0_eq

def box12133_13_gram40 : Tree 12 := .close 32 0xb062b2404210b076b08460848671b271804187317031403142a04310648787b471b361b374b1b7314031431064b9b498b198918474834381a0814081a8418041
private theorem box12133_13_gram40_checked : box12133_13_gram40.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram30_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram40_run (by decide +kernel)

def box12133_13_gram30 : Tree 12 := .split 7 0x96b88671a0416183807370818731 4 8 (65394931767721) box12133_13_gram31 box12133_13_gram40
theorem box12133_13_gram30_checked : box12133_13_gram30.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram29_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram30_run box12133_13_gram30_left_eq box12133_13_gram30_right_eq box12133_13_gram31_checked box12133_13_gram40_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
