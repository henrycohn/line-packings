module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box14.Bounds

/-! # Gram checks for row 12133 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram31_left.bind (run row12133Orientation.signs 2 0xa0416183))).map Grid.toRows)
private def box12133_14_gram32_run0 : Option (Grid 12) := box12133_14_gram32_run0Rows.map Grid.ofRows
private theorem box12133_14_gram32_run0_eq : (box12133_14_gram31_left.bind (run row12133Orientation.signs 2 0xa0416183)) = box12133_14_gram32_run0 := by decide +kernel

private theorem box12133_14_gram32_run : box12133_14_gram31_left.bind (run row12133Orientation.signs 2 0xa0416183) = box12133_14_gram32_run0 :=
  box12133_14_gram32_run0_eq

private def box12133_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram32_run0 0 0 4 8 (66341232893706) false).map Grid.toRows)
private def box12133_14_gram32_left : Option (Grid 12) := box12133_14_gram32_leftRows.map Grid.ofRows
private theorem box12133_14_gram32_left_eq : splitChild? row12133Orientation.signs box12133_14_gram32_run0 0 0 4 8 (66341232893706) false = box12133_14_gram32_left := by decide +kernel

private def box12133_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram32_run0 0 0 4 8 (66341232893706) true).map Grid.toRows)
private def box12133_14_gram32_right : Option (Grid 12) := box12133_14_gram32_rightRows.map Grid.ofRows
private theorem box12133_14_gram32_right_eq : splitChild? row12133Orientation.signs box12133_14_gram32_run0 0 0 4 8 (66341232893706) true = box12133_14_gram32_right := by decide +kernel

private def box12133_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram32_left.bind (run row12133Orientation.signs 6 0xb58064a7b0844310b4984081))).map Grid.toRows)
private def box12133_14_gram33_run0 : Option (Grid 12) := box12133_14_gram33_run0Rows.map Grid.ofRows
private theorem box12133_14_gram33_run0_eq : (box12133_14_gram32_left.bind (run row12133Orientation.signs 6 0xb58064a7b0844310b4984081)) = box12133_14_gram33_run0 := by decide +kernel

private theorem box12133_14_gram33_run : box12133_14_gram32_left.bind (run row12133Orientation.signs 6 0xb58064a7b0844310b4984081) = box12133_14_gram33_run0 :=
  box12133_14_gram33_run0_eq

private def box12133_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram33_run0 0 0 1 10 (96485009565133) false).map Grid.toRows)
private def box12133_14_gram33_left : Option (Grid 12) := box12133_14_gram33_leftRows.map Grid.ofRows
private theorem box12133_14_gram33_left_eq : splitChild? row12133Orientation.signs box12133_14_gram33_run0 0 0 1 10 (96485009565133) false = box12133_14_gram33_left := by decide +kernel

private def box12133_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram33_run0 0 0 1 10 (96485009565133) true).map Grid.toRows)
private def box12133_14_gram33_right : Option (Grid 12) := box12133_14_gram33_rightRows.map Grid.ofRows
private theorem box12133_14_gram33_right_eq : splitChild? row12133Orientation.signs box12133_14_gram33_run0 0 0 1 10 (96485009565133) true = box12133_14_gram33_right := by decide +kernel

private def box12133_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram33_left.bind (run row12133Orientation.signs 7 0x21303240421042a0a081a841a041))).map Grid.toRows)
private def box12133_14_gram34_run0 : Option (Grid 12) := box12133_14_gram34_run0Rows.map Grid.ofRows
private theorem box12133_14_gram34_run0_eq : (box12133_14_gram33_left.bind (run row12133Orientation.signs 7 0x21303240421042a0a081a841a041)) = box12133_14_gram34_run0 := by decide +kernel

private theorem box12133_14_gram34_run : box12133_14_gram33_left.bind (run row12133Orientation.signs 7 0x21303240421042a0a081a841a041) = box12133_14_gram34_run0 :=
  box12133_14_gram34_run0_eq

private def box12133_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram34_run0 0 0 1 8 (54794006694653) false).map Grid.toRows)
private def box12133_14_gram34_left : Option (Grid 12) := box12133_14_gram34_leftRows.map Grid.ofRows
private theorem box12133_14_gram34_left_eq : splitChild? row12133Orientation.signs box12133_14_gram34_run0 0 0 1 8 (54794006694653) false = box12133_14_gram34_left := by decide +kernel

private def box12133_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram34_run0 0 0 1 8 (54794006694653) true).map Grid.toRows)
private def box12133_14_gram34_right : Option (Grid 12) := box12133_14_gram34_rightRows.map Grid.ofRows
private theorem box12133_14_gram34_right_eq : splitChild? row12133Orientation.signs box12133_14_gram34_run0 0 0 1 8 (54794006694653) true = box12133_14_gram34_right := by decide +kernel

private def box12133_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram34_left.bind (run row12133Orientation.signs 29 0x312021b772b6b276b284827372b1b2a182a1ba81b7818431423142a021a021304310a210ba85b18371834381a0814081a8418041873132404210))).map Grid.toRows)
private def box12133_14_gram35_run0 : Option (Grid 12) := box12133_14_gram35_run0Rows.map Grid.ofRows
private theorem box12133_14_gram35_run0_eq : (box12133_14_gram34_left.bind (run row12133Orientation.signs 29 0x312021b772b6b276b284827372b1b2a182a1ba81b7818431423142a021a021304310a210ba85b18371834381a0814081a8418041873132404210)) = box12133_14_gram35_run0 := by decide +kernel

private theorem box12133_14_gram35_run : box12133_14_gram34_left.bind (run row12133Orientation.signs 29 0x312021b772b6b276b284827372b1b2a182a1ba81b7818431423142a021a021304310a210ba85b18371834381a0814081a8418041873132404210) = box12133_14_gram35_run0 :=
  box12133_14_gram35_run0_eq

def box12133_14_gram35 : Tree 12 := .close 29 0x312021b772b6b276b284827372b1b2a182a1ba81b7818431423142a021a021304310a210ba85b18371834381a0814081a8418041873132404210
private theorem box12133_14_gram35_checked : box12133_14_gram35.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram34_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram35_run (by decide +kernel)

private def box12133_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram34_right.bind (run row12133Orientation.signs 32 0x312032b4218442b3b43242313240213042b8b24382403240b420b243b0626032423142a0324021304210b243b043a04142a032402130431042104381a0814081a841803132404210))).map Grid.toRows)
private def box12133_14_gram36_run0 : Option (Grid 12) := box12133_14_gram36_run0Rows.map Grid.ofRows
private theorem box12133_14_gram36_run0_eq : (box12133_14_gram34_right.bind (run row12133Orientation.signs 32 0x312032b4218442b3b43242313240213042b8b24382403240b420b243b0626032423142a0324021304210b243b043a04142a032402130431042104381a0814081a841803132404210)) = box12133_14_gram36_run0 := by decide +kernel

private def box12133_14_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram36_run0.bind (run row12133Orientation.signs 4 0x312032b4218442b3))).map Grid.toRows)
private def box12133_14_gram36_run32 : Option (Grid 12) := box12133_14_gram36_run32Rows.map Grid.ofRows
private theorem box12133_14_gram36_run32_eq : (box12133_14_gram36_run0.bind (run row12133Orientation.signs 4 0x312032b4218442b3)) = box12133_14_gram36_run32 := by decide +kernel

private theorem box12133_14_gram36_run : box12133_14_gram34_right.bind (run row12133Orientation.signs 36 0x312032b4218442b3b43242313240213042b8b24382403240b420b243b0626032423142a0324021304210b243b043a04142a032402130431042104381a0814081a841803132404210) = box12133_14_gram36_run32 :=
  run_from_eq row12133Orientation.signs 32 4 0x312032b4218442b3b43242313240213042b8b24382403240b420b243b0626032423142a0324021304210b243b043a04142a032402130431042104381a0814081a841803132404210 box12133_14_gram36_run0_eq (box12133_14_gram36_run32_eq)

def box12133_14_gram36 : Tree 12 := .close 36 0x312032b4218442b3b43242313240213042b8b24382403240b420b243b0626032423142a0324021304210b243b043a04142a032402130431042104381a0814081a841803132404210
private theorem box12133_14_gram36_checked : box12133_14_gram36.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram34_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram36_run (by decide +kernel)

def box12133_14_gram34 : Tree 12 := .split 7 0x21303240421042a0a081a841a041 1 8 (54794006694653) box12133_14_gram35 box12133_14_gram36
private theorem box12133_14_gram34_checked : box12133_14_gram34.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram33_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram34_run box12133_14_gram34_left_eq box12133_14_gram34_right_eq box12133_14_gram35_checked box12133_14_gram36_checked

private def box12133_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram33_right.bind (run row12133Orientation.signs 2 0x42a0a041))).map Grid.toRows)
private def box12133_14_gram37_run0 : Option (Grid 12) := box12133_14_gram37_run0Rows.map Grid.ofRows
private theorem box12133_14_gram37_run0_eq : (box12133_14_gram33_right.bind (run row12133Orientation.signs 2 0x42a0a041)) = box12133_14_gram37_run0 := by decide +kernel

private theorem box12133_14_gram37_run : box12133_14_gram33_right.bind (run row12133Orientation.signs 2 0x42a0a041) = box12133_14_gram37_run0 :=
  box12133_14_gram37_run0_eq

private def box12133_14_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram37_run0 0 0 1 8 (54794006694653) false).map Grid.toRows)
private def box12133_14_gram37_left : Option (Grid 12) := box12133_14_gram37_leftRows.map Grid.ofRows
private theorem box12133_14_gram37_left_eq : splitChild? row12133Orientation.signs box12133_14_gram37_run0 0 0 1 8 (54794006694653) false = box12133_14_gram37_left := by decide +kernel

private def box12133_14_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram37_run0 0 0 1 8 (54794006694653) true).map Grid.toRows)
private def box12133_14_gram37_right : Option (Grid 12) := box12133_14_gram37_rightRows.map Grid.ofRows
private theorem box12133_14_gram37_right_eq : splitChild? row12133Orientation.signs box12133_14_gram37_run0 0 0 1 8 (54794006694653) true = box12133_14_gram37_right := by decide +kernel

private def box12133_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram37_left.bind (run row12133Orientation.signs 32 0xb062b042b4324231b24032402130b4203210b498b084b243b062b2a1ba814081a8418431423142a021a032404310a2104210ba856084b1834381a08140818671a84180418731))).map Grid.toRows)
private def box12133_14_gram38_run0 : Option (Grid 12) := box12133_14_gram38_run0Rows.map Grid.ofRows
private theorem box12133_14_gram38_run0_eq : (box12133_14_gram37_left.bind (run row12133Orientation.signs 32 0xb062b042b4324231b24032402130b4203210b498b084b243b062b2a1ba814081a8418431423142a021a032404310a2104210ba856084b1834381a08140818671a84180418731)) = box12133_14_gram38_run0 := by decide +kernel

private def box12133_14_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram38_run0.bind (run row12133Orientation.signs 3 0xb062b042b432))).map Grid.toRows)
private def box12133_14_gram38_run32 : Option (Grid 12) := box12133_14_gram38_run32Rows.map Grid.ofRows
private theorem box12133_14_gram38_run32_eq : (box12133_14_gram38_run0.bind (run row12133Orientation.signs 3 0xb062b042b432)) = box12133_14_gram38_run32 := by decide +kernel

private theorem box12133_14_gram38_run : box12133_14_gram37_left.bind (run row12133Orientation.signs 35 0xb062b042b4324231b24032402130b4203210b498b084b243b062b2a1ba814081a8418431423142a021a032404310a2104210ba856084b1834381a08140818671a84180418731) = box12133_14_gram38_run32 :=
  run_from_eq row12133Orientation.signs 32 3 0xb062b042b4324231b24032402130b4203210b498b084b243b062b2a1ba814081a8418431423142a021a032404310a2104210ba856084b1834381a08140818671a84180418731 box12133_14_gram38_run0_eq (box12133_14_gram38_run32_eq)

def box12133_14_gram38 : Tree 12 := .close 35 0xb062b042b4324231b24032402130b4203210b498b084b243b062b2a1ba814081a8418431423142a021a032404310a2104210ba856084b1834381a08140818671a84180418731
private theorem box12133_14_gram38_checked : box12133_14_gram38.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram37_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram38_run (by decide +kernel)

private def box12133_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram37_right.bind (run row12133Orientation.signs 32 0x6084b243867142313240642061206084867142312130324064206120421042a021a0b5802130b043ba81a0419041a840324043104210b19891844381408187318031))).map Grid.toRows)
private def box12133_14_gram39_run0 : Option (Grid 12) := box12133_14_gram39_run0Rows.map Grid.ofRows
private theorem box12133_14_gram39_run0_eq : (box12133_14_gram37_right.bind (run row12133Orientation.signs 32 0x6084b243867142313240642061206084867142312130324064206120421042a021a0b5802130b043ba81a0419041a840324043104210b19891844381408187318031)) = box12133_14_gram39_run0 := by decide +kernel

private def box12133_14_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram39_run0.bind (run row12133Orientation.signs 1 0x6084))).map Grid.toRows)
private def box12133_14_gram39_run32 : Option (Grid 12) := box12133_14_gram39_run32Rows.map Grid.ofRows
private theorem box12133_14_gram39_run32_eq : (box12133_14_gram39_run0.bind (run row12133Orientation.signs 1 0x6084)) = box12133_14_gram39_run32 := by decide +kernel

private theorem box12133_14_gram39_run : box12133_14_gram37_right.bind (run row12133Orientation.signs 33 0x6084b243867142313240642061206084867142312130324064206120421042a021a0b5802130b043ba81a0419041a840324043104210b19891844381408187318031) = box12133_14_gram39_run32 :=
  run_from_eq row12133Orientation.signs 32 1 0x6084b243867142313240642061206084867142312130324064206120421042a021a0b5802130b043ba81a0419041a840324043104210b19891844381408187318031 box12133_14_gram39_run0_eq (box12133_14_gram39_run32_eq)

private def box12133_14_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram39_run32 0 0 4 8 (47559797576208) false).map Grid.toRows)
private def box12133_14_gram39_left : Option (Grid 12) := box12133_14_gram39_leftRows.map Grid.ofRows
private theorem box12133_14_gram39_left_eq : splitChild? row12133Orientation.signs box12133_14_gram39_run32 0 0 4 8 (47559797576208) false = box12133_14_gram39_left := by decide +kernel

private def box12133_14_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram39_run32 0 0 4 8 (47559797576208) true).map Grid.toRows)
private def box12133_14_gram39_right : Option (Grid 12) := box12133_14_gram39_rightRows.map Grid.ofRows
private theorem box12133_14_gram39_right_eq : splitChild? row12133Orientation.signs box12133_14_gram39_run32 0 0 4 8 (47559797576208) true = box12133_14_gram39_right := by decide +kernel

private def box12133_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram39_left.bind (run row12133Orientation.signs 18 0xb0424231b24042b8b084b062b2a1ba402130b498b198ba85a2859184b0846084a8418240))).map Grid.toRows)
private def box12133_14_gram40_run0 : Option (Grid 12) := box12133_14_gram40_run0Rows.map Grid.ofRows
private theorem box12133_14_gram40_run0_eq : (box12133_14_gram39_left.bind (run row12133Orientation.signs 18 0xb0424231b24042b8b084b062b2a1ba402130b498b198ba85a2859184b0846084a8418240)) = box12133_14_gram40_run0 := by decide +kernel

private theorem box12133_14_gram40_run : box12133_14_gram39_left.bind (run row12133Orientation.signs 18 0xb0424231b24042b8b084b062b2a1ba402130b498b198ba85a2859184b0846084a8418240) = box12133_14_gram40_run0 :=
  box12133_14_gram40_run0_eq

def box12133_14_gram40 : Tree 12 := .close 18 0xb0424231b24042b8b084b062b2a1ba402130b498b198ba85a2859184b0846084a8418240
private theorem box12133_14_gram40_checked : box12133_14_gram40.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram39_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram40_run (by decide +kernel)

private def box12133_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram39_right.bind (run row12133Orientation.signs 21 0xba2121a0ba40b24021304210b498b198b098ba85a285918490848043b0624381a0814081a84182403240))).map Grid.toRows)
private def box12133_14_gram41_run0 : Option (Grid 12) := box12133_14_gram41_run0Rows.map Grid.ofRows
private theorem box12133_14_gram41_run0_eq : (box12133_14_gram39_right.bind (run row12133Orientation.signs 21 0xba2121a0ba40b24021304210b498b198b098ba85a285918490848043b0624381a0814081a84182403240)) = box12133_14_gram41_run0 := by decide +kernel

private theorem box12133_14_gram41_run : box12133_14_gram39_right.bind (run row12133Orientation.signs 21 0xba2121a0ba40b24021304210b498b198b098ba85a285918490848043b0624381a0814081a84182403240) = box12133_14_gram41_run0 :=
  box12133_14_gram41_run0_eq

def box12133_14_gram41 : Tree 12 := .close 21 0xba2121a0ba40b24021304210b498b198b098ba85a285918490848043b0624381a0814081a84182403240
private theorem box12133_14_gram41_checked : box12133_14_gram41.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram39_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram41_run (by decide +kernel)

def box12133_14_gram39 : Tree 12 := .split 33 0x6084b243867142313240642061206084867142312130324064206120421042a021a0b5802130b043ba81a0419041a840324043104210b19891844381408187318031 4 8 (47559797576208) box12133_14_gram40 box12133_14_gram41
private theorem box12133_14_gram39_checked : box12133_14_gram39.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram37_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram39_run box12133_14_gram39_left_eq box12133_14_gram39_right_eq box12133_14_gram40_checked box12133_14_gram41_checked

def box12133_14_gram37 : Tree 12 := .split 2 0x42a0a041 1 8 (54794006694653) box12133_14_gram38 box12133_14_gram39
private theorem box12133_14_gram37_checked : box12133_14_gram37.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram33_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram37_run box12133_14_gram37_left_eq box12133_14_gram37_right_eq box12133_14_gram38_checked box12133_14_gram39_checked

def box12133_14_gram33 : Tree 12 := .split 6 0xb58064a7b0844310b4984081 1 10 (96485009565133) box12133_14_gram34 box12133_14_gram37
private theorem box12133_14_gram33_checked : box12133_14_gram33.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram32_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram33_run box12133_14_gram33_left_eq box12133_14_gram33_right_eq box12133_14_gram34_checked box12133_14_gram37_checked

private def box12133_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram32_right.bind (run row12133Orientation.signs 32 0xa072a2b172b121b0ba40b240b076ba85ba84b084b27180417031403142a0b580a85043104210b08471b350a2b731b498b19891844381a08170814081a8418041))).map Grid.toRows)
private def box12133_14_gram42_run0 : Option (Grid 12) := box12133_14_gram42_run0Rows.map Grid.ofRows
private theorem box12133_14_gram42_run0_eq : (box12133_14_gram32_right.bind (run row12133Orientation.signs 32 0xa072a2b172b121b0ba40b240b076ba85ba84b084b27180417031403142a0b580a85043104210b08471b350a2b731b498b19891844381a08170814081a8418041)) = box12133_14_gram42_run0 := by decide +kernel

private theorem box12133_14_gram42_run : box12133_14_gram32_right.bind (run row12133Orientation.signs 32 0xa072a2b172b121b0ba40b240b076ba85ba84b084b27180417031403142a0b580a85043104210b08471b350a2b731b498b19891844381a08170814081a8418041) = box12133_14_gram42_run0 :=
  box12133_14_gram42_run0_eq

def box12133_14_gram42 : Tree 12 := .close 32 0xa072a2b172b121b0ba40b240b076ba85ba84b084b27180417031403142a0b580a85043104210b08471b350a2b731b498b19891844381a08170814081a8418041
private theorem box12133_14_gram42_checked : box12133_14_gram42.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram32_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram42_run (by decide +kernel)

def box12133_14_gram32 : Tree 12 := .split 2 0xa0416183 4 8 (66341232893706) box12133_14_gram33 box12133_14_gram42
theorem box12133_14_gram32_checked : box12133_14_gram32.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram31_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram32_run box12133_14_gram32_left_eq box12133_14_gram32_right_eq box12133_14_gram33_checked box12133_14_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
