module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box15.Bounds

/-! # Gram checks for row 12133 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram31_left.bind (run row12133Orientation.signs 3 0xa041b1836183))).map Grid.toRows)
private def box12133_15_gram32_run0 : Option (Grid 12) := box12133_15_gram32_run0Rows.map Grid.ofRows
private theorem box12133_15_gram32_run0_eq : (box12133_15_gram31_left.bind (run row12133Orientation.signs 3 0xa041b1836183)) = box12133_15_gram32_run0 := by decide +kernel

private theorem box12133_15_gram32_run : box12133_15_gram31_left.bind (run row12133Orientation.signs 3 0xa041b1836183) = box12133_15_gram32_run0 :=
  box12133_15_gram32_run0_eq

private def box12133_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram32_run0 0 0 4 8 (67289080423830) false).map Grid.toRows)
private def box12133_15_gram32_left : Option (Grid 12) := box12133_15_gram32_leftRows.map Grid.ofRows
private theorem box12133_15_gram32_left_eq : splitChild? row12133Orientation.signs box12133_15_gram32_run0 0 0 4 8 (67289080423830) false = box12133_15_gram32_left := by decide +kernel

private def box12133_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram32_run0 0 0 4 8 (67289080423830) true).map Grid.toRows)
private def box12133_15_gram32_right : Option (Grid 12) := box12133_15_gram32_rightRows.map Grid.ofRows
private theorem box12133_15_gram32_right_eq : splitChild? row12133Orientation.signs box12133_15_gram32_run0 0 0 4 8 (67289080423830) true = box12133_15_gram32_right := by decide +kernel

private def box12133_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram32_left.bind (run row12133Orientation.signs 4 0x64a74310b4984081))).map Grid.toRows)
private def box12133_15_gram33_run0 : Option (Grid 12) := box12133_15_gram33_run0Rows.map Grid.ofRows
private theorem box12133_15_gram33_run0_eq : (box12133_15_gram32_left.bind (run row12133Orientation.signs 4 0x64a74310b4984081)) = box12133_15_gram33_run0 := by decide +kernel

private theorem box12133_15_gram33_run : box12133_15_gram32_left.bind (run row12133Orientation.signs 4 0x64a74310b4984081) = box12133_15_gram33_run0 :=
  box12133_15_gram33_run0_eq

private def box12133_15_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram33_run0 0 0 1 10 (97309804089540) false).map Grid.toRows)
private def box12133_15_gram33_left : Option (Grid 12) := box12133_15_gram33_leftRows.map Grid.ofRows
private theorem box12133_15_gram33_left_eq : splitChild? row12133Orientation.signs box12133_15_gram33_run0 0 0 1 10 (97309804089540) false = box12133_15_gram33_left := by decide +kernel

private def box12133_15_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram33_run0 0 0 1 10 (97309804089540) true).map Grid.toRows)
private def box12133_15_gram33_right : Option (Grid 12) := box12133_15_gram33_rightRows.map Grid.ofRows
private theorem box12133_15_gram33_right_eq : splitChild? row12133Orientation.signs box12133_15_gram33_run0 0 0 1 10 (97309804089540) true = box12133_15_gram33_right := by decide +kernel

private def box12133_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram33_left.bind (run row12133Orientation.signs 10 0x21303240421021303240421042a0a081a841a041))).map Grid.toRows)
private def box12133_15_gram34_run0 : Option (Grid 12) := box12133_15_gram34_run0Rows.map Grid.ofRows
private theorem box12133_15_gram34_run0_eq : (box12133_15_gram33_left.bind (run row12133Orientation.signs 10 0x21303240421021303240421042a0a081a841a041)) = box12133_15_gram34_run0 := by decide +kernel

private theorem box12133_15_gram34_run : box12133_15_gram33_left.bind (run row12133Orientation.signs 10 0x21303240421021303240421042a0a081a841a041) = box12133_15_gram34_run0 :=
  box12133_15_gram34_run0_eq

private def box12133_15_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram34_run0 0 0 1 8 (55747005335960) false).map Grid.toRows)
private def box12133_15_gram34_left : Option (Grid 12) := box12133_15_gram34_leftRows.map Grid.ofRows
private theorem box12133_15_gram34_left_eq : splitChild? row12133Orientation.signs box12133_15_gram34_run0 0 0 1 8 (55747005335960) false = box12133_15_gram34_left := by decide +kernel

private def box12133_15_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram34_run0 0 0 1 8 (55747005335960) true).map Grid.toRows)
private def box12133_15_gram34_right : Option (Grid 12) := box12133_15_gram34_rightRows.map Grid.ofRows
private theorem box12133_15_gram34_right_eq : splitChild? row12133Orientation.signs box12133_15_gram34_run0 0 0 1 8 (55747005335960) true = box12133_15_gram34_right := by decide +kernel

private def box12133_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram34_left.bind (run row12133Orientation.signs 26 0x312021b772b6b276b284827372b1b2a182a1ba81b78187318431423142a021a0a8404310a210b18371834381a0814081a8418041))).map Grid.toRows)
private def box12133_15_gram35_run0 : Option (Grid 12) := box12133_15_gram35_run0Rows.map Grid.ofRows
private theorem box12133_15_gram35_run0_eq : (box12133_15_gram34_left.bind (run row12133Orientation.signs 26 0x312021b772b6b276b284827372b1b2a182a1ba81b78187318431423142a021a0a8404310a210b18371834381a0814081a8418041)) = box12133_15_gram35_run0 := by decide +kernel

private theorem box12133_15_gram35_run : box12133_15_gram34_left.bind (run row12133Orientation.signs 26 0x312021b772b6b276b284827372b1b2a182a1ba81b78187318431423142a021a0a8404310a210b18371834381a0814081a8418041) = box12133_15_gram35_run0 :=
  box12133_15_gram35_run0_eq

def box12133_15_gram35 : Tree 12 := .close 26 0x312021b772b6b276b284827372b1b2a182a1ba81b78187318431423142a021a0a8404310a210b18371834381a0814081a8418041
private theorem box12133_15_gram35_checked : box12133_15_gram35.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram34_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram35_run (by decide +kernel)

private def box12133_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram34_right.bind (run row12133Orientation.signs 32 0x312032b4218442b3b432423182403240213084b942b8b243b4324231824032402130b420b243b0626032423142a0324021304210b243b043a04142a032402130431042104381a0814081a841803132404210))).map Grid.toRows)
private def box12133_15_gram36_run0 : Option (Grid 12) := box12133_15_gram36_run0Rows.map Grid.ofRows
private theorem box12133_15_gram36_run0_eq : (box12133_15_gram34_right.bind (run row12133Orientation.signs 32 0x312032b4218442b3b432423182403240213084b942b8b243b4324231824032402130b420b243b0626032423142a0324021304210b243b043a04142a032402130431042104381a0814081a841803132404210)) = box12133_15_gram36_run0 := by decide +kernel

private def box12133_15_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram36_run0.bind (run row12133Orientation.signs 9 0x312032b4218442b3b4324231824032402130))).map Grid.toRows)
private def box12133_15_gram36_run32 : Option (Grid 12) := box12133_15_gram36_run32Rows.map Grid.ofRows
private theorem box12133_15_gram36_run32_eq : (box12133_15_gram36_run0.bind (run row12133Orientation.signs 9 0x312032b4218442b3b4324231824032402130)) = box12133_15_gram36_run32 := by decide +kernel

private theorem box12133_15_gram36_run : box12133_15_gram34_right.bind (run row12133Orientation.signs 41 0x312032b4218442b3b432423182403240213084b942b8b243b4324231824032402130b420b243b0626032423142a0324021304210b243b043a04142a032402130431042104381a0814081a841803132404210) = box12133_15_gram36_run32 :=
  run_from_eq row12133Orientation.signs 32 9 0x312032b4218442b3b432423182403240213084b942b8b243b4324231824032402130b420b243b0626032423142a0324021304210b243b043a04142a032402130431042104381a0814081a841803132404210 box12133_15_gram36_run0_eq (box12133_15_gram36_run32_eq)

def box12133_15_gram36 : Tree 12 := .close 41 0x312032b4218442b3b432423182403240213084b942b8b243b4324231824032402130b420b243b0626032423142a0324021304210b243b043a04142a032402130431042104381a0814081a841803132404210
private theorem box12133_15_gram36_checked : box12133_15_gram36.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram34_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram36_run (by decide +kernel)

def box12133_15_gram34 : Tree 12 := .split 10 0x21303240421021303240421042a0a081a841a041 1 8 (55747005335960) box12133_15_gram35 box12133_15_gram36
private theorem box12133_15_gram34_checked : box12133_15_gram34.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram33_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram34_run box12133_15_gram34_left_eq box12133_15_gram34_right_eq box12133_15_gram35_checked box12133_15_gram36_checked

private def box12133_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram33_right.bind (run row12133Orientation.signs 2 0x42a0a041))).map Grid.toRows)
private def box12133_15_gram37_run0 : Option (Grid 12) := box12133_15_gram37_run0Rows.map Grid.ofRows
private theorem box12133_15_gram37_run0_eq : (box12133_15_gram33_right.bind (run row12133Orientation.signs 2 0x42a0a041)) = box12133_15_gram37_run0 := by decide +kernel

private theorem box12133_15_gram37_run : box12133_15_gram33_right.bind (run row12133Orientation.signs 2 0x42a0a041) = box12133_15_gram37_run0 :=
  box12133_15_gram37_run0_eq

private def box12133_15_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram37_run0 0 0 1 8 (55747005335960) false).map Grid.toRows)
private def box12133_15_gram37_left : Option (Grid 12) := box12133_15_gram37_leftRows.map Grid.ofRows
private theorem box12133_15_gram37_left_eq : splitChild? row12133Orientation.signs box12133_15_gram37_run0 0 0 1 8 (55747005335960) false = box12133_15_gram37_left := by decide +kernel

private def box12133_15_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram37_run0 0 0 1 8 (55747005335960) true).map Grid.toRows)
private def box12133_15_gram37_right : Option (Grid 12) := box12133_15_gram37_rightRows.map Grid.ofRows
private theorem box12133_15_gram37_right_eq : splitChild? row12133Orientation.signs box12133_15_gram37_run0 0 0 1 8 (55747005335960) true = box12133_15_gram37_right := by decide +kernel

private def box12133_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram37_left.bind (run row12133Orientation.signs 32 0xb062b042b432423121b0b24032402130b42043103210b498b084b0624081b2718431423142a021a03240431042106084b1837183b7814381a08140818671a84180418731))).map Grid.toRows)
private def box12133_15_gram38_run0 : Option (Grid 12) := box12133_15_gram38_run0Rows.map Grid.ofRows
private theorem box12133_15_gram38_run0_eq : (box12133_15_gram37_left.bind (run row12133Orientation.signs 32 0xb062b042b432423121b0b24032402130b42043103210b498b084b0624081b2718431423142a021a03240431042106084b1837183b7814381a08140818671a84180418731)) = box12133_15_gram38_run0 := by decide +kernel

private def box12133_15_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram38_run0.bind (run row12133Orientation.signs 2 0xb062b042))).map Grid.toRows)
private def box12133_15_gram38_run32 : Option (Grid 12) := box12133_15_gram38_run32Rows.map Grid.ofRows
private theorem box12133_15_gram38_run32_eq : (box12133_15_gram38_run0.bind (run row12133Orientation.signs 2 0xb062b042)) = box12133_15_gram38_run32 := by decide +kernel

private theorem box12133_15_gram38_run : box12133_15_gram37_left.bind (run row12133Orientation.signs 34 0xb062b042b432423121b0b24032402130b42043103210b498b084b0624081b2718431423142a021a03240431042106084b1837183b7814381a08140818671a84180418731) = box12133_15_gram38_run32 :=
  run_from_eq row12133Orientation.signs 32 2 0xb062b042b432423121b0b24032402130b42043103210b498b084b0624081b2718431423142a021a03240431042106084b1837183b7814381a08140818671a84180418731 box12133_15_gram38_run0_eq (box12133_15_gram38_run32_eq)

def box12133_15_gram38 : Tree 12 := .close 34 0xb062b042b432423121b0b24032402130b42043103210b498b084b0624081b2718431423142a021a03240431042106084b1837183b7814381a08140818671a84180418731
private theorem box12133_15_gram38_checked : box12133_15_gram38.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram37_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram38_run (by decide +kernel)

private def box12133_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram37_right.bind (run row12133Orientation.signs 31 0xb243603242313240213042313240213042313240213042313240213042103240213042a021a0b580a041324043104210b084ba8143814081a84187318031))).map Grid.toRows)
private def box12133_15_gram39_run0 : Option (Grid 12) := box12133_15_gram39_run0Rows.map Grid.ofRows
private theorem box12133_15_gram39_run0_eq : (box12133_15_gram37_right.bind (run row12133Orientation.signs 31 0xb243603242313240213042313240213042313240213042313240213042103240213042a021a0b580a041324043104210b084ba8143814081a84187318031)) = box12133_15_gram39_run0 := by decide +kernel

private theorem box12133_15_gram39_run : box12133_15_gram37_right.bind (run row12133Orientation.signs 31 0xb243603242313240213042313240213042313240213042313240213042103240213042a021a0b580a041324043104210b084ba8143814081a84187318031) = box12133_15_gram39_run0 :=
  box12133_15_gram39_run0_eq

private def box12133_15_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram39_run0 0 0 4 8 (48582726188716) false).map Grid.toRows)
private def box12133_15_gram39_left : Option (Grid 12) := box12133_15_gram39_leftRows.map Grid.ofRows
private theorem box12133_15_gram39_left_eq : splitChild? row12133Orientation.signs box12133_15_gram39_run0 0 0 4 8 (48582726188716) false = box12133_15_gram39_left := by decide +kernel

private def box12133_15_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram39_run0 0 0 4 8 (48582726188716) true).map Grid.toRows)
private def box12133_15_gram39_right : Option (Grid 12) := box12133_15_gram39_rightRows.map Grid.ofRows
private theorem box12133_15_gram39_right_eq : splitChild? row12133Orientation.signs box12133_15_gram39_run0 0 0 4 8 (48582726188716) true = box12133_15_gram39_right := by decide +kernel

private def box12133_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram39_left.bind (run row12133Orientation.signs 20 0xb042b24042b8b084b062b2a1ba402130b498b198ba85a2859184b08460848671a841824064206120))).map Grid.toRows)
private def box12133_15_gram40_run0 : Option (Grid 12) := box12133_15_gram40_run0Rows.map Grid.ofRows
private theorem box12133_15_gram40_run0_eq : (box12133_15_gram39_left.bind (run row12133Orientation.signs 20 0xb042b24042b8b084b062b2a1ba402130b498b198ba85a2859184b08460848671a841824064206120)) = box12133_15_gram40_run0 := by decide +kernel

private theorem box12133_15_gram40_run : box12133_15_gram39_left.bind (run row12133Orientation.signs 20 0xb042b24042b8b084b062b2a1ba402130b498b198ba85a2859184b08460848671a841824064206120) = box12133_15_gram40_run0 :=
  box12133_15_gram40_run0_eq

def box12133_15_gram40 : Tree 12 := .close 20 0xb042b24042b8b084b062b2a1ba402130b498b198ba85a2859184b08460848671a841824064206120
private theorem box12133_15_gram40_checked : box12133_15_gram40.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram39_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram40_run (by decide +kernel)

private def box12133_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram39_right.bind (run row12133Orientation.signs 18 0xba2121a0ba40b2402130b498b198ba85a2859184b084b0626032a0814081a84182403240))).map Grid.toRows)
private def box12133_15_gram41_run0 : Option (Grid 12) := box12133_15_gram41_run0Rows.map Grid.ofRows
private theorem box12133_15_gram41_run0_eq : (box12133_15_gram39_right.bind (run row12133Orientation.signs 18 0xba2121a0ba40b2402130b498b198ba85a2859184b084b0626032a0814081a84182403240)) = box12133_15_gram41_run0 := by decide +kernel

private theorem box12133_15_gram41_run : box12133_15_gram39_right.bind (run row12133Orientation.signs 18 0xba2121a0ba40b2402130b498b198ba85a2859184b084b0626032a0814081a84182403240) = box12133_15_gram41_run0 :=
  box12133_15_gram41_run0_eq

def box12133_15_gram41 : Tree 12 := .close 18 0xba2121a0ba40b2402130b498b198ba85a2859184b084b0626032a0814081a84182403240
private theorem box12133_15_gram41_checked : box12133_15_gram41.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram39_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram41_run (by decide +kernel)

def box12133_15_gram39 : Tree 12 := .split 31 0xb243603242313240213042313240213042313240213042313240213042103240213042a021a0b580a041324043104210b084ba8143814081a84187318031 4 8 (48582726188716) box12133_15_gram40 box12133_15_gram41
private theorem box12133_15_gram39_checked : box12133_15_gram39.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram37_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram39_run box12133_15_gram39_left_eq box12133_15_gram39_right_eq box12133_15_gram40_checked box12133_15_gram41_checked

def box12133_15_gram37 : Tree 12 := .split 2 0x42a0a041 1 8 (55747005335960) box12133_15_gram38 box12133_15_gram39
private theorem box12133_15_gram37_checked : box12133_15_gram37.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram33_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram37_run box12133_15_gram37_left_eq box12133_15_gram37_right_eq box12133_15_gram38_checked box12133_15_gram39_checked

def box12133_15_gram33 : Tree 12 := .split 4 0x64a74310b4984081 1 10 (97309804089540) box12133_15_gram34 box12133_15_gram37
private theorem box12133_15_gram33_checked : box12133_15_gram33.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram32_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram33_run box12133_15_gram33_left_eq box12133_15_gram33_right_eq box12133_15_gram34_checked box12133_15_gram37_checked

private def box12133_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram32_right.bind (run row12133Orientation.signs 32 0xa072a2b172b121b0ba40b240b076ba85b2717031403142a0b580a850431042105098ba84b08471b390418041b731b498b19891844381a08170814081a8418041))).map Grid.toRows)
private def box12133_15_gram42_run0 : Option (Grid 12) := box12133_15_gram42_run0Rows.map Grid.ofRows
private theorem box12133_15_gram42_run0_eq : (box12133_15_gram32_right.bind (run row12133Orientation.signs 32 0xa072a2b172b121b0ba40b240b076ba85b2717031403142a0b580a850431042105098ba84b08471b390418041b731b498b19891844381a08170814081a8418041)) = box12133_15_gram42_run0 := by decide +kernel

private theorem box12133_15_gram42_run : box12133_15_gram32_right.bind (run row12133Orientation.signs 32 0xa072a2b172b121b0ba40b240b076ba85b2717031403142a0b580a850431042105098ba84b08471b390418041b731b498b19891844381a08170814081a8418041) = box12133_15_gram42_run0 :=
  box12133_15_gram42_run0_eq

def box12133_15_gram42 : Tree 12 := .close 32 0xa072a2b172b121b0ba40b240b076ba85b2717031403142a0b580a850431042105098ba84b08471b390418041b731b498b19891844381a08170814081a8418041
private theorem box12133_15_gram42_checked : box12133_15_gram42.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram32_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram42_run (by decide +kernel)

def box12133_15_gram32 : Tree 12 := .split 3 0xa041b1836183 4 8 (67289080423830) box12133_15_gram33 box12133_15_gram42
theorem box12133_15_gram32_checked : box12133_15_gram32.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram31_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram32_run box12133_15_gram32_left_eq box12133_15_gram32_right_eq box12133_15_gram33_checked box12133_15_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
