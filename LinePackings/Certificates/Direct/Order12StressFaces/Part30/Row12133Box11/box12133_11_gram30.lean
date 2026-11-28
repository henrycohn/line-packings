module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box11.Bounds

/-! # Gram checks for row 12133 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram29_left.bind (run row12133Orientation.signs 7 0x96b88671a0416183807370818731))).map Grid.toRows)
private def box12133_11_gram30_run0 : Option (Grid 12) := box12133_11_gram30_run0Rows.map Grid.ofRows
private theorem box12133_11_gram30_run0_eq : (box12133_11_gram29_left.bind (run row12133Orientation.signs 7 0x96b88671a0416183807370818731)) = box12133_11_gram30_run0 := by decide +kernel

private theorem box12133_11_gram30_run : box12133_11_gram29_left.bind (run row12133Orientation.signs 7 0x96b88671a0416183807370818731) = box12133_11_gram30_run0 :=
  box12133_11_gram30_run0_eq

private def box12133_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram30_run0 0 0 4 8 (63506969555342) false).map Grid.toRows)
private def box12133_11_gram30_left : Option (Grid 12) := box12133_11_gram30_leftRows.map Grid.ofRows
private theorem box12133_11_gram30_left_eq : splitChild? row12133Orientation.signs box12133_11_gram30_run0 0 0 4 8 (63506969555342) false = box12133_11_gram30_left := by decide +kernel

private def box12133_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram30_run0 0 0 4 8 (63506969555342) true).map Grid.toRows)
private def box12133_11_gram30_right : Option (Grid 12) := box12133_11_gram30_rightRows.map Grid.ofRows
private theorem box12133_11_gram30_right_eq : splitChild? row12133Orientation.signs box12133_11_gram30_run0 0 0 4 8 (63506969555342) true = box12133_11_gram30_right := by decide +kernel

private def box12133_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram30_left.bind (run row12133Orientation.signs 6 0xb58064a7b0844310b4984081))).map Grid.toRows)
private def box12133_11_gram31_run0 : Option (Grid 12) := box12133_11_gram31_run0Rows.map Grid.ofRows
private theorem box12133_11_gram31_run0_eq : (box12133_11_gram30_left.bind (run row12133Orientation.signs 6 0xb58064a7b0844310b4984081)) = box12133_11_gram31_run0 := by decide +kernel

private theorem box12133_11_gram31_run : box12133_11_gram30_left.bind (run row12133Orientation.signs 6 0xb58064a7b0844310b4984081) = box12133_11_gram31_run0 :=
  box12133_11_gram31_run0_eq

private def box12133_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram31_run0 0 0 1 10 (94017899261326) false).map Grid.toRows)
private def box12133_11_gram31_left : Option (Grid 12) := box12133_11_gram31_leftRows.map Grid.ofRows
private theorem box12133_11_gram31_left_eq : splitChild? row12133Orientation.signs box12133_11_gram31_run0 0 0 1 10 (94017899261326) false = box12133_11_gram31_left := by decide +kernel

private def box12133_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram31_run0 0 0 1 10 (94017899261326) true).map Grid.toRows)
private def box12133_11_gram31_right : Option (Grid 12) := box12133_11_gram31_rightRows.map Grid.ofRows
private theorem box12133_11_gram31_right_eq : splitChild? row12133Orientation.signs box12133_11_gram31_run0 0 0 1 10 (94017899261326) true = box12133_11_gram31_right := by decide +kernel

private def box12133_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram31_left.bind (run row12133Orientation.signs 10 0x21303240421021303240421042a0a081a841a041))).map Grid.toRows)
private def box12133_11_gram32_run0 : Option (Grid 12) := box12133_11_gram32_run0Rows.map Grid.ofRows
private theorem box12133_11_gram32_run0_eq : (box12133_11_gram31_left.bind (run row12133Orientation.signs 10 0x21303240421021303240421042a0a081a841a041)) = box12133_11_gram32_run0 := by decide +kernel

private theorem box12133_11_gram32_run : box12133_11_gram31_left.bind (run row12133Orientation.signs 10 0x21303240421021303240421042a0a081a841a041) = box12133_11_gram32_run0 :=
  box12133_11_gram32_run0_eq

private def box12133_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram32_run0 0 0 1 8 (51948717060130) false).map Grid.toRows)
private def box12133_11_gram32_left : Option (Grid 12) := box12133_11_gram32_leftRows.map Grid.ofRows
private theorem box12133_11_gram32_left_eq : splitChild? row12133Orientation.signs box12133_11_gram32_run0 0 0 1 8 (51948717060130) false = box12133_11_gram32_left := by decide +kernel

private def box12133_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram32_run0 0 0 1 8 (51948717060130) true).map Grid.toRows)
private def box12133_11_gram32_right : Option (Grid 12) := box12133_11_gram32_rightRows.map Grid.ofRows
private theorem box12133_11_gram32_right_eq : splitChild? row12133Orientation.signs box12133_11_gram32_run0 0 0 1 8 (51948717060130) true = box12133_11_gram32_right := by decide +kernel

private def box12133_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram32_left.bind (run row12133Orientation.signs 12 0x40b3b062b27143106084b783b18343814081867180418731))).map Grid.toRows)
private def box12133_11_gram33_run0 : Option (Grid 12) := box12133_11_gram33_run0Rows.map Grid.ofRows
private theorem box12133_11_gram33_run0_eq : (box12133_11_gram32_left.bind (run row12133Orientation.signs 12 0x40b3b062b27143106084b783b18343814081867180418731)) = box12133_11_gram33_run0 := by decide +kernel

private theorem box12133_11_gram33_run : box12133_11_gram32_left.bind (run row12133Orientation.signs 12 0x40b3b062b27143106084b783b18343814081867180418731) = box12133_11_gram33_run0 :=
  box12133_11_gram33_run0_eq

def box12133_11_gram33 : Tree 12 := .close 12 0x40b3b062b27143106084b783b18343814081867180418731
private theorem box12133_11_gram33_checked : box12133_11_gram33.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram32_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram33_run (by decide +kernel)

private def box12133_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram32_right.bind (run row12133Orientation.signs 32 0x10b3b143b04343b2b172b062b342b4326032b7814231b24032402140213042b8b498b19872b6b1849184b062b4324231b24082403240213084b96084b043b062b432603286714231b24032402130b420642061204210b243b06242a021a03240213042106084b243b781a04142a032402130642043104210b08460844381a08140818671a84187318031324061204210))).map Grid.toRows)
private def box12133_11_gram34_run0 : Option (Grid 12) := box12133_11_gram34_run0Rows.map Grid.ofRows
private theorem box12133_11_gram34_run0_eq : (box12133_11_gram32_right.bind (run row12133Orientation.signs 32 0x10b3b143b04343b2b172b062b342b4326032b7814231b24032402140213042b8b498b19872b6b1849184b062b4324231b24082403240213084b96084b043b062b432603286714231b24032402130b420642061204210b243b06242a021a03240213042106084b243b781a04142a032402130642043104210b08460844381a08140818671a84187318031324061204210)) = box12133_11_gram34_run0 := by decide +kernel

private def box12133_11_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram34_run0.bind (run row12133Orientation.signs 32 0x10b3b143b04343b2b172b062b342b4326032b7814231b24032402140213042b8b498b19872b6b1849184b062b4324231b24082403240213084b96084b043b062b432603286714231b24032402130b420))).map Grid.toRows)
private def box12133_11_gram34_run32 : Option (Grid 12) := box12133_11_gram34_run32Rows.map Grid.ofRows
private theorem box12133_11_gram34_run32_eq : (box12133_11_gram34_run0.bind (run row12133Orientation.signs 32 0x10b3b143b04343b2b172b062b342b4326032b7814231b24032402140213042b8b498b19872b6b1849184b062b4324231b24082403240213084b96084b043b062b432603286714231b24032402130b420)) = box12133_11_gram34_run32 := by decide +kernel

private def box12133_11_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram34_run32.bind (run row12133Orientation.signs 8 0x10b3b143b04343b2b172b062b342b432))).map Grid.toRows)
private def box12133_11_gram34_run64 : Option (Grid 12) := box12133_11_gram34_run64Rows.map Grid.ofRows
private theorem box12133_11_gram34_run64_eq : (box12133_11_gram34_run32.bind (run row12133Orientation.signs 8 0x10b3b143b04343b2b172b062b342b432)) = box12133_11_gram34_run64 := by decide +kernel

private theorem box12133_11_gram34_run : box12133_11_gram32_right.bind (run row12133Orientation.signs 72 0x10b3b143b04343b2b172b062b342b4326032b7814231b24032402140213042b8b498b19872b6b1849184b062b4324231b24082403240213084b96084b043b062b432603286714231b24032402130b420642061204210b243b06242a021a03240213042106084b243b781a04142a032402130642043104210b08460844381a08140818671a84187318031324061204210) = box12133_11_gram34_run64 :=
  run_from_eq row12133Orientation.signs 32 40 0x10b3b143b04343b2b172b062b342b4326032b7814231b24032402140213042b8b498b19872b6b1849184b062b4324231b24082403240213084b96084b043b062b432603286714231b24032402130b420642061204210b243b06242a021a03240213042106084b243b781a04142a032402130642043104210b08460844381a08140818671a84187318031324061204210 box12133_11_gram34_run0_eq (run_from_eq row12133Orientation.signs 32 8 0x10b3b143b04343b2b172b062b342b4326032b7814231b24032402140213042b8b498b19872b6b1849184b062b4324231b24082403240213084b96084b043b062b432603286714231b24032402130b420 box12133_11_gram34_run32_eq (box12133_11_gram34_run64_eq))

def box12133_11_gram34 : Tree 12 := .close 72 0x10b3b143b04343b2b172b062b342b4326032b7814231b24032402140213042b8b498b19872b6b1849184b062b4324231b24082403240213084b96084b043b062b432603286714231b24032402130b420642061204210b243b06242a021a03240213042106084b243b781a04142a032402130642043104210b08460844381a08140818671a84187318031324061204210
private theorem box12133_11_gram34_checked : box12133_11_gram34.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram32_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram34_run (by decide +kernel)

def box12133_11_gram32 : Tree 12 := .split 10 0x21303240421021303240421042a0a081a841a041 1 8 (51948717060130) box12133_11_gram33 box12133_11_gram34
private theorem box12133_11_gram32_checked : box12133_11_gram32.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram31_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram32_run box12133_11_gram32_left_eq box12133_11_gram32_right_eq box12133_11_gram33_checked box12133_11_gram34_checked

private def box12133_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram31_right.bind (run row12133Orientation.signs 2 0x42a0a041))).map Grid.toRows)
private def box12133_11_gram35_run0 : Option (Grid 12) := box12133_11_gram35_run0Rows.map Grid.ofRows
private theorem box12133_11_gram35_run0_eq : (box12133_11_gram31_right.bind (run row12133Orientation.signs 2 0x42a0a041)) = box12133_11_gram35_run0 := by decide +kernel

private theorem box12133_11_gram35_run : box12133_11_gram31_right.bind (run row12133Orientation.signs 2 0x42a0a041) = box12133_11_gram35_run0 :=
  box12133_11_gram35_run0_eq

private def box12133_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram35_run0 0 0 1 8 (51948717060130) false).map Grid.toRows)
private def box12133_11_gram35_left : Option (Grid 12) := box12133_11_gram35_leftRows.map Grid.ofRows
private theorem box12133_11_gram35_left_eq : splitChild? row12133Orientation.signs box12133_11_gram35_run0 0 0 1 8 (51948717060130) false = box12133_11_gram35_left := by decide +kernel

private def box12133_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram35_run0 0 0 1 8 (51948717060130) true).map Grid.toRows)
private def box12133_11_gram35_right : Option (Grid 12) := box12133_11_gram35_rightRows.map Grid.ofRows
private theorem box12133_11_gram35_right_eq : splitChild? row12133Orientation.signs box12133_11_gram35_run0 0 0 1 8 (51948717060130) true = box12133_11_gram35_right := by decide +kernel

private def box12133_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram35_left.bind (run row12133Orientation.signs 32 0xb062b042b4324231b24032402130b4203210b498b243b043b062b2a1ba818431423142a021a0a84032404310a2104210ba856084b1834381a08140818671a84180418731))).map Grid.toRows)
private def box12133_11_gram36_run0 : Option (Grid 12) := box12133_11_gram36_run0Rows.map Grid.ofRows
private theorem box12133_11_gram36_run0_eq : (box12133_11_gram35_left.bind (run row12133Orientation.signs 32 0xb062b042b4324231b24032402130b4203210b498b243b043b062b2a1ba818431423142a021a0a84032404310a2104210ba856084b1834381a08140818671a84180418731)) = box12133_11_gram36_run0 := by decide +kernel

private def box12133_11_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram36_run0.bind (run row12133Orientation.signs 2 0xb062b042))).map Grid.toRows)
private def box12133_11_gram36_run32 : Option (Grid 12) := box12133_11_gram36_run32Rows.map Grid.ofRows
private theorem box12133_11_gram36_run32_eq : (box12133_11_gram36_run0.bind (run row12133Orientation.signs 2 0xb062b042)) = box12133_11_gram36_run32 := by decide +kernel

private theorem box12133_11_gram36_run : box12133_11_gram35_left.bind (run row12133Orientation.signs 34 0xb062b042b4324231b24032402130b4203210b498b243b043b062b2a1ba818431423142a021a0a84032404310a2104210ba856084b1834381a08140818671a84180418731) = box12133_11_gram36_run32 :=
  run_from_eq row12133Orientation.signs 32 2 0xb062b042b4324231b24032402130b4203210b498b243b043b062b2a1ba818431423142a021a0a84032404310a2104210ba856084b1834381a08140818671a84180418731 box12133_11_gram36_run0_eq (box12133_11_gram36_run32_eq)

def box12133_11_gram36 : Tree 12 := .close 34 0xb062b042b4324231b24032402130b4203210b498b243b043b062b2a1ba818431423142a021a0a84032404310a2104210ba856084b1834381a08140818671a84180418731
private theorem box12133_11_gram36_checked : box12133_11_gram36.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram35_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram36_run (by decide +kernel)

private def box12133_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram35_right.bind (run row12133Orientation.signs 28 0x324042106084b2432130642060848671324064206120421042a021a02130ba81a0419041324043104210b198918443814081a84187318031))).map Grid.toRows)
private def box12133_11_gram37_run0 : Option (Grid 12) := box12133_11_gram37_run0Rows.map Grid.ofRows
private theorem box12133_11_gram37_run0_eq : (box12133_11_gram35_right.bind (run row12133Orientation.signs 28 0x324042106084b2432130642060848671324064206120421042a021a02130ba81a0419041324043104210b198918443814081a84187318031)) = box12133_11_gram37_run0 := by decide +kernel

private theorem box12133_11_gram37_run : box12133_11_gram35_right.bind (run row12133Orientation.signs 28 0x324042106084b2432130642060848671324064206120421042a021a02130ba81a0419041324043104210b198918443814081a84187318031) = box12133_11_gram37_run0 :=
  box12133_11_gram37_run0_eq

private def box12133_11_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram37_run0 0 0 4 8 (44501469980220) false).map Grid.toRows)
private def box12133_11_gram37_left : Option (Grid 12) := box12133_11_gram37_leftRows.map Grid.ofRows
private theorem box12133_11_gram37_left_eq : splitChild? row12133Orientation.signs box12133_11_gram37_run0 0 0 4 8 (44501469980220) false = box12133_11_gram37_left := by decide +kernel

private def box12133_11_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram37_run0 0 0 4 8 (44501469980220) true).map Grid.toRows)
private def box12133_11_gram37_right : Option (Grid 12) := box12133_11_gram37_rightRows.map Grid.ofRows
private theorem box12133_11_gram37_right_eq : splitChild? row12133Orientation.signs box12133_11_gram37_run0 0 0 4 8 (44501469980220) true = box12133_11_gram37_right := by decide +kernel

private def box12133_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram37_left.bind (run row12133Orientation.signs 24 0xb42042b88295b084b062b2a192a14231ba40a940213092b8b498b19882a5ba85a285918490846084b062a841a8408240))).map Grid.toRows)
private def box12133_11_gram38_run0 : Option (Grid 12) := box12133_11_gram38_run0Rows.map Grid.ofRows
private theorem box12133_11_gram38_run0_eq : (box12133_11_gram37_left.bind (run row12133Orientation.signs 24 0xb42042b88295b084b062b2a192a14231ba40a940213092b8b498b19882a5ba85a285918490846084b062a841a8408240)) = box12133_11_gram38_run0 := by decide +kernel

private theorem box12133_11_gram38_run : box12133_11_gram37_left.bind (run row12133Orientation.signs 24 0xb42042b88295b084b062b2a192a14231ba40a940213092b8b498b19882a5ba85a285918490846084b062a841a8408240) = box12133_11_gram38_run0 :=
  box12133_11_gram38_run0_eq

def box12133_11_gram38 : Tree 12 := .close 24 0xb42042b88295b084b062b2a192a14231ba40a940213092b8b498b19882a5ba85a285918490846084b062a841a8408240
private theorem box12133_11_gram38_checked : box12133_11_gram38.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram37_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram38_run (by decide +kernel)

private def box12133_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram37_right.bind (run row12133Orientation.signs 19 0xba2121b0ba40b2404210b498b198b098ba85a285918490848043b06243814081a84182402130))).map Grid.toRows)
private def box12133_11_gram39_run0 : Option (Grid 12) := box12133_11_gram39_run0Rows.map Grid.ofRows
private theorem box12133_11_gram39_run0_eq : (box12133_11_gram37_right.bind (run row12133Orientation.signs 19 0xba2121b0ba40b2404210b498b198b098ba85a285918490848043b06243814081a84182402130)) = box12133_11_gram39_run0 := by decide +kernel

private theorem box12133_11_gram39_run : box12133_11_gram37_right.bind (run row12133Orientation.signs 19 0xba2121b0ba40b2404210b498b198b098ba85a285918490848043b06243814081a84182402130) = box12133_11_gram39_run0 :=
  box12133_11_gram39_run0_eq

def box12133_11_gram39 : Tree 12 := .close 19 0xba2121b0ba40b2404210b498b198b098ba85a285918490848043b06243814081a84182402130
private theorem box12133_11_gram39_checked : box12133_11_gram39.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram37_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram39_run (by decide +kernel)

def box12133_11_gram37 : Tree 12 := .split 28 0x324042106084b2432130642060848671324064206120421042a021a02130ba81a0419041324043104210b198918443814081a84187318031 4 8 (44501469980220) box12133_11_gram38 box12133_11_gram39
private theorem box12133_11_gram37_checked : box12133_11_gram37.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram35_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram37_run box12133_11_gram37_left_eq box12133_11_gram37_right_eq box12133_11_gram38_checked box12133_11_gram39_checked

def box12133_11_gram35 : Tree 12 := .split 2 0x42a0a041 1 8 (51948717060130) box12133_11_gram36 box12133_11_gram37
private theorem box12133_11_gram35_checked : box12133_11_gram35.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram31_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram35_run box12133_11_gram35_left_eq box12133_11_gram35_right_eq box12133_11_gram36_checked box12133_11_gram37_checked

def box12133_11_gram31 : Tree 12 := .split 6 0xb58064a7b0844310b4984081 1 10 (94017899261326) box12133_11_gram32 box12133_11_gram35
private theorem box12133_11_gram31_checked : box12133_11_gram31.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram30_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram31_run box12133_11_gram31_left_eq box12133_11_gram31_right_eq box12133_11_gram32_checked box12133_11_gram35_checked

private def box12133_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram30_right.bind (run row12133Orientation.signs 32 0xb062b2404210b076b08460848671b271804187317031648787b471b361b3b24374b1b731403142a04310421064b9b498b198918474834381a0814081a8418041))).map Grid.toRows)
private def box12133_11_gram40_run0 : Option (Grid 12) := box12133_11_gram40_run0Rows.map Grid.ofRows
private theorem box12133_11_gram40_run0_eq : (box12133_11_gram30_right.bind (run row12133Orientation.signs 32 0xb062b2404210b076b08460848671b271804187317031648787b471b361b3b24374b1b731403142a04310421064b9b498b198918474834381a0814081a8418041)) = box12133_11_gram40_run0 := by decide +kernel

private theorem box12133_11_gram40_run : box12133_11_gram30_right.bind (run row12133Orientation.signs 32 0xb062b2404210b076b08460848671b271804187317031648787b471b361b3b24374b1b731403142a04310421064b9b498b198918474834381a0814081a8418041) = box12133_11_gram40_run0 :=
  box12133_11_gram40_run0_eq

def box12133_11_gram40 : Tree 12 := .close 32 0xb062b2404210b076b08460848671b271804187317031648787b471b361b3b24374b1b731403142a04310421064b9b498b198918474834381a0814081a8418041
private theorem box12133_11_gram40_checked : box12133_11_gram40.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram30_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram40_run (by decide +kernel)

def box12133_11_gram30 : Tree 12 := .split 7 0x96b88671a0416183807370818731 4 8 (63506969555342) box12133_11_gram31 box12133_11_gram40
theorem box12133_11_gram30_checked : box12133_11_gram30.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram29_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram30_run box12133_11_gram30_left_eq box12133_11_gram30_right_eq box12133_11_gram31_checked box12133_11_gram40_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
