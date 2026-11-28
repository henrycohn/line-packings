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
private def box12133_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram3_left.bind (run row12133Orientation.signs 1 0xa041))).map Grid.toRows)
private def box12133_15_gram4_run0 : Option (Grid 12) := box12133_15_gram4_run0Rows.map Grid.ofRows
private theorem box12133_15_gram4_run0_eq : (box12133_15_gram3_left.bind (run row12133Orientation.signs 1 0xa041)) = box12133_15_gram4_run0 := by decide +kernel

private theorem box12133_15_gram4_run : box12133_15_gram3_left.bind (run row12133Orientation.signs 1 0xa041) = box12133_15_gram4_run0 :=
  box12133_15_gram4_run0_eq

private def box12133_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram4_run0 0 0 1 8 (77740127095028) false).map Grid.toRows)
private def box12133_15_gram4_left : Option (Grid 12) := box12133_15_gram4_leftRows.map Grid.ofRows
private theorem box12133_15_gram4_left_eq : splitChild? row12133Orientation.signs box12133_15_gram4_run0 0 0 1 8 (77740127095028) false = box12133_15_gram4_left := by decide +kernel

private def box12133_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram4_run0 0 0 1 8 (77740127095028) true).map Grid.toRows)
private def box12133_15_gram4_right : Option (Grid 12) := box12133_15_gram4_rightRows.map Grid.ofRows
private theorem box12133_15_gram4_right_eq : splitChild? row12133Orientation.signs box12133_15_gram4_run0 0 0 1 8 (77740127095028) true = box12133_15_gram4_right := by decide +kernel

private def box12133_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram4_left.bind (run row12133Orientation.signs 6 0xa8508073a0817081a8418731))).map Grid.toRows)
private def box12133_15_gram5_run0 : Option (Grid 12) := box12133_15_gram5_run0Rows.map Grid.ofRows
private theorem box12133_15_gram5_run0_eq : (box12133_15_gram4_left.bind (run row12133Orientation.signs 6 0xa8508073a0817081a8418731)) = box12133_15_gram5_run0 := by decide +kernel

private theorem box12133_15_gram5_run : box12133_15_gram4_left.bind (run row12133Orientation.signs 6 0xa8508073a0817081a8418731) = box12133_15_gram5_run0 :=
  box12133_15_gram5_run0_eq

private def box12133_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram5_run0 0 0 4 8 (67289080423830) false).map Grid.toRows)
private def box12133_15_gram5_left : Option (Grid 12) := box12133_15_gram5_leftRows.map Grid.ofRows
private theorem box12133_15_gram5_left_eq : splitChild? row12133Orientation.signs box12133_15_gram5_run0 0 0 4 8 (67289080423830) false = box12133_15_gram5_left := by decide +kernel

private def box12133_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram5_run0 0 0 4 8 (67289080423830) true).map Grid.toRows)
private def box12133_15_gram5_right : Option (Grid 12) := box12133_15_gram5_rightRows.map Grid.ofRows
private theorem box12133_15_gram5_right_eq : splitChild? row12133Orientation.signs box12133_15_gram5_run0 0 0 4 8 (67289080423830) true = box12133_15_gram5_right := by decide +kernel

private def box12133_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram5_left.bind (run row12133Orientation.signs 12 0x324042a0a042421021303240a210421042a14310b4984081))).map Grid.toRows)
private def box12133_15_gram6_run0 : Option (Grid 12) := box12133_15_gram6_run0Rows.map Grid.ofRows
private theorem box12133_15_gram6_run0_eq : (box12133_15_gram5_left.bind (run row12133Orientation.signs 12 0x324042a0a042421021303240a210421042a14310b4984081)) = box12133_15_gram6_run0 := by decide +kernel

private theorem box12133_15_gram6_run : box12133_15_gram5_left.bind (run row12133Orientation.signs 12 0x324042a0a042421021303240a210421042a14310b4984081) = box12133_15_gram6_run0 :=
  box12133_15_gram6_run0_eq

private def box12133_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram6_run0 0 0 1 10 (52354182665581) false).map Grid.toRows)
private def box12133_15_gram6_left : Option (Grid 12) := box12133_15_gram6_leftRows.map Grid.ofRows
private theorem box12133_15_gram6_left_eq : splitChild? row12133Orientation.signs box12133_15_gram6_run0 0 0 1 10 (52354182665581) false = box12133_15_gram6_left := by decide +kernel

private def box12133_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram6_run0 0 0 1 10 (52354182665581) true).map Grid.toRows)
private def box12133_15_gram6_right : Option (Grid 12) := box12133_15_gram6_rightRows.map Grid.ofRows
private theorem box12133_15_gram6_right_eq : splitChild? row12133Orientation.signs box12133_15_gram6_run0 0 0 1 10 (52354182665581) true = box12133_15_gram6_right := by decide +kernel

private def box12133_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram6_left.bind (run row12133Orientation.signs 5 0x81a7a87387a1a841a320))).map Grid.toRows)
private def box12133_15_gram7_run0 : Option (Grid 12) := box12133_15_gram7_run0Rows.map Grid.ofRows
private theorem box12133_15_gram7_run0_eq : (box12133_15_gram6_left.bind (run row12133Orientation.signs 5 0x81a7a87387a1a841a320)) = box12133_15_gram7_run0 := by decide +kernel

private theorem box12133_15_gram7_run : box12133_15_gram6_left.bind (run row12133Orientation.signs 5 0x81a7a87387a1a841a320) = box12133_15_gram7_run0 :=
  box12133_15_gram7_run0_eq

def box12133_15_gram7 : Tree 12 := .close 5 0x81a7a87387a1a841a320
private theorem box12133_15_gram7_checked : box12133_15_gram7.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram6_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram7_run (by decide +kernel)

private def box12133_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram6_right.bind (run row12133Orientation.signs 21 0x82a132402130a21042103240213042103240213042103240213042103240213042a021a0a081a841a041))).map Grid.toRows)
private def box12133_15_gram8_run0 : Option (Grid 12) := box12133_15_gram8_run0Rows.map Grid.ofRows
private theorem box12133_15_gram8_run0_eq : (box12133_15_gram6_right.bind (run row12133Orientation.signs 21 0x82a132402130a21042103240213042103240213042103240213042103240213042a021a0a081a841a041)) = box12133_15_gram8_run0 := by decide +kernel

private theorem box12133_15_gram8_run : box12133_15_gram6_right.bind (run row12133Orientation.signs 21 0x82a132402130a21042103240213042103240213042103240213042103240213042a021a0a081a841a041) = box12133_15_gram8_run0 :=
  box12133_15_gram8_run0_eq

private def box12133_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram8_run0 0 0 1 8 (55747005335960) false).map Grid.toRows)
private def box12133_15_gram8_left : Option (Grid 12) := box12133_15_gram8_leftRows.map Grid.ofRows
private theorem box12133_15_gram8_left_eq : splitChild? row12133Orientation.signs box12133_15_gram8_run0 0 0 1 8 (55747005335960) false = box12133_15_gram8_left := by decide +kernel

private def box12133_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram8_run0 0 0 1 8 (55747005335960) true).map Grid.toRows)
private def box12133_15_gram8_right : Option (Grid 12) := box12133_15_gram8_rightRows.map Grid.ofRows
private theorem box12133_15_gram8_right_eq : splitChild? row12133Orientation.signs box12133_15_gram8_run0 0 0 1 8 (55747005335960) true = box12133_15_gram8_right := by decide +kernel

private def box12133_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram8_left.bind (run row12133Orientation.signs 8 0xa281a871a8418731a8212130a2108210))).map Grid.toRows)
private def box12133_15_gram9_run0 : Option (Grid 12) := box12133_15_gram9_run0Rows.map Grid.ofRows
private theorem box12133_15_gram9_run0_eq : (box12133_15_gram8_left.bind (run row12133Orientation.signs 8 0xa281a871a8418731a8212130a2108210)) = box12133_15_gram9_run0 := by decide +kernel

private theorem box12133_15_gram9_run : box12133_15_gram8_left.bind (run row12133Orientation.signs 8 0xa281a871a8418731a8212130a2108210) = box12133_15_gram9_run0 :=
  box12133_15_gram9_run0_eq

def box12133_15_gram9 : Tree 12 := .close 8 0xa281a871a8418731a8212130a2108210
private theorem box12133_15_gram9_checked : box12133_15_gram9.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram9_run (by decide +kernel)

private def box12133_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram8_right.bind (run row12133Orientation.signs 8 0x432042b3b43232404310421043814081))).map Grid.toRows)
private def box12133_15_gram10_run0 : Option (Grid 12) := box12133_15_gram10_run0Rows.map Grid.ofRows
private theorem box12133_15_gram10_run0_eq : (box12133_15_gram8_right.bind (run row12133Orientation.signs 8 0x432042b3b43232404310421043814081)) = box12133_15_gram10_run0 := by decide +kernel

private theorem box12133_15_gram10_run : box12133_15_gram8_right.bind (run row12133Orientation.signs 8 0x432042b3b43232404310421043814081) = box12133_15_gram10_run0 :=
  box12133_15_gram10_run0_eq

def box12133_15_gram10 : Tree 12 := .close 8 0x432042b3b43232404310421043814081
private theorem box12133_15_gram10_checked : box12133_15_gram10.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram8_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram10_run (by decide +kernel)

def box12133_15_gram8 : Tree 12 := .split 21 0x82a132402130a21042103240213042103240213042103240213042103240213042a021a0a081a841a041 1 8 (55747005335960) box12133_15_gram9 box12133_15_gram10
private theorem box12133_15_gram8_checked : box12133_15_gram8.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram8_run box12133_15_gram8_left_eq box12133_15_gram8_right_eq box12133_15_gram9_checked box12133_15_gram10_checked

def box12133_15_gram6 : Tree 12 := .split 12 0x324042a0a042421021303240a210421042a14310b4984081 1 10 (52354182665581) box12133_15_gram7 box12133_15_gram8
private theorem box12133_15_gram6_checked : box12133_15_gram6.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram5_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram6_run box12133_15_gram6_left_eq box12133_15_gram6_right_eq box12133_15_gram7_checked box12133_15_gram8_checked

private def box12133_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram5_right.bind (run row12133Orientation.signs 14 0xb72121a0725075a850a8b198a0859184b78387a1a081a871a8418041))).map Grid.toRows)
private def box12133_15_gram11_run0 : Option (Grid 12) := box12133_15_gram11_run0Rows.map Grid.ofRows
private theorem box12133_15_gram11_run0_eq : (box12133_15_gram5_right.bind (run row12133Orientation.signs 14 0xb72121a0725075a850a8b198a0859184b78387a1a081a871a8418041)) = box12133_15_gram11_run0 := by decide +kernel

private theorem box12133_15_gram11_run : box12133_15_gram5_right.bind (run row12133Orientation.signs 14 0xb72121a0725075a850a8b198a0859184b78387a1a081a871a8418041) = box12133_15_gram11_run0 :=
  box12133_15_gram11_run0_eq

def box12133_15_gram11 : Tree 12 := .close 14 0xb72121a0725075a850a8b198a0859184b78387a1a081a871a8418041
private theorem box12133_15_gram11_checked : box12133_15_gram11.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram5_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram11_run (by decide +kernel)

def box12133_15_gram5 : Tree 12 := .split 6 0xa8508073a0817081a8418731 4 8 (67289080423830) box12133_15_gram6 box12133_15_gram11
private theorem box12133_15_gram5_checked : box12133_15_gram5.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram5_run box12133_15_gram5_left_eq box12133_15_gram5_right_eq box12133_15_gram6_checked box12133_15_gram11_checked

private def box12133_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram4_right.bind (run row12133Orientation.signs 1 0x4081))).map Grid.toRows)
private def box12133_15_gram12_run0 : Option (Grid 12) := box12133_15_gram12_run0Rows.map Grid.ofRows
private theorem box12133_15_gram12_run0_eq : (box12133_15_gram4_right.bind (run row12133Orientation.signs 1 0x4081)) = box12133_15_gram12_run0 := by decide +kernel

private theorem box12133_15_gram12_run : box12133_15_gram4_right.bind (run row12133Orientation.signs 1 0x4081) = box12133_15_gram12_run0 :=
  box12133_15_gram12_run0_eq

private def box12133_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram12_run0 0 0 4 8 (67289080423830) false).map Grid.toRows)
private def box12133_15_gram12_left : Option (Grid 12) := box12133_15_gram12_leftRows.map Grid.ofRows
private theorem box12133_15_gram12_left_eq : splitChild? row12133Orientation.signs box12133_15_gram12_run0 0 0 4 8 (67289080423830) false = box12133_15_gram12_left := by decide +kernel

private def box12133_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram12_run0 0 0 4 8 (67289080423830) true).map Grid.toRows)
private def box12133_15_gram12_right : Option (Grid 12) := box12133_15_gram12_rightRows.map Grid.ofRows
private theorem box12133_15_gram12_right_eq : splitChild? row12133Orientation.signs box12133_15_gram12_run0 0 0 4 8 (67289080423830) true = box12133_15_gram12_right := by decide +kernel

private def box12133_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram12_left.bind (run row12133Orientation.signs 2 0xb4984381))).map Grid.toRows)
private def box12133_15_gram13_run0 : Option (Grid 12) := box12133_15_gram13_run0Rows.map Grid.ofRows
private theorem box12133_15_gram13_run0_eq : (box12133_15_gram12_left.bind (run row12133Orientation.signs 2 0xb4984381)) = box12133_15_gram13_run0 := by decide +kernel

private theorem box12133_15_gram13_run : box12133_15_gram12_left.bind (run row12133Orientation.signs 2 0xb4984381) = box12133_15_gram13_run0 :=
  box12133_15_gram13_run0_eq

private def box12133_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram13_run0 0 0 1 10 (52354182665581) false).map Grid.toRows)
private def box12133_15_gram13_left : Option (Grid 12) := box12133_15_gram13_leftRows.map Grid.ofRows
private theorem box12133_15_gram13_left_eq : splitChild? row12133Orientation.signs box12133_15_gram13_run0 0 0 1 10 (52354182665581) false = box12133_15_gram13_left := by decide +kernel

private def box12133_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram13_run0 0 0 1 10 (52354182665581) true).map Grid.toRows)
private def box12133_15_gram13_right : Option (Grid 12) := box12133_15_gram13_rightRows.map Grid.ofRows
private theorem box12133_15_gram13_right_eq : splitChild? row12133Orientation.signs box12133_15_gram13_run0 0 0 1 10 (52354182665581) true = box12133_15_gram13_right := by decide +kernel

private def box12133_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram13_left.bind (run row12133Orientation.signs 8 0x3240421021303240421042a1a850a041))).map Grid.toRows)
private def box12133_15_gram14_run0 : Option (Grid 12) := box12133_15_gram14_run0Rows.map Grid.ofRows
private theorem box12133_15_gram14_run0_eq : (box12133_15_gram13_left.bind (run row12133Orientation.signs 8 0x3240421021303240421042a1a850a041)) = box12133_15_gram14_run0 := by decide +kernel

private theorem box12133_15_gram14_run : box12133_15_gram13_left.bind (run row12133Orientation.signs 8 0x3240421021303240421042a1a850a041) = box12133_15_gram14_run0 :=
  box12133_15_gram14_run0_eq

private def box12133_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram14_run0 0 0 1 8 (99733248854096) false).map Grid.toRows)
private def box12133_15_gram14_left : Option (Grid 12) := box12133_15_gram14_leftRows.map Grid.ofRows
private theorem box12133_15_gram14_left_eq : splitChild? row12133Orientation.signs box12133_15_gram14_run0 0 0 1 8 (99733248854096) false = box12133_15_gram14_left := by decide +kernel

private def box12133_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram14_run0 0 0 1 8 (99733248854096) true).map Grid.toRows)
private def box12133_15_gram14_right : Option (Grid 12) := box12133_15_gram14_rightRows.map Grid.ofRows
private theorem box12133_15_gram14_right_eq : splitChild? row12133Orientation.signs box12133_15_gram14_run0 0 0 1 8 (99733248854096) true = box12133_15_gram14_right := by decide +kernel

private def box12133_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram14_left.bind (run row12133Orientation.signs 7 0x81a77183a87387a1a381a8418731))).map Grid.toRows)
private def box12133_15_gram15_run0 : Option (Grid 12) := box12133_15_gram15_run0Rows.map Grid.ofRows
private theorem box12133_15_gram15_run0_eq : (box12133_15_gram14_left.bind (run row12133Orientation.signs 7 0x81a77183a87387a1a381a8418731)) = box12133_15_gram15_run0 := by decide +kernel

private theorem box12133_15_gram15_run : box12133_15_gram14_left.bind (run row12133Orientation.signs 7 0x81a77183a87387a1a381a8418731) = box12133_15_gram15_run0 :=
  box12133_15_gram15_run0_eq

def box12133_15_gram15 : Tree 12 := .close 7 0x81a77183a87387a1a381a8418731
private theorem box12133_15_gram15_checked : box12133_15_gram15.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram14_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram15_run (by decide +kernel)

private def box12133_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram14_right.bind (run row12133Orientation.signs 32 0x21b0b12021b3b062b231b180b398b198b098b06291809340b240421090b8b098b0629381908191802140213090b842b3b243b0626032b48032404210b243b0626032213032404210b243213032404210213042b39041324042109184b084908442a14381408180312130))).map Grid.toRows)
private def box12133_15_gram16_run0 : Option (Grid 12) := box12133_15_gram16_run0Rows.map Grid.ofRows
private theorem box12133_15_gram16_run0_eq : (box12133_15_gram14_right.bind (run row12133Orientation.signs 32 0x21b0b12021b3b062b231b180b398b198b098b06291809340b240421090b8b098b0629381908191802140213090b842b3b243b0626032b48032404210b243b0626032213032404210b243213032404210213042b39041324042109184b084908442a14381408180312130)) = box12133_15_gram16_run0 := by decide +kernel

private def box12133_15_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram16_run0.bind (run row12133Orientation.signs 21 0x21b0b12021b3b062b231b180b398b198b098b06291809340b240421090b8b098b0629381908191802140))).map Grid.toRows)
private def box12133_15_gram16_run32 : Option (Grid 12) := box12133_15_gram16_run32Rows.map Grid.ofRows
private theorem box12133_15_gram16_run32_eq : (box12133_15_gram16_run0.bind (run row12133Orientation.signs 21 0x21b0b12021b3b062b231b180b398b198b098b06291809340b240421090b8b098b0629381908191802140)) = box12133_15_gram16_run32 := by decide +kernel

private theorem box12133_15_gram16_run : box12133_15_gram14_right.bind (run row12133Orientation.signs 53 0x21b0b12021b3b062b231b180b398b198b098b06291809340b240421090b8b098b0629381908191802140213090b842b3b243b0626032b48032404210b243b0626032213032404210b243213032404210213042b39041324042109184b084908442a14381408180312130) = box12133_15_gram16_run32 :=
  run_from_eq row12133Orientation.signs 32 21 0x21b0b12021b3b062b231b180b398b198b098b06291809340b240421090b8b098b0629381908191802140213090b842b3b243b0626032b48032404210b243b0626032213032404210b243213032404210213042b39041324042109184b084908442a14381408180312130 box12133_15_gram16_run0_eq (box12133_15_gram16_run32_eq)

def box12133_15_gram16 : Tree 12 := .close 53 0x21b0b12021b3b062b231b180b398b198b098b06291809340b240421090b8b098b0629381908191802140213090b842b3b243b0626032b48032404210b243b0626032213032404210b243213032404210213042b39041324042109184b084908442a14381408180312130
private theorem box12133_15_gram16_checked : box12133_15_gram16.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram14_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram16_run (by decide +kernel)

def box12133_15_gram14 : Tree 12 := .split 8 0x3240421021303240421042a1a850a041 1 8 (99733248854096) box12133_15_gram15 box12133_15_gram16
private theorem box12133_15_gram14_checked : box12133_15_gram14.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram13_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram14_run box12133_15_gram14_left_eq box12133_15_gram14_right_eq box12133_15_gram15_checked box12133_15_gram16_checked

private theorem box12133_15_gram17_run : box12133_15_gram13_right.bind (run row12133Orientation.signs 0 0x0) = box12133_15_gram13_right :=
  run_from_zero row12133Orientation.signs 0 box12133_15_gram13_right

private def box12133_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram13_right 0 0 1 8 (99733248854096) false).map Grid.toRows)
private def box12133_15_gram17_left : Option (Grid 12) := box12133_15_gram17_leftRows.map Grid.ofRows
private theorem box12133_15_gram17_left_eq : splitChild? row12133Orientation.signs box12133_15_gram13_right 0 0 1 8 (99733248854096) false = box12133_15_gram17_left := by decide +kernel

private def box12133_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram13_right 0 0 1 8 (99733248854096) true).map Grid.toRows)
private def box12133_15_gram17_right : Option (Grid 12) := box12133_15_gram17_rightRows.map Grid.ofRows
private theorem box12133_15_gram17_right_eq : splitChild? row12133Orientation.signs box12133_15_gram13_right 0 0 1 8 (99733248854096) true = box12133_15_gram17_right := by decide +kernel

private def box12133_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram17_left.bind (run row12133Orientation.signs 16 0x3240421021303240421042a121303240421021303240421042a1438140818031))).map Grid.toRows)
private def box12133_15_gram18_run0 : Option (Grid 12) := box12133_15_gram18_run0Rows.map Grid.ofRows
private theorem box12133_15_gram18_run0_eq : (box12133_15_gram17_left.bind (run row12133Orientation.signs 16 0x3240421021303240421042a121303240421021303240421042a1438140818031)) = box12133_15_gram18_run0 := by decide +kernel

private theorem box12133_15_gram18_run : box12133_15_gram17_left.bind (run row12133Orientation.signs 16 0x3240421021303240421042a121303240421021303240421042a1438140818031) = box12133_15_gram18_run0 :=
  box12133_15_gram18_run0_eq

private def box12133_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram18_run0 0 0 4 8 (48582726188716) false).map Grid.toRows)
private def box12133_15_gram18_left : Option (Grid 12) := box12133_15_gram18_leftRows.map Grid.ofRows
private theorem box12133_15_gram18_left_eq : splitChild? row12133Orientation.signs box12133_15_gram18_run0 0 0 4 8 (48582726188716) false = box12133_15_gram18_left := by decide +kernel

private def box12133_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram18_run0 0 0 4 8 (48582726188716) true).map Grid.toRows)
private def box12133_15_gram18_right : Option (Grid 12) := box12133_15_gram18_rightRows.map Grid.ofRows
private theorem box12133_15_gram18_right_eq : splitChild? row12133Orientation.signs box12133_15_gram18_run0 0 0 4 8 (48582726188716) true = box12133_15_gram18_right := by decide +kernel

private def box12133_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram18_left.bind (run row12133Orientation.signs 32 0x21b0b24021402130b12042103210b1842184b08442b3b243b062b4326032b24082403240213042b8b084b243b0626032824032404210b498b198b24342a143812130))).map Grid.toRows)
private def box12133_15_gram19_run0 : Option (Grid 12) := box12133_15_gram19_run0Rows.map Grid.ofRows
private theorem box12133_15_gram19_run0_eq : (box12133_15_gram18_left.bind (run row12133Orientation.signs 32 0x21b0b24021402130b12042103210b1842184b08442b3b243b062b4326032b24082403240213042b8b084b243b0626032824032404210b498b198b24342a143812130)) = box12133_15_gram19_run0 := by decide +kernel

private def box12133_15_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram19_run0.bind (run row12133Orientation.signs 1 0x21b0))).map Grid.toRows)
private def box12133_15_gram19_run32 : Option (Grid 12) := box12133_15_gram19_run32Rows.map Grid.ofRows
private theorem box12133_15_gram19_run32_eq : (box12133_15_gram19_run0.bind (run row12133Orientation.signs 1 0x21b0)) = box12133_15_gram19_run32 := by decide +kernel

private theorem box12133_15_gram19_run : box12133_15_gram18_left.bind (run row12133Orientation.signs 33 0x21b0b24021402130b12042103210b1842184b08442b3b243b062b4326032b24082403240213042b8b084b243b0626032824032404210b498b198b24342a143812130) = box12133_15_gram19_run32 :=
  run_from_eq row12133Orientation.signs 32 1 0x21b0b24021402130b12042103210b1842184b08442b3b243b062b4326032b24082403240213042b8b084b243b0626032824032404210b498b198b24342a143812130 box12133_15_gram19_run0_eq (box12133_15_gram19_run32_eq)

def box12133_15_gram19 : Tree 12 := .close 33 0x21b0b24021402130b12042103210b1842184b08442b3b243b062b4326032b24082403240213042b8b084b243b0626032824032404210b498b198b24342a143812130
private theorem box12133_15_gram19_checked : box12133_15_gram19.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram18_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram19_run (by decide +kernel)

private def box12133_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram18_right.bind (run row12133Orientation.signs 13 0x42b8b276b24372b1b731824032404210b498b1989184b2434081))).map Grid.toRows)
private def box12133_15_gram20_run0 : Option (Grid 12) := box12133_15_gram20_run0Rows.map Grid.ofRows
private theorem box12133_15_gram20_run0_eq : (box12133_15_gram18_right.bind (run row12133Orientation.signs 13 0x42b8b276b24372b1b731824032404210b498b1989184b2434081)) = box12133_15_gram20_run0 := by decide +kernel

private theorem box12133_15_gram20_run : box12133_15_gram18_right.bind (run row12133Orientation.signs 13 0x42b8b276b24372b1b731824032404210b498b1989184b2434081) = box12133_15_gram20_run0 :=
  box12133_15_gram20_run0_eq

def box12133_15_gram20 : Tree 12 := .close 13 0x42b8b276b24372b1b731824032404210b498b1989184b2434081
private theorem box12133_15_gram20_checked : box12133_15_gram20.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram20_run (by decide +kernel)

def box12133_15_gram18 : Tree 12 := .split 16 0x3240421021303240421042a121303240421021303240421042a1438140818031 4 8 (48582726188716) box12133_15_gram19 box12133_15_gram20
private theorem box12133_15_gram18_checked : box12133_15_gram18.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram17_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram18_run box12133_15_gram18_left_eq box12133_15_gram18_right_eq box12133_15_gram19_checked box12133_15_gram20_checked

private def box12133_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram17_right.bind (run row12133Orientation.signs 6 0x3240421042a1438140818031))).map Grid.toRows)
private def box12133_15_gram21_run0 : Option (Grid 12) := box12133_15_gram21_run0Rows.map Grid.ofRows
private theorem box12133_15_gram21_run0_eq : (box12133_15_gram17_right.bind (run row12133Orientation.signs 6 0x3240421042a1438140818031)) = box12133_15_gram21_run0 := by decide +kernel

private theorem box12133_15_gram21_run : box12133_15_gram17_right.bind (run row12133Orientation.signs 6 0x3240421042a1438140818031) = box12133_15_gram21_run0 :=
  box12133_15_gram21_run0_eq

private def box12133_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram21_run0 0 0 4 8 (48582726188716) false).map Grid.toRows)
private def box12133_15_gram21_left : Option (Grid 12) := box12133_15_gram21_leftRows.map Grid.ofRows
private theorem box12133_15_gram21_left_eq : splitChild? row12133Orientation.signs box12133_15_gram21_run0 0 0 4 8 (48582726188716) false = box12133_15_gram21_left := by decide +kernel

private def box12133_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram21_run0 0 0 4 8 (48582726188716) true).map Grid.toRows)
private def box12133_15_gram21_right : Option (Grid 12) := box12133_15_gram21_rightRows.map Grid.ofRows
private theorem box12133_15_gram21_right_eq : splitChild? row12133Orientation.signs box12133_15_gram21_run0 0 0 4 8 (48582726188716) true = box12133_15_gram21_right := by decide +kernel

private def box12133_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram21_left.bind (run row12133Orientation.signs 15 0x3240421042a1b5802130b0989081b7319031b498b1989384918490844381))).map Grid.toRows)
private def box12133_15_gram22_run0 : Option (Grid 12) := box12133_15_gram22_run0Rows.map Grid.ofRows
private theorem box12133_15_gram22_run0_eq : (box12133_15_gram21_left.bind (run row12133Orientation.signs 15 0x3240421042a1b5802130b0989081b7319031b498b1989384918490844381)) = box12133_15_gram22_run0 := by decide +kernel

private theorem box12133_15_gram22_run : box12133_15_gram21_left.bind (run row12133Orientation.signs 15 0x3240421042a1b5802130b0989081b7319031b498b1989384918490844381) = box12133_15_gram22_run0 :=
  box12133_15_gram22_run0_eq

private def box12133_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram22_run0 0 0 1 10 (63593088021571) false).map Grid.toRows)
private def box12133_15_gram22_left : Option (Grid 12) := box12133_15_gram22_leftRows.map Grid.ofRows
private theorem box12133_15_gram22_left_eq : splitChild? row12133Orientation.signs box12133_15_gram22_run0 0 0 1 10 (63593088021571) false = box12133_15_gram22_left := by decide +kernel

private def box12133_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram22_run0 0 0 1 10 (63593088021571) true).map Grid.toRows)
private def box12133_15_gram22_right : Option (Grid 12) := box12133_15_gram22_rightRows.map Grid.ofRows
private theorem box12133_15_gram22_right_eq : splitChild? row12133Orientation.signs box12133_15_gram22_run0 0 0 1 10 (63593088021571) true = box12133_15_gram22_right := by decide +kernel

private def box12133_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram22_left.bind (run row12133Orientation.signs 32 0x21a772b6a28521b3a1b2a2b182b1b7a1b2a1ba71ba41b731b480b1808240214021304210a28542b3b1a2b0626032b2a182403240214021304210a28542b382403240213042b8b2438243ba71824032404210ba8542a1ba81a8412130))).map Grid.toRows)
private def box12133_15_gram23_run0 : Option (Grid 12) := box12133_15_gram23_run0Rows.map Grid.ofRows
private theorem box12133_15_gram23_run0_eq : (box12133_15_gram22_left.bind (run row12133Orientation.signs 32 0x21a772b6a28521b3a1b2a2b182b1b7a1b2a1ba71ba41b731b480b1808240214021304210a28542b3b1a2b0626032b2a182403240214021304210a28542b382403240213042b8b2438243ba71824032404210ba8542a1ba81a8412130)) = box12133_15_gram23_run0 := by decide +kernel

private def box12133_15_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram23_run0.bind (run row12133Orientation.signs 14 0x21a772b6a28521b3a1b2a2b182b1b7a1b2a1ba71ba41b731b480b180))).map Grid.toRows)
private def box12133_15_gram23_run32 : Option (Grid 12) := box12133_15_gram23_run32Rows.map Grid.ofRows
private theorem box12133_15_gram23_run32_eq : (box12133_15_gram23_run0.bind (run row12133Orientation.signs 14 0x21a772b6a28521b3a1b2a2b182b1b7a1b2a1ba71ba41b731b480b180)) = box12133_15_gram23_run32 := by decide +kernel

private theorem box12133_15_gram23_run : box12133_15_gram22_left.bind (run row12133Orientation.signs 46 0x21a772b6a28521b3a1b2a2b182b1b7a1b2a1ba71ba41b731b480b1808240214021304210a28542b3b1a2b0626032b2a182403240214021304210a28542b382403240213042b8b2438243ba71824032404210ba8542a1ba81a8412130) = box12133_15_gram23_run32 :=
  run_from_eq row12133Orientation.signs 32 14 0x21a772b6a28521b3a1b2a2b182b1b7a1b2a1ba71ba41b731b480b1808240214021304210a28542b3b1a2b0626032b2a182403240214021304210a28542b382403240213042b8b2438243ba71824032404210ba8542a1ba81a8412130 box12133_15_gram23_run0_eq (box12133_15_gram23_run32_eq)

def box12133_15_gram23 : Tree 12 := .close 46 0x21a772b6a28521b3a1b2a2b182b1b7a1b2a1ba71ba41b731b480b1808240214021304210a28542b3b1a2b0626032b2a182403240214021304210a28542b382403240213042b8b2438243ba71824032404210ba8542a1ba81a8412130
private theorem box12133_15_gram23_checked : box12133_15_gram23.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram22_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram23_run (by decide +kernel)

private def box12133_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram22_right.bind (run row12133Orientation.signs 32 0x21b0b2402130b120b09821a442b3b04242a1324021402130421090b8a28542b3b0626032b2a18240324021402130a28542b382403240421042b8b2a12130a2858243824032404210ba8542a1ba81a8412130))).map Grid.toRows)
private def box12133_15_gram24_run0 : Option (Grid 12) := box12133_15_gram24_run0Rows.map Grid.ofRows
private theorem box12133_15_gram24_run0_eq : (box12133_15_gram22_right.bind (run row12133Orientation.signs 32 0x21b0b2402130b120b09821a442b3b04242a1324021402130421090b8a28542b3b0626032b2a18240324021402130a28542b382403240421042b8b2a12130a2858243824032404210ba8542a1ba81a8412130)) = box12133_15_gram24_run0 := by decide +kernel

private def box12133_15_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram24_run0.bind (run row12133Orientation.signs 9 0x21b0b2402130b120b09821a442b3b04242a1))).map Grid.toRows)
private def box12133_15_gram24_run32 : Option (Grid 12) := box12133_15_gram24_run32Rows.map Grid.ofRows
private theorem box12133_15_gram24_run32_eq : (box12133_15_gram24_run0.bind (run row12133Orientation.signs 9 0x21b0b2402130b120b09821a442b3b04242a1)) = box12133_15_gram24_run32 := by decide +kernel

private theorem box12133_15_gram24_run : box12133_15_gram22_right.bind (run row12133Orientation.signs 41 0x21b0b2402130b120b09821a442b3b04242a1324021402130421090b8a28542b3b0626032b2a18240324021402130a28542b382403240421042b8b2a12130a2858243824032404210ba8542a1ba81a8412130) = box12133_15_gram24_run32 :=
  run_from_eq row12133Orientation.signs 32 9 0x21b0b2402130b120b09821a442b3b04242a1324021402130421090b8a28542b3b0626032b2a18240324021402130a28542b382403240421042b8b2a12130a2858243824032404210ba8542a1ba81a8412130 box12133_15_gram24_run0_eq (box12133_15_gram24_run32_eq)

def box12133_15_gram24 : Tree 12 := .close 41 0x21b0b2402130b120b09821a442b3b04242a1324021402130421090b8a28542b3b0626032b2a18240324021402130a28542b382403240421042b8b2a12130a2858243824032404210ba8542a1ba81a8412130
private theorem box12133_15_gram24_checked : box12133_15_gram24.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram22_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram24_run (by decide +kernel)

def box12133_15_gram22 : Tree 12 := .split 15 0x3240421042a1b5802130b0989081b7319031b498b1989384918490844381 1 10 (63593088021571) box12133_15_gram23 box12133_15_gram24
private theorem box12133_15_gram22_checked : box12133_15_gram22.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram21_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram22_run box12133_15_gram22_left_eq box12133_15_gram22_right_eq box12133_15_gram23_checked box12133_15_gram24_checked

private def box12133_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram21_right.bind (run row12133Orientation.signs 14 0xb0626032b240324042b8b084b243824032404210b49842a140812130))).map Grid.toRows)
private def box12133_15_gram25_run0 : Option (Grid 12) := box12133_15_gram25_run0Rows.map Grid.ofRows
private theorem box12133_15_gram25_run0_eq : (box12133_15_gram21_right.bind (run row12133Orientation.signs 14 0xb0626032b240324042b8b084b243824032404210b49842a140812130)) = box12133_15_gram25_run0 := by decide +kernel

private theorem box12133_15_gram25_run : box12133_15_gram21_right.bind (run row12133Orientation.signs 14 0xb0626032b240324042b8b084b243824032404210b49842a140812130) = box12133_15_gram25_run0 :=
  box12133_15_gram25_run0_eq

def box12133_15_gram25 : Tree 12 := .close 14 0xb0626032b240324042b8b084b243824032404210b49842a140812130
private theorem box12133_15_gram25_checked : box12133_15_gram25.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram21_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram25_run (by decide +kernel)

def box12133_15_gram21 : Tree 12 := .split 6 0x3240421042a1438140818031 4 8 (48582726188716) box12133_15_gram22 box12133_15_gram25
private theorem box12133_15_gram21_checked : box12133_15_gram21.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram17_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram21_run box12133_15_gram21_left_eq box12133_15_gram21_right_eq box12133_15_gram22_checked box12133_15_gram25_checked

def box12133_15_gram17 : Tree 12 := .split 0 0x0 1 8 (99733248854096) box12133_15_gram18 box12133_15_gram21
private theorem box12133_15_gram17_checked : box12133_15_gram17.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram13_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram17_run box12133_15_gram17_left_eq box12133_15_gram17_right_eq box12133_15_gram18_checked box12133_15_gram21_checked

def box12133_15_gram13 : Tree 12 := .split 2 0xb4984381 1 10 (52354182665581) box12133_15_gram14 box12133_15_gram17
private theorem box12133_15_gram13_checked : box12133_15_gram13.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram12_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram13_run box12133_15_gram13_left_eq box12133_15_gram13_right_eq box12133_15_gram14_checked box12133_15_gram17_checked

private def box12133_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram12_right.bind (run row12133Orientation.signs 10 0x8731ba8474b1b731a850b184a041b498b1984081))).map Grid.toRows)
private def box12133_15_gram26_run0 : Option (Grid 12) := box12133_15_gram26_run0Rows.map Grid.ofRows
private theorem box12133_15_gram26_run0_eq : (box12133_15_gram12_right.bind (run row12133Orientation.signs 10 0x8731ba8474b1b731a850b184a041b498b1984081)) = box12133_15_gram26_run0 := by decide +kernel

private theorem box12133_15_gram26_run : box12133_15_gram12_right.bind (run row12133Orientation.signs 10 0x8731ba8474b1b731a850b184a041b498b1984081) = box12133_15_gram26_run0 :=
  box12133_15_gram26_run0_eq

private def box12133_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram26_run0 0 0 1 10 (52354182665581) false).map Grid.toRows)
private def box12133_15_gram26_left : Option (Grid 12) := box12133_15_gram26_leftRows.map Grid.ofRows
private theorem box12133_15_gram26_left_eq : splitChild? row12133Orientation.signs box12133_15_gram26_run0 0 0 1 10 (52354182665581) false = box12133_15_gram26_left := by decide +kernel

private def box12133_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram26_run0 0 0 1 10 (52354182665581) true).map Grid.toRows)
private def box12133_15_gram26_right : Option (Grid 12) := box12133_15_gram26_rightRows.map Grid.ofRows
private theorem box12133_15_gram26_right_eq : splitChild? row12133Orientation.signs box12133_15_gram26_run0 0 0 1 10 (52354182665581) true = box12133_15_gram26_right := by decide +kernel

private def box12133_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram26_left.bind (run row12133Orientation.signs 13 0x81a787b4b78471b37183a87374b1b7a187a174a1a381ba41a841))).map Grid.toRows)
private def box12133_15_gram27_run0 : Option (Grid 12) := box12133_15_gram27_run0Rows.map Grid.ofRows
private theorem box12133_15_gram27_run0_eq : (box12133_15_gram26_left.bind (run row12133Orientation.signs 13 0x81a787b4b78471b37183a87374b1b7a187a174a1a381ba41a841)) = box12133_15_gram27_run0 := by decide +kernel

private theorem box12133_15_gram27_run : box12133_15_gram26_left.bind (run row12133Orientation.signs 13 0x81a787b4b78471b37183a87374b1b7a187a174a1a381ba41a841) = box12133_15_gram27_run0 :=
  box12133_15_gram27_run0_eq

def box12133_15_gram27 : Tree 12 := .close 13 0x81a787b4b78471b37183a87374b1b7a187a174a1a381ba41a841
private theorem box12133_15_gram27_checked : box12133_15_gram27.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram26_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram27_run (by decide +kernel)

private def box12133_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram26_right.bind (run row12133Orientation.signs 3 0xa850a081a841))).map Grid.toRows)
private def box12133_15_gram28_run0 : Option (Grid 12) := box12133_15_gram28_run0Rows.map Grid.ofRows
private theorem box12133_15_gram28_run0_eq : (box12133_15_gram26_right.bind (run row12133Orientation.signs 3 0xa850a081a841)) = box12133_15_gram28_run0 := by decide +kernel

private theorem box12133_15_gram28_run : box12133_15_gram26_right.bind (run row12133Orientation.signs 3 0xa850a081a841) = box12133_15_gram28_run0 :=
  box12133_15_gram28_run0_eq

private def box12133_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram28_run0 0 0 1 8 (99733248854096) false).map Grid.toRows)
private def box12133_15_gram28_left : Option (Grid 12) := box12133_15_gram28_leftRows.map Grid.ofRows
private theorem box12133_15_gram28_left_eq : splitChild? row12133Orientation.signs box12133_15_gram28_run0 0 0 1 8 (99733248854096) false = box12133_15_gram28_left := by decide +kernel

private def box12133_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram28_run0 0 0 1 8 (99733248854096) true).map Grid.toRows)
private def box12133_15_gram28_right : Option (Grid 12) := box12133_15_gram28_rightRows.map Grid.ofRows
private theorem box12133_15_gram28_right_eq : splitChild? row12133Orientation.signs box12133_15_gram28_run0 0 0 1 8 (99733248854096) true = box12133_15_gram28_right := by decide +kernel

private def box12133_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram28_left.bind (run row12133Orientation.signs 15 0xb7a1ba81b781a871ba41a850b19887b49184748387a14381a081a8418731))).map Grid.toRows)
private def box12133_15_gram29_run0 : Option (Grid 12) := box12133_15_gram29_run0Rows.map Grid.ofRows
private theorem box12133_15_gram29_run0_eq : (box12133_15_gram28_left.bind (run row12133Orientation.signs 15 0xb7a1ba81b781a871ba41a850b19887b49184748387a14381a081a8418731)) = box12133_15_gram29_run0 := by decide +kernel

private theorem box12133_15_gram29_run : box12133_15_gram28_left.bind (run row12133Orientation.signs 15 0xb7a1ba81b781a871ba41a850b19887b49184748387a14381a081a8418731) = box12133_15_gram29_run0 :=
  box12133_15_gram29_run0_eq

def box12133_15_gram29 : Tree 12 := .close 15 0xb7a1ba81b781a871ba41a850b19887b49184748387a14381a081a8418731
private theorem box12133_15_gram29_checked : box12133_15_gram29.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram28_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram29_run (by decide +kernel)

private def box12133_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram28_right.bind (run row12133Orientation.signs 32 0xb072b762b06272b1b7a1ba2121b0b240a210421072b6ba85ba84b06242a1a850b240213060b3b2437081a041b731b58032404210b1989184b08442a1438140818031))).map Grid.toRows)
private def box12133_15_gram30_run0 : Option (Grid 12) := box12133_15_gram30_run0Rows.map Grid.ofRows
private theorem box12133_15_gram30_run0_eq : (box12133_15_gram28_right.bind (run row12133Orientation.signs 32 0xb072b762b06272b1b7a1ba2121b0b240a210421072b6ba85ba84b06242a1a850b240213060b3b2437081a041b731b58032404210b1989184b08442a1438140818031)) = box12133_15_gram30_run0 := by decide +kernel

private def box12133_15_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram30_run0.bind (run row12133Orientation.signs 1 0xb072))).map Grid.toRows)
private def box12133_15_gram30_run32 : Option (Grid 12) := box12133_15_gram30_run32Rows.map Grid.ofRows
private theorem box12133_15_gram30_run32_eq : (box12133_15_gram30_run0.bind (run row12133Orientation.signs 1 0xb072)) = box12133_15_gram30_run32 := by decide +kernel

private theorem box12133_15_gram30_run : box12133_15_gram28_right.bind (run row12133Orientation.signs 33 0xb072b762b06272b1b7a1ba2121b0b240a210421072b6ba85ba84b06242a1a850b240213060b3b2437081a041b731b58032404210b1989184b08442a1438140818031) = box12133_15_gram30_run32 :=
  run_from_eq row12133Orientation.signs 32 1 0xb072b762b06272b1b7a1ba2121b0b240a210421072b6ba85ba84b06242a1a850b240213060b3b2437081a041b731b58032404210b1989184b08442a1438140818031 box12133_15_gram30_run0_eq (box12133_15_gram30_run32_eq)

def box12133_15_gram30 : Tree 12 := .close 33 0xb072b762b06272b1b7a1ba2121b0b240a210421072b6ba85ba84b06242a1a850b240213060b3b2437081a041b731b58032404210b1989184b08442a1438140818031
private theorem box12133_15_gram30_checked : box12133_15_gram30.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram28_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram30_run (by decide +kernel)

def box12133_15_gram28 : Tree 12 := .split 3 0xa850a081a841 1 8 (99733248854096) box12133_15_gram29 box12133_15_gram30
private theorem box12133_15_gram28_checked : box12133_15_gram28.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram26_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram28_run box12133_15_gram28_left_eq box12133_15_gram28_right_eq box12133_15_gram29_checked box12133_15_gram30_checked

def box12133_15_gram26 : Tree 12 := .split 10 0x8731ba8474b1b731a850b184a041b498b1984081 1 10 (52354182665581) box12133_15_gram27 box12133_15_gram28
private theorem box12133_15_gram26_checked : box12133_15_gram26.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram12_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram26_run box12133_15_gram26_left_eq box12133_15_gram26_right_eq box12133_15_gram27_checked box12133_15_gram28_checked

def box12133_15_gram12 : Tree 12 := .split 1 0x4081 4 8 (67289080423830) box12133_15_gram13 box12133_15_gram26
private theorem box12133_15_gram12_checked : box12133_15_gram12.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram12_run box12133_15_gram12_left_eq box12133_15_gram12_right_eq box12133_15_gram13_checked box12133_15_gram26_checked

def box12133_15_gram4 : Tree 12 := .split 1 0xa041 1 8 (77740127095028) box12133_15_gram5 box12133_15_gram12
theorem box12133_15_gram4_checked : box12133_15_gram4.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram3_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram4_run box12133_15_gram4_left_eq box12133_15_gram4_right_eq box12133_15_gram5_checked box12133_15_gram12_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
