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
private def box12133_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram3_left.bind (run row12133Orientation.signs 1 0xa041))).map Grid.toRows)
private def box12133_14_gram4_run0 : Option (Grid 12) := box12133_14_gram4_run0Rows.map Grid.ofRows
private theorem box12133_14_gram4_run0_eq : (box12133_14_gram3_left.bind (run row12133Orientation.signs 1 0xa041)) = box12133_14_gram4_run0 := by decide +kernel

private theorem box12133_14_gram4_run : box12133_14_gram3_left.bind (run row12133Orientation.signs 1 0xa041) = box12133_14_gram4_run0 :=
  box12133_14_gram4_run0_eq

private def box12133_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram4_run0 0 0 1 8 (76870494558632) false).map Grid.toRows)
private def box12133_14_gram4_left : Option (Grid 12) := box12133_14_gram4_leftRows.map Grid.ofRows
private theorem box12133_14_gram4_left_eq : splitChild? row12133Orientation.signs box12133_14_gram4_run0 0 0 1 8 (76870494558632) false = box12133_14_gram4_left := by decide +kernel

private def box12133_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram4_run0 0 0 1 8 (76870494558632) true).map Grid.toRows)
private def box12133_14_gram4_right : Option (Grid 12) := box12133_14_gram4_rightRows.map Grid.ofRows
private theorem box12133_14_gram4_right_eq : splitChild? row12133Orientation.signs box12133_14_gram4_run0 0 0 1 8 (76870494558632) true = box12133_14_gram4_right := by decide +kernel

private def box12133_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram4_left.bind (run row12133Orientation.signs 4 0xa850a081a8418731))).map Grid.toRows)
private def box12133_14_gram5_run0 : Option (Grid 12) := box12133_14_gram5_run0Rows.map Grid.ofRows
private theorem box12133_14_gram5_run0_eq : (box12133_14_gram4_left.bind (run row12133Orientation.signs 4 0xa850a081a8418731)) = box12133_14_gram5_run0 := by decide +kernel

private theorem box12133_14_gram5_run : box12133_14_gram4_left.bind (run row12133Orientation.signs 4 0xa850a081a8418731) = box12133_14_gram5_run0 :=
  box12133_14_gram5_run0_eq

private def box12133_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram5_run0 0 0 4 8 (66341232893706) false).map Grid.toRows)
private def box12133_14_gram5_left : Option (Grid 12) := box12133_14_gram5_leftRows.map Grid.ofRows
private theorem box12133_14_gram5_left_eq : splitChild? row12133Orientation.signs box12133_14_gram5_run0 0 0 4 8 (66341232893706) false = box12133_14_gram5_left := by decide +kernel

private def box12133_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram5_run0 0 0 4 8 (66341232893706) true).map Grid.toRows)
private def box12133_14_gram5_right : Option (Grid 12) := box12133_14_gram5_rightRows.map Grid.ofRows
private theorem box12133_14_gram5_right_eq : splitChild? row12133Orientation.signs box12133_14_gram5_run0 0 0 4 8 (66341232893706) true = box12133_14_gram5_right := by decide +kernel

private def box12133_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram5_left.bind (run row12133Orientation.signs 9 0x324042102130324042a143104210b4984081))).map Grid.toRows)
private def box12133_14_gram6_run0 : Option (Grid 12) := box12133_14_gram6_run0Rows.map Grid.ofRows
private theorem box12133_14_gram6_run0_eq : (box12133_14_gram5_left.bind (run row12133Orientation.signs 9 0x324042102130324042a143104210b4984081)) = box12133_14_gram6_run0 := by decide +kernel

private theorem box12133_14_gram6_run : box12133_14_gram5_left.bind (run row12133Orientation.signs 9 0x324042102130324042a143104210b4984081) = box12133_14_gram6_run0 :=
  box12133_14_gram6_run0_eq

private def box12133_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram6_run0 0 0 1 10 (51347244694184) false).map Grid.toRows)
private def box12133_14_gram6_left : Option (Grid 12) := box12133_14_gram6_leftRows.map Grid.ofRows
private theorem box12133_14_gram6_left_eq : splitChild? row12133Orientation.signs box12133_14_gram6_run0 0 0 1 10 (51347244694184) false = box12133_14_gram6_left := by decide +kernel

private def box12133_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram6_run0 0 0 1 10 (51347244694184) true).map Grid.toRows)
private def box12133_14_gram6_right : Option (Grid 12) := box12133_14_gram6_rightRows.map Grid.ofRows
private theorem box12133_14_gram6_right_eq : splitChild? row12133Orientation.signs box12133_14_gram6_run0 0 0 1 10 (51347244694184) true = box12133_14_gram6_right := by decide +kernel

private def box12133_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram6_left.bind (run row12133Orientation.signs 6 0xa87387a1a381a871a841a320))).map Grid.toRows)
private def box12133_14_gram7_run0 : Option (Grid 12) := box12133_14_gram7_run0Rows.map Grid.ofRows
private theorem box12133_14_gram7_run0_eq : (box12133_14_gram6_left.bind (run row12133Orientation.signs 6 0xa87387a1a381a871a841a320)) = box12133_14_gram7_run0 := by decide +kernel

private theorem box12133_14_gram7_run : box12133_14_gram6_left.bind (run row12133Orientation.signs 6 0xa87387a1a381a871a841a320) = box12133_14_gram7_run0 :=
  box12133_14_gram7_run0_eq

def box12133_14_gram7 : Tree 12 := .close 6 0xa87387a1a381a871a841a320
private theorem box12133_14_gram7_checked : box12133_14_gram7.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram7_run (by decide +kernel)

private def box12133_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram6_right.bind (run row12133Orientation.signs 6 0x2130324042a0a081a841a041))).map Grid.toRows)
private def box12133_14_gram8_run0 : Option (Grid 12) := box12133_14_gram8_run0Rows.map Grid.ofRows
private theorem box12133_14_gram8_run0_eq : (box12133_14_gram6_right.bind (run row12133Orientation.signs 6 0x2130324042a0a081a841a041)) = box12133_14_gram8_run0 := by decide +kernel

private theorem box12133_14_gram8_run : box12133_14_gram6_right.bind (run row12133Orientation.signs 6 0x2130324042a0a081a841a041) = box12133_14_gram8_run0 :=
  box12133_14_gram8_run0_eq

private def box12133_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram8_run0 0 0 1 8 (54794006694653) false).map Grid.toRows)
private def box12133_14_gram8_left : Option (Grid 12) := box12133_14_gram8_leftRows.map Grid.ofRows
private theorem box12133_14_gram8_left_eq : splitChild? row12133Orientation.signs box12133_14_gram8_run0 0 0 1 8 (54794006694653) false = box12133_14_gram8_left := by decide +kernel

private def box12133_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram8_run0 0 0 1 8 (54794006694653) true).map Grid.toRows)
private def box12133_14_gram8_right : Option (Grid 12) := box12133_14_gram8_rightRows.map Grid.ofRows
private theorem box12133_14_gram8_right_eq : splitChild? row12133Orientation.signs box12133_14_gram8_run0 0 0 1 8 (54794006694653) true = box12133_14_gram8_right := by decide +kernel

private def box12133_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram8_left.bind (run row12133Orientation.signs 7 0x20a1a281a081a871a84187318210))).map Grid.toRows)
private def box12133_14_gram9_run0 : Option (Grid 12) := box12133_14_gram9_run0Rows.map Grid.ofRows
private theorem box12133_14_gram9_run0_eq : (box12133_14_gram8_left.bind (run row12133Orientation.signs 7 0x20a1a281a081a871a84187318210)) = box12133_14_gram9_run0 := by decide +kernel

private theorem box12133_14_gram9_run : box12133_14_gram8_left.bind (run row12133Orientation.signs 7 0x20a1a281a081a871a84187318210) = box12133_14_gram9_run0 :=
  box12133_14_gram9_run0_eq

def box12133_14_gram9 : Tree 12 := .close 7 0x20a1a281a081a871a84187318210
private theorem box12133_14_gram9_checked : box12133_14_gram9.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram8_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram9_run (by decide +kernel)

private def box12133_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram8_right.bind (run row12133Orientation.signs 10 0x432042b3b243b432324043104210438140818031))).map Grid.toRows)
private def box12133_14_gram10_run0 : Option (Grid 12) := box12133_14_gram10_run0Rows.map Grid.ofRows
private theorem box12133_14_gram10_run0_eq : (box12133_14_gram8_right.bind (run row12133Orientation.signs 10 0x432042b3b243b432324043104210438140818031)) = box12133_14_gram10_run0 := by decide +kernel

private theorem box12133_14_gram10_run : box12133_14_gram8_right.bind (run row12133Orientation.signs 10 0x432042b3b243b432324043104210438140818031) = box12133_14_gram10_run0 :=
  box12133_14_gram10_run0_eq

def box12133_14_gram10 : Tree 12 := .close 10 0x432042b3b243b432324043104210438140818031
private theorem box12133_14_gram10_checked : box12133_14_gram10.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram8_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram10_run (by decide +kernel)

def box12133_14_gram8 : Tree 12 := .split 6 0x2130324042a0a081a841a041 1 8 (54794006694653) box12133_14_gram9 box12133_14_gram10
private theorem box12133_14_gram8_checked : box12133_14_gram8.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram8_run box12133_14_gram8_left_eq box12133_14_gram8_right_eq box12133_14_gram9_checked box12133_14_gram10_checked

def box12133_14_gram6 : Tree 12 := .split 9 0x324042102130324042a143104210b4984081 1 10 (51347244694184) box12133_14_gram7 box12133_14_gram8
private theorem box12133_14_gram6_checked : box12133_14_gram6.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram5_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram6_run box12133_14_gram6_left_eq box12133_14_gram6_right_eq box12133_14_gram7_checked box12133_14_gram8_checked

private def box12133_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram5_right.bind (run row12133Orientation.signs 15 0xb72121a0725075a850a8b198a0859184b78387a1a0817081a871a8418041))).map Grid.toRows)
private def box12133_14_gram11_run0 : Option (Grid 12) := box12133_14_gram11_run0Rows.map Grid.ofRows
private theorem box12133_14_gram11_run0_eq : (box12133_14_gram5_right.bind (run row12133Orientation.signs 15 0xb72121a0725075a850a8b198a0859184b78387a1a0817081a871a8418041)) = box12133_14_gram11_run0 := by decide +kernel

private theorem box12133_14_gram11_run : box12133_14_gram5_right.bind (run row12133Orientation.signs 15 0xb72121a0725075a850a8b198a0859184b78387a1a0817081a871a8418041) = box12133_14_gram11_run0 :=
  box12133_14_gram11_run0_eq

def box12133_14_gram11 : Tree 12 := .close 15 0xb72121a0725075a850a8b198a0859184b78387a1a0817081a871a8418041
private theorem box12133_14_gram11_checked : box12133_14_gram11.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram5_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram11_run (by decide +kernel)

def box12133_14_gram5 : Tree 12 := .split 4 0xa850a081a8418731 4 8 (66341232893706) box12133_14_gram6 box12133_14_gram11
private theorem box12133_14_gram5_checked : box12133_14_gram5.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram5_run box12133_14_gram5_left_eq box12133_14_gram5_right_eq box12133_14_gram6_checked box12133_14_gram11_checked

private def box12133_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram4_right.bind (run row12133Orientation.signs 2 0x40818031))).map Grid.toRows)
private def box12133_14_gram12_run0 : Option (Grid 12) := box12133_14_gram12_run0Rows.map Grid.ofRows
private theorem box12133_14_gram12_run0_eq : (box12133_14_gram4_right.bind (run row12133Orientation.signs 2 0x40818031)) = box12133_14_gram12_run0 := by decide +kernel

private theorem box12133_14_gram12_run : box12133_14_gram4_right.bind (run row12133Orientation.signs 2 0x40818031) = box12133_14_gram12_run0 :=
  box12133_14_gram12_run0_eq

private def box12133_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram12_run0 0 0 4 8 (66341232893706) false).map Grid.toRows)
private def box12133_14_gram12_left : Option (Grid 12) := box12133_14_gram12_leftRows.map Grid.ofRows
private theorem box12133_14_gram12_left_eq : splitChild? row12133Orientation.signs box12133_14_gram12_run0 0 0 4 8 (66341232893706) false = box12133_14_gram12_left := by decide +kernel

private def box12133_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram12_run0 0 0 4 8 (66341232893706) true).map Grid.toRows)
private def box12133_14_gram12_right : Option (Grid 12) := box12133_14_gram12_rightRows.map Grid.ofRows
private theorem box12133_14_gram12_right_eq : splitChild? row12133Orientation.signs box12133_14_gram12_run0 0 0 4 8 (66341232893706) true = box12133_14_gram12_right := by decide +kernel

private def box12133_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram12_left.bind (run row12133Orientation.signs 2 0xb4984381))).map Grid.toRows)
private def box12133_14_gram13_run0 : Option (Grid 12) := box12133_14_gram13_run0Rows.map Grid.ofRows
private theorem box12133_14_gram13_run0_eq : (box12133_14_gram12_left.bind (run row12133Orientation.signs 2 0xb4984381)) = box12133_14_gram13_run0 := by decide +kernel

private theorem box12133_14_gram13_run : box12133_14_gram12_left.bind (run row12133Orientation.signs 2 0xb4984381) = box12133_14_gram13_run0 :=
  box12133_14_gram13_run0_eq

private def box12133_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram13_run0 0 0 1 10 (51347244694184) false).map Grid.toRows)
private def box12133_14_gram13_left : Option (Grid 12) := box12133_14_gram13_leftRows.map Grid.ofRows
private theorem box12133_14_gram13_left_eq : splitChild? row12133Orientation.signs box12133_14_gram13_run0 0 0 1 10 (51347244694184) false = box12133_14_gram13_left := by decide +kernel

private def box12133_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram13_run0 0 0 1 10 (51347244694184) true).map Grid.toRows)
private def box12133_14_gram13_right : Option (Grid 12) := box12133_14_gram13_rightRows.map Grid.ofRows
private theorem box12133_14_gram13_right_eq : splitChild? row12133Orientation.signs box12133_14_gram13_run0 0 0 1 10 (51347244694184) true = box12133_14_gram13_right := by decide +kernel

private def box12133_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram13_left.bind (run row12133Orientation.signs 12 0x3240421042a1213032404210213032404210a85042a1a041))).map Grid.toRows)
private def box12133_14_gram14_run0 : Option (Grid 12) := box12133_14_gram14_run0Rows.map Grid.ofRows
private theorem box12133_14_gram14_run0_eq : (box12133_14_gram13_left.bind (run row12133Orientation.signs 12 0x3240421042a1213032404210213032404210a85042a1a041)) = box12133_14_gram14_run0 := by decide +kernel

private theorem box12133_14_gram14_run : box12133_14_gram13_left.bind (run row12133Orientation.signs 12 0x3240421042a1213032404210213032404210a85042a1a041) = box12133_14_gram14_run0 :=
  box12133_14_gram14_run0_eq

private def box12133_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram14_run0 0 0 1 8 (98946982422611) false).map Grid.toRows)
private def box12133_14_gram14_left : Option (Grid 12) := box12133_14_gram14_leftRows.map Grid.ofRows
private theorem box12133_14_gram14_left_eq : splitChild? row12133Orientation.signs box12133_14_gram14_run0 0 0 1 8 (98946982422611) false = box12133_14_gram14_left := by decide +kernel

private def box12133_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram14_run0 0 0 1 8 (98946982422611) true).map Grid.toRows)
private def box12133_14_gram14_right : Option (Grid 12) := box12133_14_gram14_rightRows.map Grid.ofRows
private theorem box12133_14_gram14_right_eq : splitChild? row12133Orientation.signs box12133_14_gram14_run0 0 0 1 8 (98946982422611) true = box12133_14_gram14_right := by decide +kernel

private def box12133_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram14_left.bind (run row12133Orientation.signs 7 0x81a77183a87387a1a381a8418731))).map Grid.toRows)
private def box12133_14_gram15_run0 : Option (Grid 12) := box12133_14_gram15_run0Rows.map Grid.ofRows
private theorem box12133_14_gram15_run0_eq : (box12133_14_gram14_left.bind (run row12133Orientation.signs 7 0x81a77183a87387a1a381a8418731)) = box12133_14_gram15_run0 := by decide +kernel

private theorem box12133_14_gram15_run : box12133_14_gram14_left.bind (run row12133Orientation.signs 7 0x81a77183a87387a1a381a8418731) = box12133_14_gram15_run0 :=
  box12133_14_gram15_run0_eq

def box12133_14_gram15 : Tree 12 := .close 7 0x81a77183a87387a1a381a8418731
private theorem box12133_14_gram15_checked : box12133_14_gram15.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram14_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram15_run (by decide +kernel)

private def box12133_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram14_right.bind (run row12133Orientation.signs 32 0x813080b990b8b0626032b231b180324021402130b398b198b09842b3b0626032938143818490918093403240421090b8b06290819180213090b8b084b243b0626032b48032404210b243b0626032324021304210b2433240213042103240213042b39041324042109184908442a14381408180312130))).map Grid.toRows)
private def box12133_14_gram16_run0 : Option (Grid 12) := box12133_14_gram16_run0Rows.map Grid.ofRows
private theorem box12133_14_gram16_run0_eq : (box12133_14_gram14_right.bind (run row12133Orientation.signs 32 0x813080b990b8b0626032b231b180324021402130b398b198b09842b3b0626032938143818490918093403240421090b8b06290819180213090b8b084b243b0626032b48032404210b243b0626032324021304210b2433240213042103240213042b39041324042109184908442a14381408180312130)) = box12133_14_gram16_run0 := by decide +kernel

private def box12133_14_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram16_run0.bind (run row12133Orientation.signs 27 0x813080b990b8b0626032b231b180324021402130b398b198b09842b3b0626032938143818490918093403240421090b8b06290819180))).map Grid.toRows)
private def box12133_14_gram16_run32 : Option (Grid 12) := box12133_14_gram16_run32Rows.map Grid.ofRows
private theorem box12133_14_gram16_run32_eq : (box12133_14_gram16_run0.bind (run row12133Orientation.signs 27 0x813080b990b8b0626032b231b180324021402130b398b198b09842b3b0626032938143818490918093403240421090b8b06290819180)) = box12133_14_gram16_run32 := by decide +kernel

private theorem box12133_14_gram16_run : box12133_14_gram14_right.bind (run row12133Orientation.signs 59 0x813080b990b8b0626032b231b180324021402130b398b198b09842b3b0626032938143818490918093403240421090b8b06290819180213090b8b084b243b0626032b48032404210b243b0626032324021304210b2433240213042103240213042b39041324042109184908442a14381408180312130) = box12133_14_gram16_run32 :=
  run_from_eq row12133Orientation.signs 32 27 0x813080b990b8b0626032b231b180324021402130b398b198b09842b3b0626032938143818490918093403240421090b8b06290819180213090b8b084b243b0626032b48032404210b243b0626032324021304210b2433240213042103240213042b39041324042109184908442a14381408180312130 box12133_14_gram16_run0_eq (box12133_14_gram16_run32_eq)

def box12133_14_gram16 : Tree 12 := .close 59 0x813080b990b8b0626032b231b180324021402130b398b198b09842b3b0626032938143818490918093403240421090b8b06290819180213090b8b084b243b0626032b48032404210b243b0626032324021304210b2433240213042103240213042b39041324042109184908442a14381408180312130
private theorem box12133_14_gram16_checked : box12133_14_gram16.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram14_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram16_run (by decide +kernel)

def box12133_14_gram14 : Tree 12 := .split 12 0x3240421042a1213032404210213032404210a85042a1a041 1 8 (98946982422611) box12133_14_gram15 box12133_14_gram16
private theorem box12133_14_gram14_checked : box12133_14_gram14.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram13_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram14_run box12133_14_gram14_left_eq box12133_14_gram14_right_eq box12133_14_gram15_checked box12133_14_gram16_checked

private theorem box12133_14_gram17_run : box12133_14_gram13_right.bind (run row12133Orientation.signs 0 0x0) = box12133_14_gram13_right :=
  run_from_zero row12133Orientation.signs 0 box12133_14_gram13_right

private def box12133_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram13_right 0 0 1 8 (98946982422611) false).map Grid.toRows)
private def box12133_14_gram17_left : Option (Grid 12) := box12133_14_gram17_leftRows.map Grid.ofRows
private theorem box12133_14_gram17_left_eq : splitChild? row12133Orientation.signs box12133_14_gram13_right 0 0 1 8 (98946982422611) false = box12133_14_gram17_left := by decide +kernel

private def box12133_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram13_right 0 0 1 8 (98946982422611) true).map Grid.toRows)
private def box12133_14_gram17_right : Option (Grid 12) := box12133_14_gram17_rightRows.map Grid.ofRows
private theorem box12133_14_gram17_right_eq : splitChild? row12133Orientation.signs box12133_14_gram13_right 0 0 1 8 (98946982422611) true = box12133_14_gram17_right := by decide +kernel

private def box12133_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram17_left.bind (run row12133Orientation.signs 9 0x3240421021303240421042a1438140818031))).map Grid.toRows)
private def box12133_14_gram18_run0 : Option (Grid 12) := box12133_14_gram18_run0Rows.map Grid.ofRows
private theorem box12133_14_gram18_run0_eq : (box12133_14_gram17_left.bind (run row12133Orientation.signs 9 0x3240421021303240421042a1438140818031)) = box12133_14_gram18_run0 := by decide +kernel

private theorem box12133_14_gram18_run : box12133_14_gram17_left.bind (run row12133Orientation.signs 9 0x3240421021303240421042a1438140818031) = box12133_14_gram18_run0 :=
  box12133_14_gram18_run0_eq

private def box12133_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram18_run0 0 0 4 8 (47559797576208) false).map Grid.toRows)
private def box12133_14_gram18_left : Option (Grid 12) := box12133_14_gram18_leftRows.map Grid.ofRows
private theorem box12133_14_gram18_left_eq : splitChild? row12133Orientation.signs box12133_14_gram18_run0 0 0 4 8 (47559797576208) false = box12133_14_gram18_left := by decide +kernel

private def box12133_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram18_run0 0 0 4 8 (47559797576208) true).map Grid.toRows)
private def box12133_14_gram18_right : Option (Grid 12) := box12133_14_gram18_rightRows.map Grid.ofRows
private theorem box12133_14_gram18_right_eq : splitChild? row12133Orientation.signs box12133_14_gram18_run0 0 0 4 8 (47559797576208) true = box12133_14_gram18_right := by decide +kernel

private def box12133_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram18_left.bind (run row12133Orientation.signs 27 0x21b0b24021402130b1203210b1842184b08442b3b243b062b432603282403240213042b8b243824032404210b498b19842a143812130))).map Grid.toRows)
private def box12133_14_gram19_run0 : Option (Grid 12) := box12133_14_gram19_run0Rows.map Grid.ofRows
private theorem box12133_14_gram19_run0_eq : (box12133_14_gram18_left.bind (run row12133Orientation.signs 27 0x21b0b24021402130b1203210b1842184b08442b3b243b062b432603282403240213042b8b243824032404210b498b19842a143812130)) = box12133_14_gram19_run0 := by decide +kernel

private theorem box12133_14_gram19_run : box12133_14_gram18_left.bind (run row12133Orientation.signs 27 0x21b0b24021402130b1203210b1842184b08442b3b243b062b432603282403240213042b8b243824032404210b498b19842a143812130) = box12133_14_gram19_run0 :=
  box12133_14_gram19_run0_eq

def box12133_14_gram19 : Tree 12 := .close 27 0x21b0b24021402130b1203210b1842184b08442b3b243b062b432603282403240213042b8b243824032404210b498b19842a143812130
private theorem box12133_14_gram19_checked : box12133_14_gram19.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram18_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram19_run (by decide +kernel)

private def box12133_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram18_right.bind (run row12133Orientation.signs 15 0x42b8b27672b1b731b24082404210b498b1989184b084b24342a140812130))).map Grid.toRows)
private def box12133_14_gram20_run0 : Option (Grid 12) := box12133_14_gram20_run0Rows.map Grid.ofRows
private theorem box12133_14_gram20_run0_eq : (box12133_14_gram18_right.bind (run row12133Orientation.signs 15 0x42b8b27672b1b731b24082404210b498b1989184b084b24342a140812130)) = box12133_14_gram20_run0 := by decide +kernel

private theorem box12133_14_gram20_run : box12133_14_gram18_right.bind (run row12133Orientation.signs 15 0x42b8b27672b1b731b24082404210b498b1989184b084b24342a140812130) = box12133_14_gram20_run0 :=
  box12133_14_gram20_run0_eq

def box12133_14_gram20 : Tree 12 := .close 15 0x42b8b27672b1b731b24082404210b498b1989184b084b24342a140812130
private theorem box12133_14_gram20_checked : box12133_14_gram20.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram18_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram20_run (by decide +kernel)

def box12133_14_gram18 : Tree 12 := .split 9 0x3240421021303240421042a1438140818031 4 8 (47559797576208) box12133_14_gram19 box12133_14_gram20
private theorem box12133_14_gram18_checked : box12133_14_gram18.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram17_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram18_run box12133_14_gram18_left_eq box12133_14_gram18_right_eq box12133_14_gram19_checked box12133_14_gram20_checked

private def box12133_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram17_right.bind (run row12133Orientation.signs 6 0x3240421042a1438140818031))).map Grid.toRows)
private def box12133_14_gram21_run0 : Option (Grid 12) := box12133_14_gram21_run0Rows.map Grid.ofRows
private theorem box12133_14_gram21_run0_eq : (box12133_14_gram17_right.bind (run row12133Orientation.signs 6 0x3240421042a1438140818031)) = box12133_14_gram21_run0 := by decide +kernel

private theorem box12133_14_gram21_run : box12133_14_gram17_right.bind (run row12133Orientation.signs 6 0x3240421042a1438140818031) = box12133_14_gram21_run0 :=
  box12133_14_gram21_run0_eq

private def box12133_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram21_run0 0 0 4 8 (47559797576208) false).map Grid.toRows)
private def box12133_14_gram21_left : Option (Grid 12) := box12133_14_gram21_leftRows.map Grid.ofRows
private theorem box12133_14_gram21_left_eq : splitChild? row12133Orientation.signs box12133_14_gram21_run0 0 0 4 8 (47559797576208) false = box12133_14_gram21_left := by decide +kernel

private def box12133_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram21_run0 0 0 4 8 (47559797576208) true).map Grid.toRows)
private def box12133_14_gram21_right : Option (Grid 12) := box12133_14_gram21_rightRows.map Grid.ofRows
private theorem box12133_14_gram21_right_eq : splitChild? row12133Orientation.signs box12133_14_gram21_run0 0 0 4 8 (47559797576208) true = box12133_14_gram21_right := by decide +kernel

private def box12133_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram21_left.bind (run row12133Orientation.signs 20 0x82403240421042a12130b580b0989081b731903132404210b498b19893849184908442a143812130))).map Grid.toRows)
private def box12133_14_gram22_run0 : Option (Grid 12) := box12133_14_gram22_run0Rows.map Grid.ofRows
private theorem box12133_14_gram22_run0_eq : (box12133_14_gram21_left.bind (run row12133Orientation.signs 20 0x82403240421042a12130b580b0989081b731903132404210b498b19893849184908442a143812130)) = box12133_14_gram22_run0 := by decide +kernel

private theorem box12133_14_gram22_run : box12133_14_gram21_left.bind (run row12133Orientation.signs 20 0x82403240421042a12130b580b0989081b731903132404210b498b19893849184908442a143812130) = box12133_14_gram22_run0 :=
  box12133_14_gram22_run0_eq

private def box12133_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram22_run0 0 0 1 10 (62631685911921) false).map Grid.toRows)
private def box12133_14_gram22_left : Option (Grid 12) := box12133_14_gram22_leftRows.map Grid.ofRows
private theorem box12133_14_gram22_left_eq : splitChild? row12133Orientation.signs box12133_14_gram22_run0 0 0 1 10 (62631685911921) false = box12133_14_gram22_left := by decide +kernel

private def box12133_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram22_run0 0 0 1 10 (62631685911921) true).map Grid.toRows)
private def box12133_14_gram22_right : Option (Grid 12) := box12133_14_gram22_rightRows.map Grid.ofRows
private theorem box12133_14_gram22_right_eq : splitChild? row12133Orientation.signs box12133_14_gram22_run0 0 0 1 10 (62631685911921) true = box12133_14_gram22_right := by decide +kernel

private def box12133_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram22_left.bind (run row12133Orientation.signs 32 0xb02121b02130b120b210b09821b3b1a2b0626032b2a1ba71b731324021402130421090b8a28542b3b1a2b062603282403240213042b8a2858243b2a1ba71824032404210ba85a28542a1ba81a8412130))).map Grid.toRows)
private def box12133_14_gram23_run0 : Option (Grid 12) := box12133_14_gram23_run0Rows.map Grid.ofRows
private theorem box12133_14_gram23_run0_eq : (box12133_14_gram22_left.bind (run row12133Orientation.signs 32 0xb02121b02130b120b210b09821b3b1a2b0626032b2a1ba71b731324021402130421090b8a28542b3b1a2b062603282403240213042b8a2858243b2a1ba71824032404210ba85a28542a1ba81a8412130)) = box12133_14_gram23_run0 := by decide +kernel

private def box12133_14_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram23_run0.bind (run row12133Orientation.signs 8 0xb02121b02130b120b210b09821b3b1a2))).map Grid.toRows)
private def box12133_14_gram23_run32 : Option (Grid 12) := box12133_14_gram23_run32Rows.map Grid.ofRows
private theorem box12133_14_gram23_run32_eq : (box12133_14_gram23_run0.bind (run row12133Orientation.signs 8 0xb02121b02130b120b210b09821b3b1a2)) = box12133_14_gram23_run32 := by decide +kernel

private theorem box12133_14_gram23_run : box12133_14_gram22_left.bind (run row12133Orientation.signs 40 0xb02121b02130b120b210b09821b3b1a2b0626032b2a1ba71b731324021402130421090b8a28542b3b1a2b062603282403240213042b8a2858243b2a1ba71824032404210ba85a28542a1ba81a8412130) = box12133_14_gram23_run32 :=
  run_from_eq row12133Orientation.signs 32 8 0xb02121b02130b120b210b09821b3b1a2b0626032b2a1ba71b731324021402130421090b8a28542b3b1a2b062603282403240213042b8a2858243b2a1ba71824032404210ba85a28542a1ba81a8412130 box12133_14_gram23_run0_eq (box12133_14_gram23_run32_eq)

def box12133_14_gram23 : Tree 12 := .close 40 0xb02121b02130b120b210b09821b3b1a2b0626032b2a1ba71b731324021402130421090b8a28542b3b1a2b062603282403240213042b8a2858243b2a1ba71824032404210ba85a28542a1ba81a8412130
private theorem box12133_14_gram23_checked : box12133_14_gram23.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram22_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram23_run (by decide +kernel)

private def box12133_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram22_right.bind (run row12133Orientation.signs 30 0x32b12130b120321021b3b1a2b0626032b2a13240214021304210a28542b382403240213042b88243b2a1824032404210ba85a28542a1ba81a8412130))).map Grid.toRows)
private def box12133_14_gram24_run0 : Option (Grid 12) := box12133_14_gram24_run0Rows.map Grid.ofRows
private theorem box12133_14_gram24_run0_eq : (box12133_14_gram22_right.bind (run row12133Orientation.signs 30 0x32b12130b120321021b3b1a2b0626032b2a13240214021304210a28542b382403240213042b88243b2a1824032404210ba85a28542a1ba81a8412130)) = box12133_14_gram24_run0 := by decide +kernel

private theorem box12133_14_gram24_run : box12133_14_gram22_right.bind (run row12133Orientation.signs 30 0x32b12130b120321021b3b1a2b0626032b2a13240214021304210a28542b382403240213042b88243b2a1824032404210ba85a28542a1ba81a8412130) = box12133_14_gram24_run0 :=
  box12133_14_gram24_run0_eq

def box12133_14_gram24 : Tree 12 := .close 30 0x32b12130b120321021b3b1a2b0626032b2a13240214021304210a28542b382403240213042b88243b2a1824032404210ba85a28542a1ba81a8412130
private theorem box12133_14_gram24_checked : box12133_14_gram24.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram22_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram24_run (by decide +kernel)

def box12133_14_gram22 : Tree 12 := .split 20 0x82403240421042a12130b580b0989081b731903132404210b498b19893849184908442a143812130 1 10 (62631685911921) box12133_14_gram23 box12133_14_gram24
private theorem box12133_14_gram22_checked : box12133_14_gram22.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram21_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram22_run box12133_14_gram22_left_eq box12133_14_gram22_right_eq box12133_14_gram23_checked box12133_14_gram24_checked

private def box12133_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram21_right.bind (run row12133Orientation.signs 14 0xb06260323240432042b8b084b243824032404210b49842a140812130))).map Grid.toRows)
private def box12133_14_gram25_run0 : Option (Grid 12) := box12133_14_gram25_run0Rows.map Grid.ofRows
private theorem box12133_14_gram25_run0_eq : (box12133_14_gram21_right.bind (run row12133Orientation.signs 14 0xb06260323240432042b8b084b243824032404210b49842a140812130)) = box12133_14_gram25_run0 := by decide +kernel

private theorem box12133_14_gram25_run : box12133_14_gram21_right.bind (run row12133Orientation.signs 14 0xb06260323240432042b8b084b243824032404210b49842a140812130) = box12133_14_gram25_run0 :=
  box12133_14_gram25_run0_eq

def box12133_14_gram25 : Tree 12 := .close 14 0xb06260323240432042b8b084b243824032404210b49842a140812130
private theorem box12133_14_gram25_checked : box12133_14_gram25.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram21_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram25_run (by decide +kernel)

def box12133_14_gram21 : Tree 12 := .split 6 0x3240421042a1438140818031 4 8 (47559797576208) box12133_14_gram22 box12133_14_gram25
private theorem box12133_14_gram21_checked : box12133_14_gram21.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram17_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram21_run box12133_14_gram21_left_eq box12133_14_gram21_right_eq box12133_14_gram22_checked box12133_14_gram25_checked

def box12133_14_gram17 : Tree 12 := .split 0 0x0 1 8 (98946982422611) box12133_14_gram18 box12133_14_gram21
private theorem box12133_14_gram17_checked : box12133_14_gram17.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram13_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram17_run box12133_14_gram17_left_eq box12133_14_gram17_right_eq box12133_14_gram18_checked box12133_14_gram21_checked

def box12133_14_gram13 : Tree 12 := .split 2 0xb4984381 1 10 (51347244694184) box12133_14_gram14 box12133_14_gram17
private theorem box12133_14_gram13_checked : box12133_14_gram13.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram12_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram13_run box12133_14_gram13_left_eq box12133_14_gram13_right_eq box12133_14_gram14_checked box12133_14_gram17_checked

private def box12133_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram12_right.bind (run row12133Orientation.signs 18 0x8731ba8471b374b1b580a8505098b184b0849084a0419041b7314310b498b19891844081))).map Grid.toRows)
private def box12133_14_gram26_run0 : Option (Grid 12) := box12133_14_gram26_run0Rows.map Grid.ofRows
private theorem box12133_14_gram26_run0_eq : (box12133_14_gram12_right.bind (run row12133Orientation.signs 18 0x8731ba8471b374b1b580a8505098b184b0849084a0419041b7314310b498b19891844081)) = box12133_14_gram26_run0 := by decide +kernel

private theorem box12133_14_gram26_run : box12133_14_gram12_right.bind (run row12133Orientation.signs 18 0x8731ba8471b374b1b580a8505098b184b0849084a0419041b7314310b498b19891844081) = box12133_14_gram26_run0 :=
  box12133_14_gram26_run0_eq

private def box12133_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram26_run0 0 0 1 10 (51347244694184) false).map Grid.toRows)
private def box12133_14_gram26_left : Option (Grid 12) := box12133_14_gram26_leftRows.map Grid.ofRows
private theorem box12133_14_gram26_left_eq : splitChild? row12133Orientation.signs box12133_14_gram26_run0 0 0 1 10 (51347244694184) false = box12133_14_gram26_left := by decide +kernel

private def box12133_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram26_run0 0 0 1 10 (51347244694184) true).map Grid.toRows)
private def box12133_14_gram26_right : Option (Grid 12) := box12133_14_gram26_rightRows.map Grid.ofRows
private theorem box12133_14_gram26_right_eq : splitChild? row12133Orientation.signs box12133_14_gram26_run0 0 0 1 10 (51347244694184) true = box12133_14_gram26_right := by decide +kernel

private def box12133_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram26_left.bind (run row12133Orientation.signs 9 0x81a787b471b374837183b7a187a1ba41a841))).map Grid.toRows)
private def box12133_14_gram27_run0 : Option (Grid 12) := box12133_14_gram27_run0Rows.map Grid.ofRows
private theorem box12133_14_gram27_run0_eq : (box12133_14_gram26_left.bind (run row12133Orientation.signs 9 0x81a787b471b374837183b7a187a1ba41a841)) = box12133_14_gram27_run0 := by decide +kernel

private theorem box12133_14_gram27_run : box12133_14_gram26_left.bind (run row12133Orientation.signs 9 0x81a787b471b374837183b7a187a1ba41a841) = box12133_14_gram27_run0 :=
  box12133_14_gram27_run0_eq

def box12133_14_gram27 : Tree 12 := .close 9 0x81a787b471b374837183b7a187a1ba41a841
private theorem box12133_14_gram27_checked : box12133_14_gram27.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram26_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram27_run (by decide +kernel)

private def box12133_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram26_right.bind (run row12133Orientation.signs 21 0x3240421042a121303240421042a121303240421042a12130a8503240421087b474a142a1a081a841a041))).map Grid.toRows)
private def box12133_14_gram28_run0 : Option (Grid 12) := box12133_14_gram28_run0Rows.map Grid.ofRows
private theorem box12133_14_gram28_run0_eq : (box12133_14_gram26_right.bind (run row12133Orientation.signs 21 0x3240421042a121303240421042a121303240421042a12130a8503240421087b474a142a1a081a841a041)) = box12133_14_gram28_run0 := by decide +kernel

private theorem box12133_14_gram28_run : box12133_14_gram26_right.bind (run row12133Orientation.signs 21 0x3240421042a121303240421042a121303240421042a12130a8503240421087b474a142a1a081a841a041) = box12133_14_gram28_run0 :=
  box12133_14_gram28_run0_eq

private def box12133_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram28_run0 0 0 1 8 (98946982422611) false).map Grid.toRows)
private def box12133_14_gram28_left : Option (Grid 12) := box12133_14_gram28_leftRows.map Grid.ofRows
private theorem box12133_14_gram28_left_eq : splitChild? row12133Orientation.signs box12133_14_gram28_run0 0 0 1 8 (98946982422611) false = box12133_14_gram28_left := by decide +kernel

private def box12133_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram28_run0 0 0 1 8 (98946982422611) true).map Grid.toRows)
private def box12133_14_gram28_right : Option (Grid 12) := box12133_14_gram28_rightRows.map Grid.ofRows
private theorem box12133_14_gram28_right_eq : splitChild? row12133Orientation.signs box12133_14_gram28_run0 0 0 1 8 (98946982422611) true = box12133_14_gram28_right := by decide +kernel

private def box12133_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram28_left.bind (run row12133Orientation.signs 17 0xb7a1b781ba2121a0a210b198ba85ba849184a873b24387a1a381a081a84187312130))).map Grid.toRows)
private def box12133_14_gram29_run0 : Option (Grid 12) := box12133_14_gram29_run0Rows.map Grid.ofRows
private theorem box12133_14_gram29_run0_eq : (box12133_14_gram28_left.bind (run row12133Orientation.signs 17 0xb7a1b781ba2121a0a210b198ba85ba849184a873b24387a1a381a081a84187312130)) = box12133_14_gram29_run0 := by decide +kernel

private theorem box12133_14_gram29_run : box12133_14_gram28_left.bind (run row12133Orientation.signs 17 0xb7a1b781ba2121a0a210b198ba85ba849184a873b24387a1a381a081a84187312130) = box12133_14_gram29_run0 :=
  box12133_14_gram29_run0_eq

def box12133_14_gram29 : Tree 12 := .close 17 0xb7a1b781ba2121a0a210b198ba85ba849184a873b24387a1a381a081a84187312130
private theorem box12133_14_gram29_checked : box12133_14_gram29.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram28_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram29_run (by decide +kernel)

private def box12133_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram28_right.bind (run row12133Orientation.signs 27 0xb072b762b06272b1b7a1ba2121b0b240a210421072b6ba85ba84b062a850b24070b360b3b243a0413240b198b08443814081a8418031))).map Grid.toRows)
private def box12133_14_gram30_run0 : Option (Grid 12) := box12133_14_gram30_run0Rows.map Grid.ofRows
private theorem box12133_14_gram30_run0_eq : (box12133_14_gram28_right.bind (run row12133Orientation.signs 27 0xb072b762b06272b1b7a1ba2121b0b240a210421072b6ba85ba84b062a850b24070b360b3b243a0413240b198b08443814081a8418031)) = box12133_14_gram30_run0 := by decide +kernel

private theorem box12133_14_gram30_run : box12133_14_gram28_right.bind (run row12133Orientation.signs 27 0xb072b762b06272b1b7a1ba2121b0b240a210421072b6ba85ba84b062a850b24070b360b3b243a0413240b198b08443814081a8418031) = box12133_14_gram30_run0 :=
  box12133_14_gram30_run0_eq

def box12133_14_gram30 : Tree 12 := .close 27 0xb072b762b06272b1b7a1ba2121b0b240a210421072b6ba85ba84b062a850b24070b360b3b243a0413240b198b08443814081a8418031
private theorem box12133_14_gram30_checked : box12133_14_gram30.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram28_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram30_run (by decide +kernel)

def box12133_14_gram28 : Tree 12 := .split 21 0x3240421042a121303240421042a121303240421042a12130a8503240421087b474a142a1a081a841a041 1 8 (98946982422611) box12133_14_gram29 box12133_14_gram30
private theorem box12133_14_gram28_checked : box12133_14_gram28.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram26_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram28_run box12133_14_gram28_left_eq box12133_14_gram28_right_eq box12133_14_gram29_checked box12133_14_gram30_checked

def box12133_14_gram26 : Tree 12 := .split 18 0x8731ba8471b374b1b580a8505098b184b0849084a0419041b7314310b498b19891844081 1 10 (51347244694184) box12133_14_gram27 box12133_14_gram28
private theorem box12133_14_gram26_checked : box12133_14_gram26.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram12_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram26_run box12133_14_gram26_left_eq box12133_14_gram26_right_eq box12133_14_gram27_checked box12133_14_gram28_checked

def box12133_14_gram12 : Tree 12 := .split 2 0x40818031 4 8 (66341232893706) box12133_14_gram13 box12133_14_gram26
private theorem box12133_14_gram12_checked : box12133_14_gram12.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram12_run box12133_14_gram12_left_eq box12133_14_gram12_right_eq box12133_14_gram13_checked box12133_14_gram26_checked

def box12133_14_gram4 : Tree 12 := .split 1 0xa041 1 8 (76870494558632) box12133_14_gram5 box12133_14_gram12
theorem box12133_14_gram4_checked : box12133_14_gram4.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram3_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram4_run box12133_14_gram4_left_eq box12133_14_gram4_right_eq box12133_14_gram5_checked box12133_14_gram12_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
