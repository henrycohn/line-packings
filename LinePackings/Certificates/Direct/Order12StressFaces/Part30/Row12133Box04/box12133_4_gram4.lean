module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box04.Bounds

/-! # Gram checks for row 12133 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram3_left.bind (run row12133Orientation.signs 2 0x42a1a041))).map Grid.toRows)
private def box12133_4_gram4_run0 : Option (Grid 12) := box12133_4_gram4_run0Rows.map Grid.ofRows
private theorem box12133_4_gram4_run0_eq : (box12133_4_gram3_left.bind (run row12133Orientation.signs 2 0x42a1a041)) = box12133_4_gram4_run0 := by decide +kernel

private theorem box12133_4_gram4_run : box12133_4_gram3_left.bind (run row12133Orientation.signs 2 0x42a1a041) = box12133_4_gram4_run0 :=
  box12133_4_gram4_run0_eq

private def box12133_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram4_run0 0 0 1 8 (68282247473649) false).map Grid.toRows)
private def box12133_4_gram4_left : Option (Grid 12) := box12133_4_gram4_leftRows.map Grid.ofRows
private theorem box12133_4_gram4_left_eq : splitChild? row12133Orientation.signs box12133_4_gram4_run0 0 0 1 8 (68282247473649) false = box12133_4_gram4_left := by decide +kernel

private def box12133_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram4_run0 0 0 1 8 (68282247473649) true).map Grid.toRows)
private def box12133_4_gram4_right : Option (Grid 12) := box12133_4_gram4_rightRows.map Grid.ofRows
private theorem box12133_4_gram4_right_eq : splitChild? row12133Orientation.signs box12133_4_gram4_run0 0 0 1 8 (68282247473649) true = box12133_4_gram4_right := by decide +kernel

private def box12133_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram4_left.bind (run row12133Orientation.signs 6 0x87a1a850a320a081a8418731))).map Grid.toRows)
private def box12133_4_gram5_run0 : Option (Grid 12) := box12133_4_gram5_run0Rows.map Grid.ofRows
private theorem box12133_4_gram5_run0_eq : (box12133_4_gram4_left.bind (run row12133Orientation.signs 6 0x87a1a850a320a081a8418731)) = box12133_4_gram5_run0 := by decide +kernel

private theorem box12133_4_gram5_run : box12133_4_gram4_left.bind (run row12133Orientation.signs 6 0x87a1a850a320a081a8418731) = box12133_4_gram5_run0 :=
  box12133_4_gram5_run0_eq

private def box12133_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram5_run0 0 0 4 8 (56947844126972) false).map Grid.toRows)
private def box12133_4_gram5_left : Option (Grid 12) := box12133_4_gram5_leftRows.map Grid.ofRows
private theorem box12133_4_gram5_left_eq : splitChild? row12133Orientation.signs box12133_4_gram5_run0 0 0 4 8 (56947844126972) false = box12133_4_gram5_left := by decide +kernel

private def box12133_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram5_run0 0 0 4 8 (56947844126972) true).map Grid.toRows)
private def box12133_4_gram5_right : Option (Grid 12) := box12133_4_gram5_rightRows.map Grid.ofRows
private theorem box12133_4_gram5_right_eq : splitChild? row12133Orientation.signs box12133_4_gram5_run0 0 0 4 8 (56947844126972) true = box12133_4_gram5_right := by decide +kernel

private def box12133_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram5_left.bind (run row12133Orientation.signs 18 0x87a1a871a87387a1a87387a1a320a87387a132404210a8732130a3203240431042104081))).map Grid.toRows)
private def box12133_4_gram6_run0 : Option (Grid 12) := box12133_4_gram6_run0Rows.map Grid.ofRows
private theorem box12133_4_gram6_run0_eq : (box12133_4_gram5_left.bind (run row12133Orientation.signs 18 0x87a1a871a87387a1a87387a1a320a87387a132404210a8732130a3203240431042104081)) = box12133_4_gram6_run0 := by decide +kernel

private theorem box12133_4_gram6_run : box12133_4_gram5_left.bind (run row12133Orientation.signs 18 0x87a1a871a87387a1a87387a1a320a87387a132404210a8732130a3203240431042104081) = box12133_4_gram6_run0 :=
  box12133_4_gram6_run0_eq

def box12133_4_gram6 : Tree 12 := .close 18 0x87a1a871a87387a1a87387a1a320a87387a132404210a8732130a3203240431042104081
private theorem box12133_4_gram6_checked : box12133_4_gram6.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box12133_4_gram6_run (by decide +kernel)

private def box12133_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram5_right.bind (run row12133Orientation.signs 12 0x10a881a780a5a08587a3a87387a1a381a081a871a8418041))).map Grid.toRows)
private def box12133_4_gram7_run0 : Option (Grid 12) := box12133_4_gram7_run0Rows.map Grid.ofRows
private theorem box12133_4_gram7_run0_eq : (box12133_4_gram5_right.bind (run row12133Orientation.signs 12 0x10a881a780a5a08587a3a87387a1a381a081a871a8418041)) = box12133_4_gram7_run0 := by decide +kernel

private theorem box12133_4_gram7_run : box12133_4_gram5_right.bind (run row12133Orientation.signs 12 0x10a881a780a5a08587a3a87387a1a381a081a871a8418041) = box12133_4_gram7_run0 :=
  box12133_4_gram7_run0_eq

def box12133_4_gram7 : Tree 12 := .close 12 0x10a881a780a5a08587a3a87387a1a381a081a871a8418041
private theorem box12133_4_gram7_checked : box12133_4_gram7.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram5_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram7_run (by decide +kernel)

def box12133_4_gram5 : Tree 12 := .split 6 0x87a1a850a320a081a8418731 4 8 (56947844126972) box12133_4_gram6 box12133_4_gram7
private theorem box12133_4_gram5_checked : box12133_4_gram5.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram4_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram5_run box12133_4_gram5_left_eq box12133_4_gram5_right_eq box12133_4_gram6_checked box12133_4_gram7_checked

private def box12133_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram4_right.bind (run row12133Orientation.signs 2 0x40818731))).map Grid.toRows)
private def box12133_4_gram8_run0 : Option (Grid 12) := box12133_4_gram8_run0Rows.map Grid.ofRows
private theorem box12133_4_gram8_run0_eq : (box12133_4_gram4_right.bind (run row12133Orientation.signs 2 0x40818731)) = box12133_4_gram8_run0 := by decide +kernel

private theorem box12133_4_gram8_run : box12133_4_gram4_right.bind (run row12133Orientation.signs 2 0x40818731) = box12133_4_gram8_run0 :=
  box12133_4_gram8_run0_eq

private def box12133_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram8_run0 0 0 4 8 (56947844126972) false).map Grid.toRows)
private def box12133_4_gram8_left : Option (Grid 12) := box12133_4_gram8_leftRows.map Grid.ofRows
private theorem box12133_4_gram8_left_eq : splitChild? row12133Orientation.signs box12133_4_gram8_run0 0 0 4 8 (56947844126972) false = box12133_4_gram8_left := by decide +kernel

private def box12133_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram8_run0 0 0 4 8 (56947844126972) true).map Grid.toRows)
private def box12133_4_gram8_right : Option (Grid 12) := box12133_4_gram8_rightRows.map Grid.ofRows
private theorem box12133_4_gram8_right_eq : splitChild? row12133Orientation.signs box12133_4_gram8_run0 0 0 4 8 (56947844126972) true = box12133_4_gram8_right := by decide +kernel

private def box12133_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram8_left.bind (run row12133Orientation.signs 2 0xb4984381))).map Grid.toRows)
private def box12133_4_gram9_run0 : Option (Grid 12) := box12133_4_gram9_run0Rows.map Grid.ofRows
private theorem box12133_4_gram9_run0_eq : (box12133_4_gram8_left.bind (run row12133Orientation.signs 2 0xb4984381)) = box12133_4_gram9_run0 := by decide +kernel

private theorem box12133_4_gram9_run : box12133_4_gram8_left.bind (run row12133Orientation.signs 2 0xb4984381) = box12133_4_gram9_run0 :=
  box12133_4_gram9_run0_eq

private def box12133_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram9_run0 0 0 1 10 (41371205271068) false).map Grid.toRows)
private def box12133_4_gram9_left : Option (Grid 12) := box12133_4_gram9_leftRows.map Grid.ofRows
private theorem box12133_4_gram9_left_eq : splitChild? row12133Orientation.signs box12133_4_gram9_run0 0 0 1 10 (41371205271068) false = box12133_4_gram9_left := by decide +kernel

private def box12133_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram9_run0 0 0 1 10 (41371205271068) true).map Grid.toRows)
private def box12133_4_gram9_right : Option (Grid 12) := box12133_4_gram9_rightRows.map Grid.ofRows
private theorem box12133_4_gram9_right_eq : splitChild? row12133Orientation.signs box12133_4_gram9_run0 0 0 1 10 (41371205271068) true = box12133_4_gram9_right := by decide +kernel

private def box12133_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram9_left.bind (run row12133Orientation.signs 13 0x3240421042a121303240421021303240421042a1a850a341a041))).map Grid.toRows)
private def box12133_4_gram10_run0 : Option (Grid 12) := box12133_4_gram10_run0Rows.map Grid.ofRows
private theorem box12133_4_gram10_run0_eq : (box12133_4_gram9_left.bind (run row12133Orientation.signs 13 0x3240421042a121303240421021303240421042a1a850a341a041)) = box12133_4_gram10_run0 := by decide +kernel

private theorem box12133_4_gram10_run : box12133_4_gram9_left.bind (run row12133Orientation.signs 13 0x3240421042a121303240421021303240421042a1a850a341a041) = box12133_4_gram10_run0 :=
  box12133_4_gram10_run0_eq

private def box12133_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram10_run0 0 0 1 8 (91174383340237) false).map Grid.toRows)
private def box12133_4_gram10_left : Option (Grid 12) := box12133_4_gram10_leftRows.map Grid.ofRows
private theorem box12133_4_gram10_left_eq : splitChild? row12133Orientation.signs box12133_4_gram10_run0 0 0 1 8 (91174383340237) false = box12133_4_gram10_left := by decide +kernel

private def box12133_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram10_run0 0 0 1 8 (91174383340237) true).map Grid.toRows)
private def box12133_4_gram10_right : Option (Grid 12) := box12133_4_gram10_rightRows.map Grid.ofRows
private theorem box12133_4_gram10_right_eq : splitChild? row12133Orientation.signs box12133_4_gram10_run0 0 0 1 8 (91174383340237) true = box12133_4_gram10_right := by decide +kernel

private def box12133_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram10_left.bind (run row12133Orientation.signs 24 0x21a7a285728442b37183a873827387a172a182403240a320a21042107483a87387a14381a0814081a841873180312130))).map Grid.toRows)
private def box12133_4_gram11_run0 : Option (Grid 12) := box12133_4_gram11_run0Rows.map Grid.ofRows
private theorem box12133_4_gram11_run0_eq : (box12133_4_gram10_left.bind (run row12133Orientation.signs 24 0x21a7a285728442b37183a873827387a172a182403240a320a21042107483a87387a14381a0814081a841873180312130)) = box12133_4_gram11_run0 := by decide +kernel

private theorem box12133_4_gram11_run : box12133_4_gram10_left.bind (run row12133Orientation.signs 24 0x21a7a285728442b37183a873827387a172a182403240a320a21042107483a87387a14381a0814081a841873180312130) = box12133_4_gram11_run0 :=
  box12133_4_gram11_run0_eq

def box12133_4_gram11 : Tree 12 := .close 24 0x21a7a285728442b37183a873827387a172a182403240a320a21042107483a87387a14381a0814081a841873180312130
private theorem box12133_4_gram11_checked : box12133_4_gram11.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram10_left = true :=
  Tree.checkToFrom_close_eq box12133_4_gram11_run (by decide +kernel)

private def box12133_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram10_right.bind (run row12133Orientation.signs 26 0xb098b0626032908190319180321090b89384b06260323240214021304320b08442b3b24332404210918490844381408180312130))).map Grid.toRows)
private def box12133_4_gram12_run0 : Option (Grid 12) := box12133_4_gram12_run0Rows.map Grid.ofRows
private theorem box12133_4_gram12_run0_eq : (box12133_4_gram10_right.bind (run row12133Orientation.signs 26 0xb098b0626032908190319180321090b89384b06260323240214021304320b08442b3b24332404210918490844381408180312130)) = box12133_4_gram12_run0 := by decide +kernel

private theorem box12133_4_gram12_run : box12133_4_gram10_right.bind (run row12133Orientation.signs 26 0xb098b0626032908190319180321090b89384b06260323240214021304320b08442b3b24332404210918490844381408180312130) = box12133_4_gram12_run0 :=
  box12133_4_gram12_run0_eq

def box12133_4_gram12 : Tree 12 := .close 26 0xb098b0626032908190319180321090b89384b06260323240214021304320b08442b3b24332404210918490844381408180312130
private theorem box12133_4_gram12_checked : box12133_4_gram12.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram10_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram12_run (by decide +kernel)

def box12133_4_gram10 : Tree 12 := .split 13 0x3240421042a121303240421021303240421042a1a850a341a041 1 8 (91174383340237) box12133_4_gram11 box12133_4_gram12
private theorem box12133_4_gram10_checked : box12133_4_gram10.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram9_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram10_run box12133_4_gram10_left_eq box12133_4_gram10_right_eq box12133_4_gram11_checked box12133_4_gram12_checked

private theorem box12133_4_gram13_run : box12133_4_gram9_right.bind (run row12133Orientation.signs 0 0x0) = box12133_4_gram9_right :=
  run_from_zero row12133Orientation.signs 0 box12133_4_gram9_right

private def box12133_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram9_right 0 0 1 8 (91174383340237) false).map Grid.toRows)
private def box12133_4_gram13_left : Option (Grid 12) := box12133_4_gram13_leftRows.map Grid.ofRows
private theorem box12133_4_gram13_left_eq : splitChild? row12133Orientation.signs box12133_4_gram9_right 0 0 1 8 (91174383340237) false = box12133_4_gram13_left := by decide +kernel

private def box12133_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram9_right 0 0 1 8 (91174383340237) true).map Grid.toRows)
private def box12133_4_gram13_right : Option (Grid 12) := box12133_4_gram13_rightRows.map Grid.ofRows
private theorem box12133_4_gram13_right_eq : splitChild? row12133Orientation.signs box12133_4_gram9_right 0 0 1 8 (91174383340237) true = box12133_4_gram13_right := by decide +kernel

private def box12133_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram13_left.bind (run row12133Orientation.signs 32 0xb3212130321021b8b1a2ba71b19891a2b762b2a172a1213092b8b19872b6a28591a2b762b2a192a182403240421092b8b19891a2b2a172a142a1213092b8a285824032404210b2a142a12130ba85a285ba81b580824032404210b19882a5a984b184b08442a143814081a871a84187318031))).map Grid.toRows)
private def box12133_4_gram14_run0 : Option (Grid 12) := box12133_4_gram14_run0Rows.map Grid.ofRows
private theorem box12133_4_gram14_run0_eq : (box12133_4_gram13_left.bind (run row12133Orientation.signs 32 0xb3212130321021b8b1a2ba71b19891a2b762b2a172a1213092b8b19872b6a28591a2b762b2a192a182403240421092b8b19891a2b2a172a142a1213092b8a285824032404210b2a142a12130ba85a285ba81b580824032404210b19882a5a984b184b08442a143814081a871a84187318031)) = box12133_4_gram14_run0 := by decide +kernel

private def box12133_4_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram14_run0.bind (run row12133Orientation.signs 25 0xb3212130321021b8b1a2ba71b19891a2b762b2a172a1213092b8b19872b6a28591a2b762b2a192a182403240421092b8b198))).map Grid.toRows)
private def box12133_4_gram14_run32 : Option (Grid 12) := box12133_4_gram14_run32Rows.map Grid.ofRows
private theorem box12133_4_gram14_run32_eq : (box12133_4_gram14_run0.bind (run row12133Orientation.signs 25 0xb3212130321021b8b1a2ba71b19891a2b762b2a172a1213092b8b19872b6a28591a2b762b2a192a182403240421092b8b198)) = box12133_4_gram14_run32 := by decide +kernel

private theorem box12133_4_gram14_run : box12133_4_gram13_left.bind (run row12133Orientation.signs 57 0xb3212130321021b8b1a2ba71b19891a2b762b2a172a1213092b8b19872b6a28591a2b762b2a192a182403240421092b8b19891a2b2a172a142a1213092b8a285824032404210b2a142a12130ba85a285ba81b580824032404210b19882a5a984b184b08442a143814081a871a84187318031) = box12133_4_gram14_run32 :=
  run_from_eq row12133Orientation.signs 32 25 0xb3212130321021b8b1a2ba71b19891a2b762b2a172a1213092b8b19872b6a28591a2b762b2a192a182403240421092b8b19891a2b2a172a142a1213092b8a285824032404210b2a142a12130ba85a285ba81b580824032404210b19882a5a984b184b08442a143814081a871a84187318031 box12133_4_gram14_run0_eq (box12133_4_gram14_run32_eq)

def box12133_4_gram14 : Tree 12 := .close 57 0xb3212130321021b8b1a2ba71b19891a2b762b2a172a1213092b8b19872b6a28591a2b762b2a192a182403240421092b8b19891a2b2a172a142a1213092b8a285824032404210b2a142a12130ba85a285ba81b580824032404210b19882a5a984b184b08442a143814081a871a84187318031
private theorem box12133_4_gram14_checked : box12133_4_gram14.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box12133_4_gram14_run (by decide +kernel)

private def box12133_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram13_right.bind (run row12133Orientation.signs 9 0xb58032404210b1989184b084438140818031))).map Grid.toRows)
private def box12133_4_gram15_run0 : Option (Grid 12) := box12133_4_gram15_run0Rows.map Grid.ofRows
private theorem box12133_4_gram15_run0_eq : (box12133_4_gram13_right.bind (run row12133Orientation.signs 9 0xb58032404210b1989184b084438140818031)) = box12133_4_gram15_run0 := by decide +kernel

private theorem box12133_4_gram15_run : box12133_4_gram13_right.bind (run row12133Orientation.signs 9 0xb58032404210b1989184b084438140818031) = box12133_4_gram15_run0 :=
  box12133_4_gram15_run0_eq

private def box12133_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram15_run0 0 0 4 8 (37426392027441) false).map Grid.toRows)
private def box12133_4_gram15_left : Option (Grid 12) := box12133_4_gram15_leftRows.map Grid.ofRows
private theorem box12133_4_gram15_left_eq : splitChild? row12133Orientation.signs box12133_4_gram15_run0 0 0 4 8 (37426392027441) false = box12133_4_gram15_left := by decide +kernel

private def box12133_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram15_run0 0 0 4 8 (37426392027441) true).map Grid.toRows)
private def box12133_4_gram15_right : Option (Grid 12) := box12133_4_gram15_rightRows.map Grid.ofRows
private theorem box12133_4_gram15_right_eq : splitChild? row12133Orientation.signs box12133_4_gram15_run0 0 0 4 8 (37426392027441) true = box12133_4_gram15_right := by decide +kernel

private def box12133_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram15_left.bind (run row12133Orientation.signs 32 0xa285b76282403240421072b6b762b2a172a142a1213072b6a285b2a1824032404210ba8542a1b5802130b0843240b498b398b198a28593849184804342a1ba814381a84182402130))).map Grid.toRows)
private def box12133_4_gram16_run0 : Option (Grid 12) := box12133_4_gram16_run0Rows.map Grid.ofRows
private theorem box12133_4_gram16_run0_eq : (box12133_4_gram15_left.bind (run row12133Orientation.signs 32 0xa285b76282403240421072b6b762b2a172a142a1213072b6a285b2a1824032404210ba8542a1b5802130b0843240b498b398b198a28593849184804342a1ba814381a84182402130)) = box12133_4_gram16_run0 := by decide +kernel

private def box12133_4_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram16_run0.bind (run row12133Orientation.signs 4 0xa285b76282403240))).map Grid.toRows)
private def box12133_4_gram16_run32 : Option (Grid 12) := box12133_4_gram16_run32Rows.map Grid.ofRows
private theorem box12133_4_gram16_run32_eq : (box12133_4_gram16_run0.bind (run row12133Orientation.signs 4 0xa285b76282403240)) = box12133_4_gram16_run32 := by decide +kernel

private theorem box12133_4_gram16_run : box12133_4_gram15_left.bind (run row12133Orientation.signs 36 0xa285b76282403240421072b6b762b2a172a142a1213072b6a285b2a1824032404210ba8542a1b5802130b0843240b498b398b198a28593849184804342a1ba814381a84182402130) = box12133_4_gram16_run32 :=
  run_from_eq row12133Orientation.signs 32 4 0xa285b76282403240421072b6b762b2a172a142a1213072b6a285b2a1824032404210ba8542a1b5802130b0843240b498b398b198a28593849184804342a1ba814381a84182402130 box12133_4_gram16_run0_eq (box12133_4_gram16_run32_eq)

private def box12133_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram16_run32 0 0 1 10 (53104337942647) false).map Grid.toRows)
private def box12133_4_gram16_left : Option (Grid 12) := box12133_4_gram16_leftRows.map Grid.ofRows
private theorem box12133_4_gram16_left_eq : splitChild? row12133Orientation.signs box12133_4_gram16_run32 0 0 1 10 (53104337942647) false = box12133_4_gram16_left := by decide +kernel

private def box12133_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram16_run32 0 0 1 10 (53104337942647) true).map Grid.toRows)
private def box12133_4_gram16_right : Option (Grid 12) := box12133_4_gram16_rightRows.map Grid.ofRows
private theorem box12133_4_gram16_right_eq : splitChild? row12133Orientation.signs box12133_4_gram16_run32 0 0 1 10 (53104337942647) true = box12133_4_gram16_right := by decide +kernel

private def box12133_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram16_left.bind (run row12133Orientation.signs 8 0xb3212130321021baba85b1a2ba71a841))).map Grid.toRows)
private def box12133_4_gram17_run0 : Option (Grid 12) := box12133_4_gram17_run0Rows.map Grid.ofRows
private theorem box12133_4_gram17_run0_eq : (box12133_4_gram16_left.bind (run row12133Orientation.signs 8 0xb3212130321021baba85b1a2ba71a841)) = box12133_4_gram17_run0 := by decide +kernel

private theorem box12133_4_gram17_run : box12133_4_gram16_left.bind (run row12133Orientation.signs 8 0xb3212130321021baba85b1a2ba71a841) = box12133_4_gram17_run0 :=
  box12133_4_gram17_run0_eq

def box12133_4_gram17 : Tree 12 := .close 8 0xb3212130321021baba85b1a2ba71a841
private theorem box12133_4_gram17_checked : box12133_4_gram17.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram16_left = true :=
  Tree.checkToFrom_close_eq box12133_4_gram17_run (by decide +kernel)

private def box12133_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram16_right.bind (run row12133Orientation.signs 23 0xb13232b1b2a1ba71b731b321324021304210321021a992b842b891b882a5ba85a285b1a2b2a1ba81a941a8412130))).map Grid.toRows)
private def box12133_4_gram18_run0 : Option (Grid 12) := box12133_4_gram18_run0Rows.map Grid.ofRows
private theorem box12133_4_gram18_run0_eq : (box12133_4_gram16_right.bind (run row12133Orientation.signs 23 0xb13232b1b2a1ba71b731b321324021304210321021a992b842b891b882a5ba85a285b1a2b2a1ba81a941a8412130)) = box12133_4_gram18_run0 := by decide +kernel

private theorem box12133_4_gram18_run : box12133_4_gram16_right.bind (run row12133Orientation.signs 23 0xb13232b1b2a1ba71b731b321324021304210321021a992b842b891b882a5ba85a285b1a2b2a1ba81a941a8412130) = box12133_4_gram18_run0 :=
  box12133_4_gram18_run0_eq

def box12133_4_gram18 : Tree 12 := .close 23 0xb13232b1b2a1ba71b731b321324021304210321021a992b842b891b882a5ba85a285b1a2b2a1ba81a941a8412130
private theorem box12133_4_gram18_checked : box12133_4_gram18.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram16_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram18_run (by decide +kernel)

def box12133_4_gram16 : Tree 12 := .split 36 0xa285b76282403240421072b6b762b2a172a142a1213072b6a285b2a1824032404210ba8542a1b5802130b0843240b498b398b198a28593849184804342a1ba814381a84182402130 1 10 (53104337942647) box12133_4_gram17 box12133_4_gram18
private theorem box12133_4_gram16_checked : box12133_4_gram16.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram15_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram16_run box12133_4_gram16_left_eq box12133_4_gram16_right_eq box12133_4_gram17_checked box12133_4_gram18_checked

private def box12133_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram15_right.bind (run row12133Orientation.signs 19 0x321021b772b632b4b384b243b7a1ba81b73132404210b498b198ba85918443814081a8412130))).map Grid.toRows)
private def box12133_4_gram19_run0 : Option (Grid 12) := box12133_4_gram19_run0Rows.map Grid.ofRows
private theorem box12133_4_gram19_run0_eq : (box12133_4_gram15_right.bind (run row12133Orientation.signs 19 0x321021b772b632b4b384b243b7a1ba81b73132404210b498b198ba85918443814081a8412130)) = box12133_4_gram19_run0 := by decide +kernel

private theorem box12133_4_gram19_run : box12133_4_gram15_right.bind (run row12133Orientation.signs 19 0x321021b772b632b4b384b243b7a1ba81b73132404210b498b198ba85918443814081a8412130) = box12133_4_gram19_run0 :=
  box12133_4_gram19_run0_eq

def box12133_4_gram19 : Tree 12 := .close 19 0x321021b772b632b4b384b243b7a1ba81b73132404210b498b198ba85918443814081a8412130
private theorem box12133_4_gram19_checked : box12133_4_gram19.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram15_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram19_run (by decide +kernel)

def box12133_4_gram15 : Tree 12 := .split 9 0xb58032404210b1989184b084438140818031 4 8 (37426392027441) box12133_4_gram16 box12133_4_gram19
private theorem box12133_4_gram15_checked : box12133_4_gram15.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram13_right = true :=
  Tree.checkToFrom_split_eq box12133_4_gram15_run box12133_4_gram15_left_eq box12133_4_gram15_right_eq box12133_4_gram16_checked box12133_4_gram19_checked

def box12133_4_gram13 : Tree 12 := .split 0 0x0 1 8 (91174383340237) box12133_4_gram14 box12133_4_gram15
private theorem box12133_4_gram13_checked : box12133_4_gram13.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram9_right = true :=
  Tree.checkToFrom_split_eq box12133_4_gram13_run box12133_4_gram13_left_eq box12133_4_gram13_right_eq box12133_4_gram14_checked box12133_4_gram15_checked

def box12133_4_gram9 : Tree 12 := .split 2 0xb4984381 1 10 (41371205271068) box12133_4_gram10 box12133_4_gram13
private theorem box12133_4_gram9_checked : box12133_4_gram9.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram8_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram9_run box12133_4_gram9_left_eq box12133_4_gram9_right_eq box12133_4_gram10_checked box12133_4_gram13_checked

private def box12133_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram8_right.bind (run row12133Orientation.signs 12 0xba84b731a850b184a04190414310b498b198918443814081))).map Grid.toRows)
private def box12133_4_gram20_run0 : Option (Grid 12) := box12133_4_gram20_run0Rows.map Grid.ofRows
private theorem box12133_4_gram20_run0_eq : (box12133_4_gram8_right.bind (run row12133Orientation.signs 12 0xba84b731a850b184a04190414310b498b198918443814081)) = box12133_4_gram20_run0 := by decide +kernel

private theorem box12133_4_gram20_run : box12133_4_gram8_right.bind (run row12133Orientation.signs 12 0xba84b731a850b184a04190414310b498b198918443814081) = box12133_4_gram20_run0 :=
  box12133_4_gram20_run0_eq

private def box12133_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram20_run0 0 0 1 10 (41371205271068) false).map Grid.toRows)
private def box12133_4_gram20_left : Option (Grid 12) := box12133_4_gram20_leftRows.map Grid.ofRows
private theorem box12133_4_gram20_left_eq : splitChild? row12133Orientation.signs box12133_4_gram20_run0 0 0 1 10 (41371205271068) false = box12133_4_gram20_left := by decide +kernel

private def box12133_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram20_run0 0 0 1 10 (41371205271068) true).map Grid.toRows)
private def box12133_4_gram20_right : Option (Grid 12) := box12133_4_gram20_rightRows.map Grid.ofRows
private theorem box12133_4_gram20_right_eq : splitChild? row12133Orientation.signs box12133_4_gram20_run0 0 0 1 10 (41371205271068) true = box12133_4_gram20_right := by decide +kernel

private def box12133_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram20_left.bind (run row12133Orientation.signs 11 0x81a787b4b78471b37483718374b1b7a187a1ba41a841))).map Grid.toRows)
private def box12133_4_gram21_run0 : Option (Grid 12) := box12133_4_gram21_run0Rows.map Grid.ofRows
private theorem box12133_4_gram21_run0_eq : (box12133_4_gram20_left.bind (run row12133Orientation.signs 11 0x81a787b4b78471b37483718374b1b7a187a1ba41a841)) = box12133_4_gram21_run0 := by decide +kernel

private theorem box12133_4_gram21_run : box12133_4_gram20_left.bind (run row12133Orientation.signs 11 0x81a787b4b78471b37483718374b1b7a187a1ba41a841) = box12133_4_gram21_run0 :=
  box12133_4_gram21_run0_eq

def box12133_4_gram21 : Tree 12 := .close 11 0x81a787b4b78471b37483718374b1b7a187a1ba41a841
private theorem box12133_4_gram21_checked : box12133_4_gram21.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram20_left = true :=
  Tree.checkToFrom_close_eq box12133_4_gram21_run (by decide +kernel)

private def box12133_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram20_right.bind (run row12133Orientation.signs 9 0x3240421042a12130324042a1213032404210))).map Grid.toRows)
private def box12133_4_gram22_run0 : Option (Grid 12) := box12133_4_gram22_run0Rows.map Grid.ofRows
private theorem box12133_4_gram22_run0_eq : (box12133_4_gram20_right.bind (run row12133Orientation.signs 9 0x3240421042a12130324042a1213032404210)) = box12133_4_gram22_run0 := by decide +kernel

private theorem box12133_4_gram22_run : box12133_4_gram20_right.bind (run row12133Orientation.signs 9 0x3240421042a12130324042a1213032404210) = box12133_4_gram22_run0 :=
  box12133_4_gram22_run0_eq

private def box12133_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram22_run0 0 0 1 8 (91174383340237) false).map Grid.toRows)
private def box12133_4_gram22_left : Option (Grid 12) := box12133_4_gram22_leftRows.map Grid.ofRows
private theorem box12133_4_gram22_left_eq : splitChild? row12133Orientation.signs box12133_4_gram22_run0 0 0 1 8 (91174383340237) false = box12133_4_gram22_left := by decide +kernel

private def box12133_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram22_run0 0 0 1 8 (91174383340237) true).map Grid.toRows)
private def box12133_4_gram22_right : Option (Grid 12) := box12133_4_gram22_rightRows.map Grid.ofRows
private theorem box12133_4_gram22_right_eq : splitChild? row12133Orientation.signs box12133_4_gram22_run0 0 0 1 8 (91174383340237) true = box12133_4_gram22_right := by decide +kernel

private def box12133_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram22_left.bind (run row12133Orientation.signs 8 0x81a787b47483a87387a1a3814381a841))).map Grid.toRows)
private def box12133_4_gram23_run0 : Option (Grid 12) := box12133_4_gram23_run0Rows.map Grid.ofRows
private theorem box12133_4_gram23_run0_eq : (box12133_4_gram22_left.bind (run row12133Orientation.signs 8 0x81a787b47483a87387a1a3814381a841)) = box12133_4_gram23_run0 := by decide +kernel

private theorem box12133_4_gram23_run : box12133_4_gram22_left.bind (run row12133Orientation.signs 8 0x81a787b47483a87387a1a3814381a841) = box12133_4_gram23_run0 :=
  box12133_4_gram23_run0_eq

def box12133_4_gram23 : Tree 12 := .close 8 0x81a787b47483a87387a1a3814381a841
private theorem box12133_4_gram23_checked : box12133_4_gram23.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram22_left = true :=
  Tree.checkToFrom_close_eq box12133_4_gram23_run (by decide +kernel)

private def box12133_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram22_right.bind (run row12133Orientation.signs 32 0xb2a1ba71a251ba21b721518051402130a21054b8b598519872b6ba8532b4b243a041b731b580958032404210b1985098b3849184b084908442a143814081a84180312130))).map Grid.toRows)
private def box12133_4_gram24_run0 : Option (Grid 12) := box12133_4_gram24_run0Rows.map Grid.ofRows
private theorem box12133_4_gram24_run0_eq : (box12133_4_gram22_right.bind (run row12133Orientation.signs 32 0xb2a1ba71a251ba21b721518051402130a21054b8b598519872b6ba8532b4b243a041b731b580958032404210b1985098b3849184b084908442a143814081a84180312130)) = box12133_4_gram24_run0 := by decide +kernel

private def box12133_4_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram24_run0.bind (run row12133Orientation.signs 2 0xb2a1ba71))).map Grid.toRows)
private def box12133_4_gram24_run32 : Option (Grid 12) := box12133_4_gram24_run32Rows.map Grid.ofRows
private theorem box12133_4_gram24_run32_eq : (box12133_4_gram24_run0.bind (run row12133Orientation.signs 2 0xb2a1ba71)) = box12133_4_gram24_run32 := by decide +kernel

private theorem box12133_4_gram24_run : box12133_4_gram22_right.bind (run row12133Orientation.signs 34 0xb2a1ba71a251ba21b721518051402130a21054b8b598519872b6ba8532b4b243a041b731b580958032404210b1985098b3849184b084908442a143814081a84180312130) = box12133_4_gram24_run32 :=
  run_from_eq row12133Orientation.signs 32 2 0xb2a1ba71a251ba21b721518051402130a21054b8b598519872b6ba8532b4b243a041b731b580958032404210b1985098b3849184b084908442a143814081a84180312130 box12133_4_gram24_run0_eq (box12133_4_gram24_run32_eq)

def box12133_4_gram24 : Tree 12 := .close 34 0xb2a1ba71a251ba21b721518051402130a21054b8b598519872b6ba8532b4b243a041b731b580958032404210b1985098b3849184b084908442a143814081a84180312130
private theorem box12133_4_gram24_checked : box12133_4_gram24.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram22_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram24_run (by decide +kernel)

def box12133_4_gram22 : Tree 12 := .split 9 0x3240421042a12130324042a1213032404210 1 8 (91174383340237) box12133_4_gram23 box12133_4_gram24
private theorem box12133_4_gram22_checked : box12133_4_gram22.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram20_right = true :=
  Tree.checkToFrom_split_eq box12133_4_gram22_run box12133_4_gram22_left_eq box12133_4_gram22_right_eq box12133_4_gram23_checked box12133_4_gram24_checked

def box12133_4_gram20 : Tree 12 := .split 12 0xba84b731a850b184a04190414310b498b198918443814081 1 10 (41371205271068) box12133_4_gram21 box12133_4_gram22
private theorem box12133_4_gram20_checked : box12133_4_gram20.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram8_right = true :=
  Tree.checkToFrom_split_eq box12133_4_gram20_run box12133_4_gram20_left_eq box12133_4_gram20_right_eq box12133_4_gram21_checked box12133_4_gram22_checked

def box12133_4_gram8 : Tree 12 := .split 2 0x40818731 4 8 (56947844126972) box12133_4_gram9 box12133_4_gram20
private theorem box12133_4_gram8_checked : box12133_4_gram8.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box12133_4_gram8_run box12133_4_gram8_left_eq box12133_4_gram8_right_eq box12133_4_gram9_checked box12133_4_gram20_checked

def box12133_4_gram4 : Tree 12 := .split 2 0x42a1a041 1 8 (68282247473649) box12133_4_gram5 box12133_4_gram8
theorem box12133_4_gram4_checked : box12133_4_gram4.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram3_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram4_run box12133_4_gram4_left_eq box12133_4_gram4_right_eq box12133_4_gram5_checked box12133_4_gram8_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
