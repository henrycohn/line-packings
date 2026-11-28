module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box01.Bounds

/-! # Gram checks for row 12133 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram3_left.bind (run row12133Orientation.signs 2 0x42a1a041))).map Grid.toRows)
private def box12133_1_gram4_run0 : Option (Grid 12) := box12133_1_gram4_run0Rows.map Grid.ofRows
private theorem box12133_1_gram4_run0_eq : (box12133_1_gram3_left.bind (run row12133Orientation.signs 2 0x42a1a041)) = box12133_1_gram4_run0 := by decide +kernel

private theorem box12133_1_gram4_run : box12133_1_gram3_left.bind (run row12133Orientation.signs 2 0x42a1a041) = box12133_1_gram4_run0 :=
  box12133_1_gram4_run0_eq

private def box12133_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram4_run0 0 0 1 8 (65744366799136) false).map Grid.toRows)
private def box12133_1_gram4_left : Option (Grid 12) := box12133_1_gram4_leftRows.map Grid.ofRows
private theorem box12133_1_gram4_left_eq : splitChild? row12133Orientation.signs box12133_1_gram4_run0 0 0 1 8 (65744366799136) false = box12133_1_gram4_left := by decide +kernel

private def box12133_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram4_run0 0 0 1 8 (65744366799136) true).map Grid.toRows)
private def box12133_1_gram4_right : Option (Grid 12) := box12133_1_gram4_rightRows.map Grid.ofRows
private theorem box12133_1_gram4_right_eq : splitChild? row12133Orientation.signs box12133_1_gram4_run0 0 0 1 8 (65744366799136) true = box12133_1_gram4_right := by decide +kernel

private def box12133_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram4_left.bind (run row12133Orientation.signs 4 0xa320a081a8418731))).map Grid.toRows)
private def box12133_1_gram5_run0 : Option (Grid 12) := box12133_1_gram5_run0Rows.map Grid.ofRows
private theorem box12133_1_gram5_run0_eq : (box12133_1_gram4_left.bind (run row12133Orientation.signs 4 0xa320a081a8418731)) = box12133_1_gram5_run0 := by decide +kernel

private theorem box12133_1_gram5_run : box12133_1_gram4_left.bind (run row12133Orientation.signs 4 0xa320a081a8418731) = box12133_1_gram5_run0 :=
  box12133_1_gram5_run0_eq

private def box12133_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram5_run0 0 0 4 8 (54160013638720) false).map Grid.toRows)
private def box12133_1_gram5_left : Option (Grid 12) := box12133_1_gram5_leftRows.map Grid.ofRows
private theorem box12133_1_gram5_left_eq : splitChild? row12133Orientation.signs box12133_1_gram5_run0 0 0 4 8 (54160013638720) false = box12133_1_gram5_left := by decide +kernel

private def box12133_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram5_run0 0 0 4 8 (54160013638720) true).map Grid.toRows)
private def box12133_1_gram5_right : Option (Grid 12) := box12133_1_gram5_rightRows.map Grid.ofRows
private theorem box12133_1_gram5_right_eq : splitChild? row12133Orientation.signs box12133_1_gram5_run0 0 0 4 8 (54160013638720) true = box12133_1_gram5_right := by decide +kernel

private def box12133_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram5_left.bind (run row12133Orientation.signs 10 0x87a1a871a87387a1a873a3203240431042104081))).map Grid.toRows)
private def box12133_1_gram6_run0 : Option (Grid 12) := box12133_1_gram6_run0Rows.map Grid.ofRows
private theorem box12133_1_gram6_run0_eq : (box12133_1_gram5_left.bind (run row12133Orientation.signs 10 0x87a1a871a87387a1a873a3203240431042104081)) = box12133_1_gram6_run0 := by decide +kernel

private theorem box12133_1_gram6_run : box12133_1_gram5_left.bind (run row12133Orientation.signs 10 0x87a1a871a87387a1a873a3203240431042104081) = box12133_1_gram6_run0 :=
  box12133_1_gram6_run0_eq

def box12133_1_gram6 : Tree 12 := .close 10 0x87a1a871a87387a1a873a3203240431042104081
private theorem box12133_1_gram6_checked : box12133_1_gram6.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram5_left = true :=
  Tree.checkToFrom_close_eq box12133_1_gram6_run (by decide +kernel)

private def box12133_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram5_right.bind (run row12133Orientation.signs 5 0xa87387a1a381a871a841))).map Grid.toRows)
private def box12133_1_gram7_run0 : Option (Grid 12) := box12133_1_gram7_run0Rows.map Grid.ofRows
private theorem box12133_1_gram7_run0_eq : (box12133_1_gram5_right.bind (run row12133Orientation.signs 5 0xa87387a1a381a871a841)) = box12133_1_gram7_run0 := by decide +kernel

private theorem box12133_1_gram7_run : box12133_1_gram5_right.bind (run row12133Orientation.signs 5 0xa87387a1a381a871a841) = box12133_1_gram7_run0 :=
  box12133_1_gram7_run0_eq

def box12133_1_gram7 : Tree 12 := .close 5 0xa87387a1a381a871a841
private theorem box12133_1_gram7_checked : box12133_1_gram7.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram5_right = true :=
  Tree.checkToFrom_close_eq box12133_1_gram7_run (by decide +kernel)

def box12133_1_gram5 : Tree 12 := .split 4 0xa320a081a8418731 4 8 (54160013638720) box12133_1_gram6 box12133_1_gram7
private theorem box12133_1_gram5_checked : box12133_1_gram5.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram4_left = true :=
  Tree.checkToFrom_split_eq box12133_1_gram5_run box12133_1_gram5_left_eq box12133_1_gram5_right_eq box12133_1_gram6_checked box12133_1_gram7_checked

private def box12133_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram4_right.bind (run row12133Orientation.signs 2 0x40818731))).map Grid.toRows)
private def box12133_1_gram8_run0 : Option (Grid 12) := box12133_1_gram8_run0Rows.map Grid.ofRows
private theorem box12133_1_gram8_run0_eq : (box12133_1_gram4_right.bind (run row12133Orientation.signs 2 0x40818731)) = box12133_1_gram8_run0 := by decide +kernel

private theorem box12133_1_gram8_run : box12133_1_gram4_right.bind (run row12133Orientation.signs 2 0x40818731) = box12133_1_gram8_run0 :=
  box12133_1_gram8_run0_eq

private def box12133_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram8_run0 0 0 4 8 (54160013638720) false).map Grid.toRows)
private def box12133_1_gram8_left : Option (Grid 12) := box12133_1_gram8_leftRows.map Grid.ofRows
private theorem box12133_1_gram8_left_eq : splitChild? row12133Orientation.signs box12133_1_gram8_run0 0 0 4 8 (54160013638720) false = box12133_1_gram8_left := by decide +kernel

private def box12133_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram8_run0 0 0 4 8 (54160013638720) true).map Grid.toRows)
private def box12133_1_gram8_right : Option (Grid 12) := box12133_1_gram8_rightRows.map Grid.ofRows
private theorem box12133_1_gram8_right_eq : splitChild? row12133Orientation.signs box12133_1_gram8_run0 0 0 4 8 (54160013638720) true = box12133_1_gram8_right := by decide +kernel

private def box12133_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram8_left.bind (run row12133Orientation.signs 2 0xb4984381))).map Grid.toRows)
private def box12133_1_gram9_run0 : Option (Grid 12) := box12133_1_gram9_run0Rows.map Grid.ofRows
private theorem box12133_1_gram9_run0_eq : (box12133_1_gram8_left.bind (run row12133Orientation.signs 2 0xb4984381)) = box12133_1_gram9_run0 := by decide +kernel

private theorem box12133_1_gram9_run : box12133_1_gram8_left.bind (run row12133Orientation.signs 2 0xb4984381) = box12133_1_gram9_run0 :=
  box12133_1_gram9_run0_eq

private def box12133_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram9_run0 0 0 1 10 (38411486819982) false).map Grid.toRows)
private def box12133_1_gram9_left : Option (Grid 12) := box12133_1_gram9_leftRows.map Grid.ofRows
private theorem box12133_1_gram9_left_eq : splitChild? row12133Orientation.signs box12133_1_gram9_run0 0 0 1 10 (38411486819982) false = box12133_1_gram9_left := by decide +kernel

private def box12133_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram9_run0 0 0 1 10 (38411486819982) true).map Grid.toRows)
private def box12133_1_gram9_right : Option (Grid 12) := box12133_1_gram9_rightRows.map Grid.ofRows
private theorem box12133_1_gram9_right_eq : splitChild? row12133Orientation.signs box12133_1_gram9_run0 0 0 1 10 (38411486819982) true = box12133_1_gram9_right := by decide +kernel

private def box12133_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram9_left.bind (run row12133Orientation.signs 16 0x3240421042a121303240421021303240421021303240421042a1a850a341a041))).map Grid.toRows)
private def box12133_1_gram10_run0 : Option (Grid 12) := box12133_1_gram10_run0Rows.map Grid.ofRows
private theorem box12133_1_gram10_run0_eq : (box12133_1_gram9_left.bind (run row12133Orientation.signs 16 0x3240421042a121303240421021303240421021303240421042a1a850a341a041)) = box12133_1_gram10_run0 := by decide +kernel

private theorem box12133_1_gram10_run : box12133_1_gram9_left.bind (run row12133Orientation.signs 16 0x3240421042a121303240421021303240421021303240421042a1a850a341a041) = box12133_1_gram10_run0 :=
  box12133_1_gram10_run0_eq

private def box12133_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram10_run0 0 0 1 8 (88874764824676) false).map Grid.toRows)
private def box12133_1_gram10_left : Option (Grid 12) := box12133_1_gram10_leftRows.map Grid.ofRows
private theorem box12133_1_gram10_left_eq : splitChild? row12133Orientation.signs box12133_1_gram10_run0 0 0 1 8 (88874764824676) false = box12133_1_gram10_left := by decide +kernel

private def box12133_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram10_run0 0 0 1 8 (88874764824676) true).map Grid.toRows)
private def box12133_1_gram10_right : Option (Grid 12) := box12133_1_gram10_rightRows.map Grid.ofRows
private theorem box12133_1_gram10_right_eq : splitChild? row12133Orientation.signs box12133_1_gram10_run0 0 0 1 8 (88874764824676) true = box12133_1_gram10_right := by decide +kernel

private def box12133_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram10_left.bind (run row12133Orientation.signs 6 0x84a1a871a87387a1a8418731))).map Grid.toRows)
private def box12133_1_gram11_run0 : Option (Grid 12) := box12133_1_gram11_run0Rows.map Grid.ofRows
private theorem box12133_1_gram11_run0_eq : (box12133_1_gram10_left.bind (run row12133Orientation.signs 6 0x84a1a871a87387a1a8418731)) = box12133_1_gram11_run0 := by decide +kernel

private theorem box12133_1_gram11_run : box12133_1_gram10_left.bind (run row12133Orientation.signs 6 0x84a1a871a87387a1a8418731) = box12133_1_gram11_run0 :=
  box12133_1_gram11_run0_eq

def box12133_1_gram11 : Tree 12 := .close 6 0x84a1a871a87387a1a8418731
private theorem box12133_1_gram11_checked : box12133_1_gram11.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram10_left = true :=
  Tree.checkToFrom_close_eq box12133_1_gram11_run (by decide +kernel)

private def box12133_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram10_right.bind (run row12133Orientation.signs 24 0x80b990b8b0626032908191803240432090b842b3b243b0626032324042109184b084908442b3b2434381408180312130))).map Grid.toRows)
private def box12133_1_gram12_run0 : Option (Grid 12) := box12133_1_gram12_run0Rows.map Grid.ofRows
private theorem box12133_1_gram12_run0_eq : (box12133_1_gram10_right.bind (run row12133Orientation.signs 24 0x80b990b8b0626032908191803240432090b842b3b243b0626032324042109184b084908442b3b2434381408180312130)) = box12133_1_gram12_run0 := by decide +kernel

private theorem box12133_1_gram12_run : box12133_1_gram10_right.bind (run row12133Orientation.signs 24 0x80b990b8b0626032908191803240432090b842b3b243b0626032324042109184b084908442b3b2434381408180312130) = box12133_1_gram12_run0 :=
  box12133_1_gram12_run0_eq

def box12133_1_gram12 : Tree 12 := .close 24 0x80b990b8b0626032908191803240432090b842b3b243b0626032324042109184b084908442b3b2434381408180312130
private theorem box12133_1_gram12_checked : box12133_1_gram12.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram10_right = true :=
  Tree.checkToFrom_close_eq box12133_1_gram12_run (by decide +kernel)

def box12133_1_gram10 : Tree 12 := .split 16 0x3240421042a121303240421021303240421021303240421042a1a850a341a041 1 8 (88874764824676) box12133_1_gram11 box12133_1_gram12
private theorem box12133_1_gram10_checked : box12133_1_gram10.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram9_left = true :=
  Tree.checkToFrom_split_eq box12133_1_gram10_run box12133_1_gram10_left_eq box12133_1_gram10_right_eq box12133_1_gram11_checked box12133_1_gram12_checked

private def box12133_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram9_right.bind (run row12133Orientation.signs 10 0x3240421042a121303240421021303240421042a1))).map Grid.toRows)
private def box12133_1_gram13_run0 : Option (Grid 12) := box12133_1_gram13_run0Rows.map Grid.ofRows
private theorem box12133_1_gram13_run0_eq : (box12133_1_gram9_right.bind (run row12133Orientation.signs 10 0x3240421042a121303240421021303240421042a1)) = box12133_1_gram13_run0 := by decide +kernel

private theorem box12133_1_gram13_run : box12133_1_gram9_right.bind (run row12133Orientation.signs 10 0x3240421042a121303240421021303240421042a1) = box12133_1_gram13_run0 :=
  box12133_1_gram13_run0_eq

private def box12133_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram13_run0 0 0 1 8 (88874764824676) false).map Grid.toRows)
private def box12133_1_gram13_left : Option (Grid 12) := box12133_1_gram13_leftRows.map Grid.ofRows
private theorem box12133_1_gram13_left_eq : splitChild? row12133Orientation.signs box12133_1_gram13_run0 0 0 1 8 (88874764824676) false = box12133_1_gram13_left := by decide +kernel

private def box12133_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram13_run0 0 0 1 8 (88874764824676) true).map Grid.toRows)
private def box12133_1_gram13_right : Option (Grid 12) := box12133_1_gram13_rightRows.map Grid.ofRows
private theorem box12133_1_gram13_right_eq : splitChild? row12133Orientation.signs box12133_1_gram13_run0 0 0 1 8 (88874764824676) true = box12133_1_gram13_right := by decide +kernel

private def box12133_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram13_left.bind (run row12133Orientation.signs 32 0x321021a772b6a28532b442b321b371b2b1a2b762b432b2a172a142a14281ba71824021304210321021ba21a992b8b19872b691a2b762b2a172a142a1213092b872b6ba85a285b243ba81b580824032404210b19882a5a984b184b08442a143814081a871a841873180312130))).map Grid.toRows)
private def box12133_1_gram14_run0 : Option (Grid 12) := box12133_1_gram14_run0Rows.map Grid.ofRows
private theorem box12133_1_gram14_run0_eq : (box12133_1_gram13_left.bind (run row12133Orientation.signs 32 0x321021a772b6a28532b442b321b371b2b1a2b762b432b2a172a142a14281ba71824021304210321021ba21a992b8b19872b691a2b762b2a172a142a1213092b872b6ba85a285b243ba81b580824032404210b19882a5a984b184b08442a143814081a871a841873180312130)) = box12133_1_gram14_run0 := by decide +kernel

private def box12133_1_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram14_run0.bind (run row12133Orientation.signs 22 0x321021a772b6a28532b442b321b371b2b1a2b762b432b2a172a142a14281ba71824021304210321021ba21a9))).map Grid.toRows)
private def box12133_1_gram14_run32 : Option (Grid 12) := box12133_1_gram14_run32Rows.map Grid.ofRows
private theorem box12133_1_gram14_run32_eq : (box12133_1_gram14_run0.bind (run row12133Orientation.signs 22 0x321021a772b6a28532b442b321b371b2b1a2b762b432b2a172a142a14281ba71824021304210321021ba21a9)) = box12133_1_gram14_run32 := by decide +kernel

private theorem box12133_1_gram14_run : box12133_1_gram13_left.bind (run row12133Orientation.signs 54 0x321021a772b6a28532b442b321b371b2b1a2b762b432b2a172a142a14281ba71824021304210321021ba21a992b8b19872b691a2b762b2a172a142a1213092b872b6ba85a285b243ba81b580824032404210b19882a5a984b184b08442a143814081a871a841873180312130) = box12133_1_gram14_run32 :=
  run_from_eq row12133Orientation.signs 32 22 0x321021a772b6a28532b442b321b371b2b1a2b762b432b2a172a142a14281ba71824021304210321021ba21a992b8b19872b691a2b762b2a172a142a1213092b872b6ba85a285b243ba81b580824032404210b19882a5a984b184b08442a143814081a871a841873180312130 box12133_1_gram14_run0_eq (box12133_1_gram14_run32_eq)

def box12133_1_gram14 : Tree 12 := .close 54 0x321021a772b6a28532b442b321b371b2b1a2b762b432b2a172a142a14281ba71824021304210321021ba21a992b8b19872b691a2b762b2a172a142a1213092b872b6ba85a285b243ba81b580824032404210b19882a5a984b184b08442a143814081a871a841873180312130
private theorem box12133_1_gram14_checked : box12133_1_gram14.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram13_left = true :=
  Tree.checkToFrom_close_eq box12133_1_gram14_run (by decide +kernel)

private def box12133_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram13_right.bind (run row12133Orientation.signs 17 0x421042a121303240421042a12130b58032404210b1989184b0844381708140818031))).map Grid.toRows)
private def box12133_1_gram15_run0 : Option (Grid 12) := box12133_1_gram15_run0Rows.map Grid.ofRows
private theorem box12133_1_gram15_run0_eq : (box12133_1_gram13_right.bind (run row12133Orientation.signs 17 0x421042a121303240421042a12130b58032404210b1989184b0844381708140818031)) = box12133_1_gram15_run0 := by decide +kernel

private theorem box12133_1_gram15_run : box12133_1_gram13_right.bind (run row12133Orientation.signs 17 0x421042a121303240421042a12130b58032404210b1989184b0844381708140818031) = box12133_1_gram15_run0 :=
  box12133_1_gram15_run0_eq

private def box12133_1_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram15_run0 0 0 4 8 (34420373934180) false).map Grid.toRows)
private def box12133_1_gram15_left : Option (Grid 12) := box12133_1_gram15_leftRows.map Grid.ofRows
private theorem box12133_1_gram15_left_eq : splitChild? row12133Orientation.signs box12133_1_gram15_run0 0 0 4 8 (34420373934180) false = box12133_1_gram15_left := by decide +kernel

private def box12133_1_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram15_run0 0 0 4 8 (34420373934180) true).map Grid.toRows)
private def box12133_1_gram15_right : Option (Grid 12) := box12133_1_gram15_rightRows.map Grid.ofRows
private theorem box12133_1_gram15_right_eq : splitChild? row12133Orientation.signs box12133_1_gram15_run0 0 0 4 8 (34420373934180) true = box12133_1_gram15_right := by decide +kernel

private def box12133_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram15_left.bind (run row12133Orientation.signs 32 0x6073706363b270b260b26372b762b0626032b2a172a1ba7132402140213042b872b6ba85a285b084b762b2a172a1b58082403240b498b398b19872b682a5ba85a28593849184b084b2438043ba814381a8418240))).map Grid.toRows)
private def box12133_1_gram16_run0 : Option (Grid 12) := box12133_1_gram16_run0Rows.map Grid.ofRows
private theorem box12133_1_gram16_run0_eq : (box12133_1_gram15_left.bind (run row12133Orientation.signs 32 0x6073706363b270b260b26372b762b0626032b2a172a1ba7132402140213042b872b6ba85a285b084b762b2a172a1b58082403240b498b398b19872b682a5ba85a28593849184b084b2438043ba814381a8418240)) = box12133_1_gram16_run0 := by decide +kernel

private def box12133_1_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram16_run0.bind (run row12133Orientation.signs 10 0x6073706363b270b260b26372b762b0626032b2a1))).map Grid.toRows)
private def box12133_1_gram16_run32 : Option (Grid 12) := box12133_1_gram16_run32Rows.map Grid.ofRows
private theorem box12133_1_gram16_run32_eq : (box12133_1_gram16_run0.bind (run row12133Orientation.signs 10 0x6073706363b270b260b26372b762b0626032b2a1)) = box12133_1_gram16_run32 := by decide +kernel

private theorem box12133_1_gram16_run : box12133_1_gram15_left.bind (run row12133Orientation.signs 42 0x6073706363b270b260b26372b762b0626032b2a172a1ba7132402140213042b872b6ba85a285b084b762b2a172a1b58082403240b498b398b19872b682a5ba85a28593849184b084b2438043ba814381a8418240) = box12133_1_gram16_run32 :=
  run_from_eq row12133Orientation.signs 32 10 0x6073706363b270b260b26372b762b0626032b2a172a1ba7132402140213042b872b6ba85a285b084b762b2a172a1b58082403240b498b398b19872b682a5ba85a28593849184b084b2438043ba814381a8418240 box12133_1_gram16_run0_eq (box12133_1_gram16_run32_eq)

def box12133_1_gram16 : Tree 12 := .close 42 0x6073706363b270b260b26372b762b0626032b2a172a1ba7132402140213042b872b6ba85a285b084b762b2a172a1b58082403240b498b398b19872b682a5ba85a28593849184b084b2438043ba814381a8418240
private theorem box12133_1_gram16_checked : box12133_1_gram16.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram15_left = true :=
  Tree.checkToFrom_close_eq box12133_1_gram16_run (by decide +kernel)

private def box12133_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram15_right.bind (run row12133Orientation.signs 13 0xb27672b1b7a1b2a172a1ba81b731b198ba85a2859184a8418240))).map Grid.toRows)
private def box12133_1_gram17_run0 : Option (Grid 12) := box12133_1_gram17_run0Rows.map Grid.ofRows
private theorem box12133_1_gram17_run0_eq : (box12133_1_gram15_right.bind (run row12133Orientation.signs 13 0xb27672b1b7a1b2a172a1ba81b731b198ba85a2859184a8418240)) = box12133_1_gram17_run0 := by decide +kernel

private theorem box12133_1_gram17_run : box12133_1_gram15_right.bind (run row12133Orientation.signs 13 0xb27672b1b7a1b2a172a1ba81b731b198ba85a2859184a8418240) = box12133_1_gram17_run0 :=
  box12133_1_gram17_run0_eq

def box12133_1_gram17 : Tree 12 := .close 13 0xb27672b1b7a1b2a172a1ba81b731b198ba85a2859184a8418240
private theorem box12133_1_gram17_checked : box12133_1_gram17.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram15_right = true :=
  Tree.checkToFrom_close_eq box12133_1_gram17_run (by decide +kernel)

def box12133_1_gram15 : Tree 12 := .split 17 0x421042a121303240421042a12130b58032404210b1989184b0844381708140818031 4 8 (34420373934180) box12133_1_gram16 box12133_1_gram17
private theorem box12133_1_gram15_checked : box12133_1_gram15.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram13_right = true :=
  Tree.checkToFrom_split_eq box12133_1_gram15_run box12133_1_gram15_left_eq box12133_1_gram15_right_eq box12133_1_gram16_checked box12133_1_gram17_checked

def box12133_1_gram13 : Tree 12 := .split 10 0x3240421042a121303240421021303240421042a1 1 8 (88874764824676) box12133_1_gram14 box12133_1_gram15
private theorem box12133_1_gram13_checked : box12133_1_gram13.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram9_right = true :=
  Tree.checkToFrom_split_eq box12133_1_gram13_run box12133_1_gram13_left_eq box12133_1_gram13_right_eq box12133_1_gram14_checked box12133_1_gram15_checked

def box12133_1_gram9 : Tree 12 := .split 2 0xb4984381 1 10 (38411486819982) box12133_1_gram10 box12133_1_gram13
private theorem box12133_1_gram9_checked : box12133_1_gram9.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram8_left = true :=
  Tree.checkToFrom_split_eq box12133_1_gram9_run box12133_1_gram9_left_eq box12133_1_gram9_right_eq box12133_1_gram10_checked box12133_1_gram13_checked

private def box12133_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram8_right.bind (run row12133Orientation.signs 15 0x3240421042a12130324042102130b184b084324043104210b498b1984081))).map Grid.toRows)
private def box12133_1_gram18_run0 : Option (Grid 12) := box12133_1_gram18_run0Rows.map Grid.ofRows
private theorem box12133_1_gram18_run0_eq : (box12133_1_gram8_right.bind (run row12133Orientation.signs 15 0x3240421042a12130324042102130b184b084324043104210b498b1984081)) = box12133_1_gram18_run0 := by decide +kernel

private theorem box12133_1_gram18_run : box12133_1_gram8_right.bind (run row12133Orientation.signs 15 0x3240421042a12130324042102130b184b084324043104210b498b1984081) = box12133_1_gram18_run0 :=
  box12133_1_gram18_run0_eq

private def box12133_1_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram18_run0 0 0 1 10 (38411486819982) false).map Grid.toRows)
private def box12133_1_gram18_left : Option (Grid 12) := box12133_1_gram18_leftRows.map Grid.ofRows
private theorem box12133_1_gram18_left_eq : splitChild? row12133Orientation.signs box12133_1_gram18_run0 0 0 1 10 (38411486819982) false = box12133_1_gram18_left := by decide +kernel

private def box12133_1_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram18_run0 0 0 1 10 (38411486819982) true).map Grid.toRows)
private def box12133_1_gram18_right : Option (Grid 12) := box12133_1_gram18_rightRows.map Grid.ofRows
private theorem box12133_1_gram18_right_eq : splitChild? row12133Orientation.signs box12133_1_gram18_run0 0 0 1 10 (38411486819982) true = box12133_1_gram18_right := by decide +kernel

private def box12133_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram18_left.bind (run row12133Orientation.signs 16 0xa87272b187a182a172a1b781a871b240a2107183b24387a142a1a081a8412130))).map Grid.toRows)
private def box12133_1_gram19_run0 : Option (Grid 12) := box12133_1_gram19_run0Rows.map Grid.ofRows
private theorem box12133_1_gram19_run0_eq : (box12133_1_gram18_left.bind (run row12133Orientation.signs 16 0xa87272b187a182a172a1b781a871b240a2107183b24387a142a1a081a8412130)) = box12133_1_gram19_run0 := by decide +kernel

private theorem box12133_1_gram19_run : box12133_1_gram18_left.bind (run row12133Orientation.signs 16 0xa87272b187a182a172a1b781a871b240a2107183b24387a142a1a081a8412130) = box12133_1_gram19_run0 :=
  box12133_1_gram19_run0_eq

def box12133_1_gram19 : Tree 12 := .close 16 0xa87272b187a182a172a1b781a871b240a2107183b24387a142a1a081a8412130
private theorem box12133_1_gram19_checked : box12133_1_gram19.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram18_left = true :=
  Tree.checkToFrom_close_eq box12133_1_gram19_run (by decide +kernel)

private def box12133_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram18_right.bind (run row12133Orientation.signs 2 0x324042a1))).map Grid.toRows)
private def box12133_1_gram20_run0 : Option (Grid 12) := box12133_1_gram20_run0Rows.map Grid.ofRows
private theorem box12133_1_gram20_run0_eq : (box12133_1_gram18_right.bind (run row12133Orientation.signs 2 0x324042a1)) = box12133_1_gram20_run0 := by decide +kernel

private theorem box12133_1_gram20_run : box12133_1_gram18_right.bind (run row12133Orientation.signs 2 0x324042a1) = box12133_1_gram20_run0 :=
  box12133_1_gram20_run0_eq

private def box12133_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram20_run0 0 0 1 8 (88874764824676) false).map Grid.toRows)
private def box12133_1_gram20_left : Option (Grid 12) := box12133_1_gram20_leftRows.map Grid.ofRows
private theorem box12133_1_gram20_left_eq : splitChild? row12133Orientation.signs box12133_1_gram20_run0 0 0 1 8 (88874764824676) false = box12133_1_gram20_left := by decide +kernel

private def box12133_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram20_run0 0 0 1 8 (88874764824676) true).map Grid.toRows)
private def box12133_1_gram20_right : Option (Grid 12) := box12133_1_gram20_rightRows.map Grid.ofRows
private theorem box12133_1_gram20_right_eq : splitChild? row12133Orientation.signs box12133_1_gram20_run0 0 0 1 8 (88874764824676) true = box12133_1_gram20_right := by decide +kernel

private def box12133_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram20_left.bind (run row12133Orientation.signs 5 0x81a7a87387a1a381a841))).map Grid.toRows)
private def box12133_1_gram21_run0 : Option (Grid 12) := box12133_1_gram21_run0Rows.map Grid.ofRows
private theorem box12133_1_gram21_run0_eq : (box12133_1_gram20_left.bind (run row12133Orientation.signs 5 0x81a7a87387a1a381a841)) = box12133_1_gram21_run0 := by decide +kernel

private theorem box12133_1_gram21_run : box12133_1_gram20_left.bind (run row12133Orientation.signs 5 0x81a7a87387a1a381a841) = box12133_1_gram21_run0 :=
  box12133_1_gram21_run0_eq

def box12133_1_gram21 : Tree 12 := .close 5 0x81a7a87387a1a381a841
private theorem box12133_1_gram21_checked : box12133_1_gram21.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram20_left = true :=
  Tree.checkToFrom_close_eq box12133_1_gram21_run (by decide +kernel)

private def box12133_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram20_right.bind (run row12133Orientation.signs 21 0xb07660b26072b06272b1b731b24021304210b19872b632b4b3849184b084b24343817081408180312130))).map Grid.toRows)
private def box12133_1_gram22_run0 : Option (Grid 12) := box12133_1_gram22_run0Rows.map Grid.ofRows
private theorem box12133_1_gram22_run0_eq : (box12133_1_gram20_right.bind (run row12133Orientation.signs 21 0xb07660b26072b06272b1b731b24021304210b19872b632b4b3849184b084b24343817081408180312130)) = box12133_1_gram22_run0 := by decide +kernel

private theorem box12133_1_gram22_run : box12133_1_gram20_right.bind (run row12133Orientation.signs 21 0xb07660b26072b06272b1b731b24021304210b19872b632b4b3849184b084b24343817081408180312130) = box12133_1_gram22_run0 :=
  box12133_1_gram22_run0_eq

def box12133_1_gram22 : Tree 12 := .close 21 0xb07660b26072b06272b1b731b24021304210b19872b632b4b3849184b084b24343817081408180312130
private theorem box12133_1_gram22_checked : box12133_1_gram22.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram20_right = true :=
  Tree.checkToFrom_close_eq box12133_1_gram22_run (by decide +kernel)

def box12133_1_gram20 : Tree 12 := .split 2 0x324042a1 1 8 (88874764824676) box12133_1_gram21 box12133_1_gram22
private theorem box12133_1_gram20_checked : box12133_1_gram20.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram18_right = true :=
  Tree.checkToFrom_split_eq box12133_1_gram20_run box12133_1_gram20_left_eq box12133_1_gram20_right_eq box12133_1_gram21_checked box12133_1_gram22_checked

def box12133_1_gram18 : Tree 12 := .split 15 0x3240421042a12130324042102130b184b084324043104210b498b1984081 1 10 (38411486819982) box12133_1_gram19 box12133_1_gram20
private theorem box12133_1_gram18_checked : box12133_1_gram18.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram8_right = true :=
  Tree.checkToFrom_split_eq box12133_1_gram18_run box12133_1_gram18_left_eq box12133_1_gram18_right_eq box12133_1_gram19_checked box12133_1_gram20_checked

def box12133_1_gram8 : Tree 12 := .split 2 0x40818731 4 8 (54160013638720) box12133_1_gram9 box12133_1_gram18
private theorem box12133_1_gram8_checked : box12133_1_gram8.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram4_right = true :=
  Tree.checkToFrom_split_eq box12133_1_gram8_run box12133_1_gram8_left_eq box12133_1_gram8_right_eq box12133_1_gram9_checked box12133_1_gram18_checked

def box12133_1_gram4 : Tree 12 := .split 2 0x42a1a041 1 8 (65744366799136) box12133_1_gram5 box12133_1_gram8
theorem box12133_1_gram4_checked : box12133_1_gram4.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram3_left = true :=
  Tree.checkToFrom_split_eq box12133_1_gram4_run box12133_1_gram4_left_eq box12133_1_gram4_right_eq box12133_1_gram5_checked box12133_1_gram8_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
