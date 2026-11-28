module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box00.Bounds

/-! # Gram checks for row 12133 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram2_left.bind (run row12133Orientation.signs 1 0x4081))).map Grid.toRows)
private def box12133_0_gram3_run0 : Option (Grid 12) := box12133_0_gram3_run0Rows.map Grid.ofRows
private theorem box12133_0_gram3_run0_eq : (box12133_0_gram2_left.bind (run row12133Orientation.signs 1 0x4081)) = box12133_0_gram3_run0 := by decide +kernel

private theorem box12133_0_gram3_run : box12133_0_gram2_left.bind (run row12133Orientation.signs 1 0x4081) = box12133_0_gram3_run0 :=
  box12133_0_gram3_run0_eq

private def box12133_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram3_run0 0 0 1 10 (61246738316794) false).map Grid.toRows)
private def box12133_0_gram3_left : Option (Grid 12) := box12133_0_gram3_leftRows.map Grid.ofRows
private theorem box12133_0_gram3_left_eq : splitChild? row12133Orientation.signs box12133_0_gram3_run0 0 0 1 10 (61246738316794) false = box12133_0_gram3_left := by decide +kernel

private def box12133_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram3_run0 0 0 1 10 (61246738316794) true).map Grid.toRows)
private def box12133_0_gram3_right : Option (Grid 12) := box12133_0_gram3_rightRows.map Grid.ofRows
private theorem box12133_0_gram3_right_eq : splitChild? row12133Orientation.signs box12133_0_gram3_run0 0 0 1 10 (61246738316794) true = box12133_0_gram3_right := by decide +kernel

private def box12133_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram3_left.bind (run row12133Orientation.signs 2 0x42a1a041))).map Grid.toRows)
private def box12133_0_gram4_run0 : Option (Grid 12) := box12133_0_gram4_run0Rows.map Grid.ofRows
private theorem box12133_0_gram4_run0_eq : (box12133_0_gram3_left.bind (run row12133Orientation.signs 2 0x42a1a041)) = box12133_0_gram4_run0 := by decide +kernel

private theorem box12133_0_gram4_run : box12133_0_gram3_left.bind (run row12133Orientation.signs 2 0x42a1a041) = box12133_0_gram4_run0 :=
  box12133_0_gram4_run0_eq

private def box12133_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram4_run0 0 0 1 8 (64902393225976) false).map Grid.toRows)
private def box12133_0_gram4_left : Option (Grid 12) := box12133_0_gram4_leftRows.map Grid.ofRows
private theorem box12133_0_gram4_left_eq : splitChild? row12133Orientation.signs box12133_0_gram4_run0 0 0 1 8 (64902393225976) false = box12133_0_gram4_left := by decide +kernel

private def box12133_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram4_run0 0 0 1 8 (64902393225976) true).map Grid.toRows)
private def box12133_0_gram4_right : Option (Grid 12) := box12133_0_gram4_rightRows.map Grid.ofRows
private theorem box12133_0_gram4_right_eq : splitChild? row12133Orientation.signs box12133_0_gram4_run0 0 0 1 8 (64902393225976) true = box12133_0_gram4_right := by decide +kernel

private def box12133_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram4_left.bind (run row12133Orientation.signs 13 0x8671a32064a7748387a1a850431061834381a0814081a8418731))).map Grid.toRows)
private def box12133_0_gram5_run0 : Option (Grid 12) := box12133_0_gram5_run0Rows.map Grid.ofRows
private theorem box12133_0_gram5_run0_eq : (box12133_0_gram4_left.bind (run row12133Orientation.signs 13 0x8671a32064a7748387a1a850431061834381a0814081a8418731)) = box12133_0_gram5_run0 := by decide +kernel

private theorem box12133_0_gram5_run : box12133_0_gram4_left.bind (run row12133Orientation.signs 13 0x8671a32064a7748387a1a850431061834381a0814081a8418731) = box12133_0_gram5_run0 :=
  box12133_0_gram5_run0_eq

private def box12133_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram5_run0 0 0 4 8 (53233834805465) false).map Grid.toRows)
private def box12133_0_gram5_left : Option (Grid 12) := box12133_0_gram5_leftRows.map Grid.ofRows
private theorem box12133_0_gram5_left_eq : splitChild? row12133Orientation.signs box12133_0_gram5_run0 0 0 4 8 (53233834805465) false = box12133_0_gram5_left := by decide +kernel

private def box12133_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram5_run0 0 0 4 8 (53233834805465) true).map Grid.toRows)
private def box12133_0_gram5_right : Option (Grid 12) := box12133_0_gram5_rightRows.map Grid.ofRows
private theorem box12133_0_gram5_right_eq : splitChild? row12133Orientation.signs box12133_0_gram5_run0 0 0 4 8 (53233834805465) true = box12133_0_gram5_right := by decide +kernel

private def box12133_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram5_left.bind (run row12133Orientation.signs 20 0x843143b0b340b430b062b2404210b06242a121306084b243b0433240642043104210b49860844081))).map Grid.toRows)
private def box12133_0_gram6_run0 : Option (Grid 12) := box12133_0_gram6_run0Rows.map Grid.ofRows
private theorem box12133_0_gram6_run0_eq : (box12133_0_gram5_left.bind (run row12133Orientation.signs 20 0x843143b0b340b430b062b2404210b06242a121306084b243b0433240642043104210b49860844081)) = box12133_0_gram6_run0 := by decide +kernel

private theorem box12133_0_gram6_run : box12133_0_gram5_left.bind (run row12133Orientation.signs 20 0x843143b0b340b430b062b2404210b06242a121306084b243b0433240642043104210b49860844081) = box12133_0_gram6_run0 :=
  box12133_0_gram6_run0_eq

def box12133_0_gram6 : Tree 12 := .close 20 0x843143b0b340b430b062b2404210b06242a121306084b243b0433240642043104210b49860844081
private theorem box12133_0_gram6_checked : box12133_0_gram6.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram5_left = true :=
  Tree.checkToFrom_close_eq box12133_0_gram6_run (by decide +kernel)

private def box12133_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram5_right.bind (run row12133Orientation.signs 4 0xa87387a1a871a841))).map Grid.toRows)
private def box12133_0_gram7_run0 : Option (Grid 12) := box12133_0_gram7_run0Rows.map Grid.ofRows
private theorem box12133_0_gram7_run0_eq : (box12133_0_gram5_right.bind (run row12133Orientation.signs 4 0xa87387a1a871a841)) = box12133_0_gram7_run0 := by decide +kernel

private theorem box12133_0_gram7_run : box12133_0_gram5_right.bind (run row12133Orientation.signs 4 0xa87387a1a871a841) = box12133_0_gram7_run0 :=
  box12133_0_gram7_run0_eq

def box12133_0_gram7 : Tree 12 := .close 4 0xa87387a1a871a841
private theorem box12133_0_gram7_checked : box12133_0_gram7.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram5_right = true :=
  Tree.checkToFrom_close_eq box12133_0_gram7_run (by decide +kernel)

def box12133_0_gram5 : Tree 12 := .split 13 0x8671a32064a7748387a1a850431061834381a0814081a8418731 4 8 (53233834805465) box12133_0_gram6 box12133_0_gram7
private theorem box12133_0_gram5_checked : box12133_0_gram5.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram4_left = true :=
  Tree.checkToFrom_split_eq box12133_0_gram5_run box12133_0_gram5_left_eq box12133_0_gram5_right_eq box12133_0_gram6_checked box12133_0_gram7_checked

private def box12133_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram4_right.bind (run row12133Orientation.signs 2 0x40818731))).map Grid.toRows)
private def box12133_0_gram8_run0 : Option (Grid 12) := box12133_0_gram8_run0Rows.map Grid.ofRows
private theorem box12133_0_gram8_run0_eq : (box12133_0_gram4_right.bind (run row12133Orientation.signs 2 0x40818731)) = box12133_0_gram8_run0 := by decide +kernel

private theorem box12133_0_gram8_run : box12133_0_gram4_right.bind (run row12133Orientation.signs 2 0x40818731) = box12133_0_gram8_run0 :=
  box12133_0_gram8_run0_eq

private def box12133_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram8_run0 0 0 4 8 (53233834805465) false).map Grid.toRows)
private def box12133_0_gram8_left : Option (Grid 12) := box12133_0_gram8_leftRows.map Grid.ofRows
private theorem box12133_0_gram8_left_eq : splitChild? row12133Orientation.signs box12133_0_gram8_run0 0 0 4 8 (53233834805465) false = box12133_0_gram8_left := by decide +kernel

private def box12133_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram8_run0 0 0 4 8 (53233834805465) true).map Grid.toRows)
private def box12133_0_gram8_right : Option (Grid 12) := box12133_0_gram8_rightRows.map Grid.ofRows
private theorem box12133_0_gram8_right_eq : splitChild? row12133Orientation.signs box12133_0_gram8_run0 0 0 4 8 (53233834805465) true = box12133_0_gram8_right := by decide +kernel

private def box12133_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram8_left.bind (run row12133Orientation.signs 2 0xb4984381))).map Grid.toRows)
private def box12133_0_gram9_run0 : Option (Grid 12) := box12133_0_gram9_run0Rows.map Grid.ofRows
private theorem box12133_0_gram9_run0_eq : (box12133_0_gram8_left.bind (run row12133Orientation.signs 2 0xb4984381)) = box12133_0_gram9_run0 := by decide +kernel

private theorem box12133_0_gram9_run : box12133_0_gram8_left.bind (run row12133Orientation.signs 2 0xb4984381) = box12133_0_gram9_run0 :=
  box12133_0_gram9_run0_eq

private def box12133_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram9_run0 0 0 1 10 (37428308195352) false).map Grid.toRows)
private def box12133_0_gram9_left : Option (Grid 12) := box12133_0_gram9_leftRows.map Grid.ofRows
private theorem box12133_0_gram9_left_eq : splitChild? row12133Orientation.signs box12133_0_gram9_run0 0 0 1 10 (37428308195352) false = box12133_0_gram9_left := by decide +kernel

private def box12133_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram9_run0 0 0 1 10 (37428308195352) true).map Grid.toRows)
private def box12133_0_gram9_right : Option (Grid 12) := box12133_0_gram9_rightRows.map Grid.ofRows
private theorem box12133_0_gram9_right_eq : splitChild? row12133Orientation.signs box12133_0_gram9_run0 0 0 1 10 (37428308195352) true = box12133_0_gram9_right := by decide +kernel

private def box12133_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram9_left.bind (run row12133Orientation.signs 12 0x3240421021303240421021303240421042a1a850a341a041))).map Grid.toRows)
private def box12133_0_gram10_run0 : Option (Grid 12) := box12133_0_gram10_run0Rows.map Grid.ofRows
private theorem box12133_0_gram10_run0_eq : (box12133_0_gram9_left.bind (run row12133Orientation.signs 12 0x3240421021303240421021303240421042a1a850a341a041)) = box12133_0_gram10_run0 := by decide +kernel

private theorem box12133_0_gram10_run : box12133_0_gram9_left.bind (run row12133Orientation.signs 12 0x3240421021303240421021303240421042a1a850a341a041) = box12133_0_gram10_run0 :=
  box12133_0_gram10_run0_eq

private def box12133_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram10_run0 0 0 1 8 (88111547529221) false).map Grid.toRows)
private def box12133_0_gram10_left : Option (Grid 12) := box12133_0_gram10_leftRows.map Grid.ofRows
private theorem box12133_0_gram10_left_eq : splitChild? row12133Orientation.signs box12133_0_gram10_run0 0 0 1 8 (88111547529221) false = box12133_0_gram10_left := by decide +kernel

private def box12133_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram10_run0 0 0 1 8 (88111547529221) true).map Grid.toRows)
private def box12133_0_gram10_right : Option (Grid 12) := box12133_0_gram10_rightRows.map Grid.ofRows
private theorem box12133_0_gram10_right_eq : splitChild? row12133Orientation.signs box12133_0_gram10_run0 0 0 1 8 (88111547529221) true = box12133_0_gram10_right := by decide +kernel

private def box12133_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram10_left.bind (run row12133Orientation.signs 5 0x81a7a87387a1a8418731))).map Grid.toRows)
private def box12133_0_gram11_run0 : Option (Grid 12) := box12133_0_gram11_run0Rows.map Grid.ofRows
private theorem box12133_0_gram11_run0_eq : (box12133_0_gram10_left.bind (run row12133Orientation.signs 5 0x81a7a87387a1a8418731)) = box12133_0_gram11_run0 := by decide +kernel

private theorem box12133_0_gram11_run : box12133_0_gram10_left.bind (run row12133Orientation.signs 5 0x81a7a87387a1a8418731) = box12133_0_gram11_run0 :=
  box12133_0_gram11_run0_eq

def box12133_0_gram11 : Tree 12 := .close 5 0x81a7a87387a1a8418731
private theorem box12133_0_gram11_checked : box12133_0_gram11.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram10_left = true :=
  Tree.checkToFrom_close_eq box12133_0_gram11_run (by decide +kernel)

private def box12133_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram10_right.bind (run row12133Orientation.signs 29 0xb098b06260329081b2319180324021402130432090b8b184b08442b3b062b432603232404210b1989184908442b3b24342a14381408180312130))).map Grid.toRows)
private def box12133_0_gram12_run0 : Option (Grid 12) := box12133_0_gram12_run0Rows.map Grid.ofRows
private theorem box12133_0_gram12_run0_eq : (box12133_0_gram10_right.bind (run row12133Orientation.signs 29 0xb098b06260329081b2319180324021402130432090b8b184b08442b3b062b432603232404210b1989184908442b3b24342a14381408180312130)) = box12133_0_gram12_run0 := by decide +kernel

private theorem box12133_0_gram12_run : box12133_0_gram10_right.bind (run row12133Orientation.signs 29 0xb098b06260329081b2319180324021402130432090b8b184b08442b3b062b432603232404210b1989184908442b3b24342a14381408180312130) = box12133_0_gram12_run0 :=
  box12133_0_gram12_run0_eq

def box12133_0_gram12 : Tree 12 := .close 29 0xb098b06260329081b2319180324021402130432090b8b184b08442b3b062b432603232404210b1989184908442b3b24342a14381408180312130
private theorem box12133_0_gram12_checked : box12133_0_gram12.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram10_right = true :=
  Tree.checkToFrom_close_eq box12133_0_gram12_run (by decide +kernel)

def box12133_0_gram10 : Tree 12 := .split 12 0x3240421021303240421021303240421042a1a850a341a041 1 8 (88111547529221) box12133_0_gram11 box12133_0_gram12
private theorem box12133_0_gram10_checked : box12133_0_gram10.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram9_left = true :=
  Tree.checkToFrom_split_eq box12133_0_gram10_run box12133_0_gram10_left_eq box12133_0_gram10_right_eq box12133_0_gram11_checked box12133_0_gram12_checked

private def box12133_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram9_right.bind (run row12133Orientation.signs 10 0x3240421042a121303240421042a1213032404210))).map Grid.toRows)
private def box12133_0_gram13_run0 : Option (Grid 12) := box12133_0_gram13_run0Rows.map Grid.ofRows
private theorem box12133_0_gram13_run0_eq : (box12133_0_gram9_right.bind (run row12133Orientation.signs 10 0x3240421042a121303240421042a1213032404210)) = box12133_0_gram13_run0 := by decide +kernel

private theorem box12133_0_gram13_run : box12133_0_gram9_right.bind (run row12133Orientation.signs 10 0x3240421042a121303240421042a1213032404210) = box12133_0_gram13_run0 :=
  box12133_0_gram13_run0_eq

private def box12133_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram13_run0 0 0 1 8 (88111547529221) false).map Grid.toRows)
private def box12133_0_gram13_left : Option (Grid 12) := box12133_0_gram13_leftRows.map Grid.ofRows
private theorem box12133_0_gram13_left_eq : splitChild? row12133Orientation.signs box12133_0_gram13_run0 0 0 1 8 (88111547529221) false = box12133_0_gram13_left := by decide +kernel

private def box12133_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram13_run0 0 0 1 8 (88111547529221) true).map Grid.toRows)
private def box12133_0_gram13_right : Option (Grid 12) := box12133_0_gram13_rightRows.map Grid.ofRows
private theorem box12133_0_gram13_right_eq : splitChild? row12133Orientation.signs box12133_0_gram13_run0 0 0 1 8 (88111547529221) true = box12133_0_gram13_right := by decide +kernel

private def box12133_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram13_left.bind (run row12133Orientation.signs 32 0xb0a2b0626032a2b1b2a1ba712130321021bab198a07391a2b762b2a192a172a1a381a321213092b872b6ba85a285b243ba81b580824032404210b19882a5a9849184b08442a1438170814081a871a841873180312130))).map Grid.toRows)
private def box12133_0_gram14_run0 : Option (Grid 12) := box12133_0_gram14_run0Rows.map Grid.ofRows
private theorem box12133_0_gram14_run0_eq : (box12133_0_gram13_left.bind (run row12133Orientation.signs 32 0xb0a2b0626032a2b1b2a1ba712130321021bab198a07391a2b762b2a192a172a1a381a321213092b872b6ba85a285b243ba81b580824032404210b19882a5a9849184b08442a1438170814081a871a841873180312130)) = box12133_0_gram14_run0 := by decide +kernel

private def box12133_0_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram14_run0.bind (run row12133Orientation.signs 11 0xb0a2b0626032a2b1b2a1ba712130321021bab198a073))).map Grid.toRows)
private def box12133_0_gram14_run32 : Option (Grid 12) := box12133_0_gram14_run32Rows.map Grid.ofRows
private theorem box12133_0_gram14_run32_eq : (box12133_0_gram14_run0.bind (run row12133Orientation.signs 11 0xb0a2b0626032a2b1b2a1ba712130321021bab198a073)) = box12133_0_gram14_run32 := by decide +kernel

private theorem box12133_0_gram14_run : box12133_0_gram13_left.bind (run row12133Orientation.signs 43 0xb0a2b0626032a2b1b2a1ba712130321021bab198a07391a2b762b2a192a172a1a381a321213092b872b6ba85a285b243ba81b580824032404210b19882a5a9849184b08442a1438170814081a871a841873180312130) = box12133_0_gram14_run32 :=
  run_from_eq row12133Orientation.signs 32 11 0xb0a2b0626032a2b1b2a1ba712130321021bab198a07391a2b762b2a192a172a1a381a321213092b872b6ba85a285b243ba81b580824032404210b19882a5a9849184b08442a1438170814081a871a841873180312130 box12133_0_gram14_run0_eq (box12133_0_gram14_run32_eq)

def box12133_0_gram14 : Tree 12 := .close 43 0xb0a2b0626032a2b1b2a1ba712130321021bab198a07391a2b762b2a192a172a1a381a321213092b872b6ba85a285b243ba81b580824032404210b19882a5a9849184b08442a1438170814081a871a841873180312130
private theorem box12133_0_gram14_checked : box12133_0_gram14.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram13_left = true :=
  Tree.checkToFrom_close_eq box12133_0_gram14_run (by decide +kernel)

private def box12133_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram13_right.bind (run row12133Orientation.signs 15 0x42a121303240421042a12130b58032404210b1989184b084438140818031))).map Grid.toRows)
private def box12133_0_gram15_run0 : Option (Grid 12) := box12133_0_gram15_run0Rows.map Grid.ofRows
private theorem box12133_0_gram15_run0_eq : (box12133_0_gram13_right.bind (run row12133Orientation.signs 15 0x42a121303240421042a12130b58032404210b1989184b084438140818031)) = box12133_0_gram15_run0 := by decide +kernel

private theorem box12133_0_gram15_run : box12133_0_gram13_right.bind (run row12133Orientation.signs 15 0x42a121303240421042a12130b58032404210b1989184b084438140818031) = box12133_0_gram15_run0 :=
  box12133_0_gram15_run0_eq

private def box12133_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram15_run0 0 0 4 8 (33421856439687) false).map Grid.toRows)
private def box12133_0_gram15_left : Option (Grid 12) := box12133_0_gram15_leftRows.map Grid.ofRows
private theorem box12133_0_gram15_left_eq : splitChild? row12133Orientation.signs box12133_0_gram15_run0 0 0 4 8 (33421856439687) false = box12133_0_gram15_left := by decide +kernel

private def box12133_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram15_run0 0 0 4 8 (33421856439687) true).map Grid.toRows)
private def box12133_0_gram15_right : Option (Grid 12) := box12133_0_gram15_rightRows.map Grid.ofRows
private theorem box12133_0_gram15_right_eq : splitChild? row12133Orientation.signs box12133_0_gram15_run0 0 0 4 8 (33421856439687) true = box12133_0_gram15_right := by decide +kernel

private def box12133_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram15_left.bind (run row12133Orientation.signs 32 0x706363b270b260b26372b762b0627032603272b1b2a1ba7132402140213042b872b6ba85a285b084b762b2a172a1b580824032404210b498b398b19872b682a5ba85a28593849184b084b2438043ba814381a8418240))).map Grid.toRows)
private def box12133_0_gram16_run0 : Option (Grid 12) := box12133_0_gram16_run0Rows.map Grid.ofRows
private theorem box12133_0_gram16_run0_eq : (box12133_0_gram15_left.bind (run row12133Orientation.signs 32 0x706363b270b260b26372b762b0627032603272b1b2a1ba7132402140213042b872b6ba85a285b084b762b2a172a1b580824032404210b498b398b19872b682a5ba85a28593849184b084b2438043ba814381a8418240)) = box12133_0_gram16_run0 := by decide +kernel

private def box12133_0_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram16_run0.bind (run row12133Orientation.signs 11 0x706363b270b260b26372b762b0627032603272b1b2a1))).map Grid.toRows)
private def box12133_0_gram16_run32 : Option (Grid 12) := box12133_0_gram16_run32Rows.map Grid.ofRows
private theorem box12133_0_gram16_run32_eq : (box12133_0_gram16_run0.bind (run row12133Orientation.signs 11 0x706363b270b260b26372b762b0627032603272b1b2a1)) = box12133_0_gram16_run32 := by decide +kernel

private theorem box12133_0_gram16_run : box12133_0_gram15_left.bind (run row12133Orientation.signs 43 0x706363b270b260b26372b762b0627032603272b1b2a1ba7132402140213042b872b6ba85a285b084b762b2a172a1b580824032404210b498b398b19872b682a5ba85a28593849184b084b2438043ba814381a8418240) = box12133_0_gram16_run32 :=
  run_from_eq row12133Orientation.signs 32 11 0x706363b270b260b26372b762b0627032603272b1b2a1ba7132402140213042b872b6ba85a285b084b762b2a172a1b580824032404210b498b398b19872b682a5ba85a28593849184b084b2438043ba814381a8418240 box12133_0_gram16_run0_eq (box12133_0_gram16_run32_eq)

def box12133_0_gram16 : Tree 12 := .close 43 0x706363b270b260b26372b762b0627032603272b1b2a1ba7132402140213042b872b6ba85a285b084b762b2a172a1b580824032404210b498b398b19872b682a5ba85a28593849184b084b2438043ba814381a8418240
private theorem box12133_0_gram16_checked : box12133_0_gram16.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram15_left = true :=
  Tree.checkToFrom_close_eq box12133_0_gram16_run (by decide +kernel)

private def box12133_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram15_right.bind (run row12133Orientation.signs 13 0xb27672b1b7a1b2a172a1ba81b731b198ba85a2859184a8418240))).map Grid.toRows)
private def box12133_0_gram17_run0 : Option (Grid 12) := box12133_0_gram17_run0Rows.map Grid.ofRows
private theorem box12133_0_gram17_run0_eq : (box12133_0_gram15_right.bind (run row12133Orientation.signs 13 0xb27672b1b7a1b2a172a1ba81b731b198ba85a2859184a8418240)) = box12133_0_gram17_run0 := by decide +kernel

private theorem box12133_0_gram17_run : box12133_0_gram15_right.bind (run row12133Orientation.signs 13 0xb27672b1b7a1b2a172a1ba81b731b198ba85a2859184a8418240) = box12133_0_gram17_run0 :=
  box12133_0_gram17_run0_eq

def box12133_0_gram17 : Tree 12 := .close 13 0xb27672b1b7a1b2a172a1ba81b731b198ba85a2859184a8418240
private theorem box12133_0_gram17_checked : box12133_0_gram17.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram15_right = true :=
  Tree.checkToFrom_close_eq box12133_0_gram17_run (by decide +kernel)

def box12133_0_gram15 : Tree 12 := .split 15 0x42a121303240421042a12130b58032404210b1989184b084438140818031 4 8 (33421856439687) box12133_0_gram16 box12133_0_gram17
private theorem box12133_0_gram15_checked : box12133_0_gram15.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram13_right = true :=
  Tree.checkToFrom_split_eq box12133_0_gram15_run box12133_0_gram15_left_eq box12133_0_gram15_right_eq box12133_0_gram16_checked box12133_0_gram17_checked

def box12133_0_gram13 : Tree 12 := .split 10 0x3240421042a121303240421042a1213032404210 1 8 (88111547529221) box12133_0_gram14 box12133_0_gram15
private theorem box12133_0_gram13_checked : box12133_0_gram13.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram9_right = true :=
  Tree.checkToFrom_split_eq box12133_0_gram13_run box12133_0_gram13_left_eq box12133_0_gram13_right_eq box12133_0_gram14_checked box12133_0_gram15_checked

def box12133_0_gram9 : Tree 12 := .split 2 0xb4984381 1 10 (37428308195352) box12133_0_gram10 box12133_0_gram13
private theorem box12133_0_gram9_checked : box12133_0_gram9.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram8_left = true :=
  Tree.checkToFrom_split_eq box12133_0_gram9_run box12133_0_gram9_left_eq box12133_0_gram9_right_eq box12133_0_gram10_checked box12133_0_gram13_checked

private def box12133_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram8_right.bind (run row12133Orientation.signs 19 0x421021303240421042a12130324042102130324043104210b498b198918450a2a0814081a841))).map Grid.toRows)
private def box12133_0_gram18_run0 : Option (Grid 12) := box12133_0_gram18_run0Rows.map Grid.ofRows
private theorem box12133_0_gram18_run0_eq : (box12133_0_gram8_right.bind (run row12133Orientation.signs 19 0x421021303240421042a12130324042102130324043104210b498b198918450a2a0814081a841)) = box12133_0_gram18_run0 := by decide +kernel

private theorem box12133_0_gram18_run : box12133_0_gram8_right.bind (run row12133Orientation.signs 19 0x421021303240421042a12130324042102130324043104210b498b198918450a2a0814081a841) = box12133_0_gram18_run0 :=
  box12133_0_gram18_run0_eq

private def box12133_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram18_run0 0 0 1 10 (37428308195352) false).map Grid.toRows)
private def box12133_0_gram18_left : Option (Grid 12) := box12133_0_gram18_leftRows.map Grid.ofRows
private theorem box12133_0_gram18_left_eq : splitChild? row12133Orientation.signs box12133_0_gram18_run0 0 0 1 10 (37428308195352) false = box12133_0_gram18_left := by decide +kernel

private def box12133_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram18_run0 0 0 1 10 (37428308195352) true).map Grid.toRows)
private def box12133_0_gram18_right : Option (Grid 12) := box12133_0_gram18_rightRows.map Grid.ofRows
private theorem box12133_0_gram18_right_eq : splitChild? row12133Orientation.signs box12133_0_gram18_run0 0 0 1 10 (37428308195352) true = box12133_0_gram18_right := by decide +kernel

private def box12133_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram18_left.bind (run row12133Orientation.signs 15 0x807272b187a182a1b781a871a8502130a21032b4b24387a142a1a081a841))).map Grid.toRows)
private def box12133_0_gram19_run0 : Option (Grid 12) := box12133_0_gram19_run0Rows.map Grid.ofRows
private theorem box12133_0_gram19_run0_eq : (box12133_0_gram18_left.bind (run row12133Orientation.signs 15 0x807272b187a182a1b781a871a8502130a21032b4b24387a142a1a081a841)) = box12133_0_gram19_run0 := by decide +kernel

private theorem box12133_0_gram19_run : box12133_0_gram18_left.bind (run row12133Orientation.signs 15 0x807272b187a182a1b781a871a8502130a21032b4b24387a142a1a081a841) = box12133_0_gram19_run0 :=
  box12133_0_gram19_run0_eq

def box12133_0_gram19 : Tree 12 := .close 15 0x807272b187a182a1b781a871a8502130a21032b4b24387a142a1a081a841
private theorem box12133_0_gram19_checked : box12133_0_gram19.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram18_left = true :=
  Tree.checkToFrom_close_eq box12133_0_gram19_run (by decide +kernel)

private def box12133_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram18_right.bind (run row12133Orientation.signs 8 0x421021303240421042a12130324042a1))).map Grid.toRows)
private def box12133_0_gram20_run0 : Option (Grid 12) := box12133_0_gram20_run0Rows.map Grid.ofRows
private theorem box12133_0_gram20_run0_eq : (box12133_0_gram18_right.bind (run row12133Orientation.signs 8 0x421021303240421042a12130324042a1)) = box12133_0_gram20_run0 := by decide +kernel

private theorem box12133_0_gram20_run : box12133_0_gram18_right.bind (run row12133Orientation.signs 8 0x421021303240421042a12130324042a1) = box12133_0_gram20_run0 :=
  box12133_0_gram20_run0_eq

private def box12133_0_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram20_run0 0 0 1 8 (88111547529221) false).map Grid.toRows)
private def box12133_0_gram20_left : Option (Grid 12) := box12133_0_gram20_leftRows.map Grid.ofRows
private theorem box12133_0_gram20_left_eq : splitChild? row12133Orientation.signs box12133_0_gram20_run0 0 0 1 8 (88111547529221) false = box12133_0_gram20_left := by decide +kernel

private def box12133_0_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram20_run0 0 0 1 8 (88111547529221) true).map Grid.toRows)
private def box12133_0_gram20_right : Option (Grid 12) := box12133_0_gram20_rightRows.map Grid.ofRows
private theorem box12133_0_gram20_right_eq : splitChild? row12133Orientation.signs box12133_0_gram20_run0 0 0 1 8 (88111547529221) true = box12133_0_gram20_right := by decide +kernel

private def box12133_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram20_left.bind (run row12133Orientation.signs 5 0x81a7a87387a1a381a841))).map Grid.toRows)
private def box12133_0_gram21_run0 : Option (Grid 12) := box12133_0_gram21_run0Rows.map Grid.ofRows
private theorem box12133_0_gram21_run0_eq : (box12133_0_gram20_left.bind (run row12133Orientation.signs 5 0x81a7a87387a1a381a841)) = box12133_0_gram21_run0 := by decide +kernel

private theorem box12133_0_gram21_run : box12133_0_gram20_left.bind (run row12133Orientation.signs 5 0x81a7a87387a1a381a841) = box12133_0_gram21_run0 :=
  box12133_0_gram21_run0_eq

def box12133_0_gram21 : Tree 12 := .close 5 0x81a7a87387a1a381a841
private theorem box12133_0_gram21_checked : box12133_0_gram21.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram20_left = true :=
  Tree.checkToFrom_close_eq box12133_0_gram21_run (by decide +kernel)

private def box12133_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram20_right.bind (run row12133Orientation.signs 23 0xb172b152513272b1b731b580b24032405140213042105398b19872b632b4b38493849184b084b243438140818031))).map Grid.toRows)
private def box12133_0_gram22_run0 : Option (Grid 12) := box12133_0_gram22_run0Rows.map Grid.ofRows
private theorem box12133_0_gram22_run0_eq : (box12133_0_gram20_right.bind (run row12133Orientation.signs 23 0xb172b152513272b1b731b580b24032405140213042105398b19872b632b4b38493849184b084b243438140818031)) = box12133_0_gram22_run0 := by decide +kernel

private theorem box12133_0_gram22_run : box12133_0_gram20_right.bind (run row12133Orientation.signs 23 0xb172b152513272b1b731b580b24032405140213042105398b19872b632b4b38493849184b084b243438140818031) = box12133_0_gram22_run0 :=
  box12133_0_gram22_run0_eq

def box12133_0_gram22 : Tree 12 := .close 23 0xb172b152513272b1b731b580b24032405140213042105398b19872b632b4b38493849184b084b243438140818031
private theorem box12133_0_gram22_checked : box12133_0_gram22.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram20_right = true :=
  Tree.checkToFrom_close_eq box12133_0_gram22_run (by decide +kernel)

def box12133_0_gram20 : Tree 12 := .split 8 0x421021303240421042a12130324042a1 1 8 (88111547529221) box12133_0_gram21 box12133_0_gram22
private theorem box12133_0_gram20_checked : box12133_0_gram20.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram18_right = true :=
  Tree.checkToFrom_split_eq box12133_0_gram20_run box12133_0_gram20_left_eq box12133_0_gram20_right_eq box12133_0_gram21_checked box12133_0_gram22_checked

def box12133_0_gram18 : Tree 12 := .split 19 0x421021303240421042a12130324042102130324043104210b498b198918450a2a0814081a841 1 10 (37428308195352) box12133_0_gram19 box12133_0_gram20
private theorem box12133_0_gram18_checked : box12133_0_gram18.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram8_right = true :=
  Tree.checkToFrom_split_eq box12133_0_gram18_run box12133_0_gram18_left_eq box12133_0_gram18_right_eq box12133_0_gram19_checked box12133_0_gram20_checked

def box12133_0_gram8 : Tree 12 := .split 2 0x40818731 4 8 (53233834805465) box12133_0_gram9 box12133_0_gram18
private theorem box12133_0_gram8_checked : box12133_0_gram8.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box12133_0_gram8_run box12133_0_gram8_left_eq box12133_0_gram8_right_eq box12133_0_gram9_checked box12133_0_gram18_checked

def box12133_0_gram4 : Tree 12 := .split 2 0x42a1a041 1 8 (64902393225976) box12133_0_gram5 box12133_0_gram8
private theorem box12133_0_gram4_checked : box12133_0_gram4.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram3_left = true :=
  Tree.checkToFrom_split_eq box12133_0_gram4_run box12133_0_gram4_left_eq box12133_0_gram4_right_eq box12133_0_gram5_checked box12133_0_gram8_checked

private theorem box12133_0_gram23_run : box12133_0_gram3_right.bind (run row12133Orientation.signs 0 0x0) = box12133_0_gram3_right :=
  run_from_zero row12133Orientation.signs 0 box12133_0_gram3_right

private def box12133_0_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram3_right 0 0 1 8 (64902393225976) false).map Grid.toRows)
private def box12133_0_gram23_left : Option (Grid 12) := box12133_0_gram23_leftRows.map Grid.ofRows
private theorem box12133_0_gram23_left_eq : splitChild? row12133Orientation.signs box12133_0_gram3_right 0 0 1 8 (64902393225976) false = box12133_0_gram23_left := by decide +kernel

private def box12133_0_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram3_right 0 0 1 8 (64902393225976) true).map Grid.toRows)
private def box12133_0_gram23_right : Option (Grid 12) := box12133_0_gram23_rightRows.map Grid.ofRows
private theorem box12133_0_gram23_right_eq : splitChild? row12133Orientation.signs box12133_0_gram3_right 0 0 1 8 (64902393225976) true = box12133_0_gram23_right := by decide +kernel

private def box12133_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram23_left.bind (run row12133Orientation.signs 8 0x96b88671a0414310b183618340818731))).map Grid.toRows)
private def box12133_0_gram24_run0 : Option (Grid 12) := box12133_0_gram24_run0Rows.map Grid.ofRows
private theorem box12133_0_gram24_run0_eq : (box12133_0_gram23_left.bind (run row12133Orientation.signs 8 0x96b88671a0414310b183618340818731)) = box12133_0_gram24_run0 := by decide +kernel

private theorem box12133_0_gram24_run : box12133_0_gram23_left.bind (run row12133Orientation.signs 8 0x96b88671a0414310b183618340818731) = box12133_0_gram24_run0 :=
  box12133_0_gram24_run0_eq

private def box12133_0_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram24_run0 0 0 4 8 (53233834805465) false).map Grid.toRows)
private def box12133_0_gram24_left : Option (Grid 12) := box12133_0_gram24_leftRows.map Grid.ofRows
private theorem box12133_0_gram24_left_eq : splitChild? row12133Orientation.signs box12133_0_gram24_run0 0 0 4 8 (53233834805465) false = box12133_0_gram24_left := by decide +kernel

private def box12133_0_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram24_run0 0 0 4 8 (53233834805465) true).map Grid.toRows)
private def box12133_0_gram24_right : Option (Grid 12) := box12133_0_gram24_rightRows.map Grid.ofRows
private theorem box12133_0_gram24_right_eq : splitChild? row12133Orientation.signs box12133_0_gram24_run0 0 0 4 8 (53233834805465) true = box12133_0_gram24_right := by decide +kernel

private def box12133_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram24_left.bind (run row12133Orientation.signs 13 0xb580a84092a4b043a081a04143104210b498a98491844081a841))).map Grid.toRows)
private def box12133_0_gram25_run0 : Option (Grid 12) := box12133_0_gram25_run0Rows.map Grid.ofRows
private theorem box12133_0_gram25_run0_eq : (box12133_0_gram24_left.bind (run row12133Orientation.signs 13 0xb580a84092a4b043a081a04143104210b498a98491844081a841)) = box12133_0_gram25_run0 := by decide +kernel

private theorem box12133_0_gram25_run : box12133_0_gram24_left.bind (run row12133Orientation.signs 13 0xb580a84092a4b043a081a04143104210b498a98491844081a841) = box12133_0_gram25_run0 :=
  box12133_0_gram25_run0_eq

private def box12133_0_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram25_run0 0 0 1 10 (85065168438236) false).map Grid.toRows)
private def box12133_0_gram25_left : Option (Grid 12) := box12133_0_gram25_leftRows.map Grid.ofRows
private theorem box12133_0_gram25_left_eq : splitChild? row12133Orientation.signs box12133_0_gram25_run0 0 0 1 10 (85065168438236) false = box12133_0_gram25_left := by decide +kernel

private def box12133_0_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram25_run0 0 0 1 10 (85065168438236) true).map Grid.toRows)
private def box12133_0_gram25_right : Option (Grid 12) := box12133_0_gram25_rightRows.map Grid.ofRows
private theorem box12133_0_gram25_right_eq : splitChild? row12133Orientation.signs box12133_0_gram25_run0 0 0 1 10 (85065168438236) true = box12133_0_gram25_right := by decide +kernel

private def box12133_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram25_left.bind (run row12133Orientation.signs 26 0xb43242814210321021a992b8b298a28592a182a12130321021a992b8a285b2a182a1a285824082a5ba85a285a98442a1ba81a871))).map Grid.toRows)
private def box12133_0_gram26_run0 : Option (Grid 12) := box12133_0_gram26_run0Rows.map Grid.ofRows
private theorem box12133_0_gram26_run0_eq : (box12133_0_gram25_left.bind (run row12133Orientation.signs 26 0xb43242814210321021a992b8b298a28592a182a12130321021a992b8a285b2a182a1a285824082a5ba85a285a98442a1ba81a871)) = box12133_0_gram26_run0 := by decide +kernel

private theorem box12133_0_gram26_run : box12133_0_gram25_left.bind (run row12133Orientation.signs 26 0xb43242814210321021a992b8b298a28592a182a12130321021a992b8a285b2a182a1a285824082a5ba85a285a98442a1ba81a871) = box12133_0_gram26_run0 :=
  box12133_0_gram26_run0_eq

def box12133_0_gram26 : Tree 12 := .close 26 0xb43242814210321021a992b8b298a28592a182a12130321021a992b8a285b2a182a1a285824082a5ba85a285a98442a1ba81a871
private theorem box12133_0_gram26_checked : box12133_0_gram26.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram25_left = true :=
  Tree.checkToFrom_close_eq box12133_0_gram26_run (by decide +kernel)

private def box12133_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram25_right.bind (run row12133Orientation.signs 3 0x824042a0a041))).map Grid.toRows)
private def box12133_0_gram27_run0 : Option (Grid 12) := box12133_0_gram27_run0Rows.map Grid.ofRows
private theorem box12133_0_gram27_run0_eq : (box12133_0_gram25_right.bind (run row12133Orientation.signs 3 0x824042a0a041)) = box12133_0_gram27_run0 := by decide +kernel

private theorem box12133_0_gram27_run : box12133_0_gram25_right.bind (run row12133Orientation.signs 3 0x824042a0a041) = box12133_0_gram27_run0 :=
  box12133_0_gram27_run0_eq

private def box12133_0_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram27_run0 0 0 1 8 (41693238922731) false).map Grid.toRows)
private def box12133_0_gram27_left : Option (Grid 12) := box12133_0_gram27_leftRows.map Grid.ofRows
private theorem box12133_0_gram27_left_eq : splitChild? row12133Orientation.signs box12133_0_gram27_run0 0 0 1 8 (41693238922731) false = box12133_0_gram27_left := by decide +kernel

private def box12133_0_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram27_run0 0 0 1 8 (41693238922731) true).map Grid.toRows)
private def box12133_0_gram27_right : Option (Grid 12) := box12133_0_gram27_rightRows.map Grid.ofRows
private theorem box12133_0_gram27_right_eq : splitChild? row12133Orientation.signs box12133_0_gram27_run0 0 0 1 8 (41693238922731) true = box12133_0_gram27_right := by decide +kernel

private def box12133_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram27_left.bind (run row12133Orientation.signs 15 0xb062b271218082a5a285b0846084b183b7814081a8718671a84180418731))).map Grid.toRows)
private def box12133_0_gram28_run0 : Option (Grid 12) := box12133_0_gram28_run0Rows.map Grid.ofRows
private theorem box12133_0_gram28_run0_eq : (box12133_0_gram27_left.bind (run row12133Orientation.signs 15 0xb062b271218082a5a285b0846084b183b7814081a8718671a84180418731)) = box12133_0_gram28_run0 := by decide +kernel

private theorem box12133_0_gram28_run : box12133_0_gram27_left.bind (run row12133Orientation.signs 15 0xb062b271218082a5a285b0846084b183b7814081a8718671a84180418731) = box12133_0_gram28_run0 :=
  box12133_0_gram28_run0_eq

def box12133_0_gram28 : Tree 12 := .close 15 0xb062b271218082a5a285b0846084b183b7814081a8718671a84180418731
private theorem box12133_0_gram28_checked : box12133_0_gram28.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram27_left = true :=
  Tree.checkToFrom_close_eq box12133_0_gram28_run (by decide +kernel)

private def box12133_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram27_right.bind (run row12133Orientation.signs 22 0x40b3b062b2a12130ba85a2856084ba818671b580a84082403240642043104210b198b0844381408187318031))).map Grid.toRows)
private def box12133_0_gram29_run0 : Option (Grid 12) := box12133_0_gram29_run0Rows.map Grid.ofRows
private theorem box12133_0_gram29_run0_eq : (box12133_0_gram27_right.bind (run row12133Orientation.signs 22 0x40b3b062b2a12130ba85a2856084ba818671b580a84082403240642043104210b198b0844381408187318031)) = box12133_0_gram29_run0 := by decide +kernel

private theorem box12133_0_gram29_run : box12133_0_gram27_right.bind (run row12133Orientation.signs 22 0x40b3b062b2a12130ba85a2856084ba818671b580a84082403240642043104210b198b0844381408187318031) = box12133_0_gram29_run0 :=
  box12133_0_gram29_run0_eq

def box12133_0_gram29 : Tree 12 := .close 22 0x40b3b062b2a12130ba85a2856084ba818671b580a84082403240642043104210b198b0844381408187318031
private theorem box12133_0_gram29_checked : box12133_0_gram29.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram27_right = true :=
  Tree.checkToFrom_close_eq box12133_0_gram29_run (by decide +kernel)

def box12133_0_gram27 : Tree 12 := .split 3 0x824042a0a041 1 8 (41693238922731) box12133_0_gram28 box12133_0_gram29
private theorem box12133_0_gram27_checked : box12133_0_gram27.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram25_right = true :=
  Tree.checkToFrom_split_eq box12133_0_gram27_run box12133_0_gram27_left_eq box12133_0_gram27_right_eq box12133_0_gram28_checked box12133_0_gram29_checked

def box12133_0_gram25 : Tree 12 := .split 13 0xb580a84092a4b043a081a04143104210b498a98491844081a841 1 10 (85065168438236) box12133_0_gram26 box12133_0_gram27
private theorem box12133_0_gram25_checked : box12133_0_gram25.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram24_left = true :=
  Tree.checkToFrom_split_eq box12133_0_gram25_run box12133_0_gram25_left_eq box12133_0_gram25_right_eq box12133_0_gram26_checked box12133_0_gram27_checked

private def box12133_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram24_right.bind (run row12133Orientation.signs 26 0xb062b27121b0b28082404210b076b08460848041b731403142a0431064b9b498b19864a7918474834381a08170814081a8418041))).map Grid.toRows)
private def box12133_0_gram30_run0 : Option (Grid 12) := box12133_0_gram30_run0Rows.map Grid.ofRows
private theorem box12133_0_gram30_run0_eq : (box12133_0_gram24_right.bind (run row12133Orientation.signs 26 0xb062b27121b0b28082404210b076b08460848041b731403142a0431064b9b498b19864a7918474834381a08170814081a8418041)) = box12133_0_gram30_run0 := by decide +kernel

private theorem box12133_0_gram30_run : box12133_0_gram24_right.bind (run row12133Orientation.signs 26 0xb062b27121b0b28082404210b076b08460848041b731403142a0431064b9b498b19864a7918474834381a08170814081a8418041) = box12133_0_gram30_run0 :=
  box12133_0_gram30_run0_eq

def box12133_0_gram30 : Tree 12 := .close 26 0xb062b27121b0b28082404210b076b08460848041b731403142a0431064b9b498b19864a7918474834381a08170814081a8418041
private theorem box12133_0_gram30_checked : box12133_0_gram30.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram24_right = true :=
  Tree.checkToFrom_close_eq box12133_0_gram30_run (by decide +kernel)

def box12133_0_gram24 : Tree 12 := .split 8 0x96b88671a0414310b183618340818731 4 8 (53233834805465) box12133_0_gram25 box12133_0_gram30
private theorem box12133_0_gram24_checked : box12133_0_gram24.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram23_left = true :=
  Tree.checkToFrom_split_eq box12133_0_gram24_run box12133_0_gram24_left_eq box12133_0_gram24_right_eq box12133_0_gram25_checked box12133_0_gram30_checked

private def box12133_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram23_right.bind (run row12133Orientation.signs 1 0x8031))).map Grid.toRows)
private def box12133_0_gram31_run0 : Option (Grid 12) := box12133_0_gram31_run0Rows.map Grid.ofRows
private theorem box12133_0_gram31_run0_eq : (box12133_0_gram23_right.bind (run row12133Orientation.signs 1 0x8031)) = box12133_0_gram31_run0 := by decide +kernel

private theorem box12133_0_gram31_run : box12133_0_gram23_right.bind (run row12133Orientation.signs 1 0x8031) = box12133_0_gram31_run0 :=
  box12133_0_gram31_run0_eq

private def box12133_0_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram31_run0 0 0 4 8 (53233834805465) false).map Grid.toRows)
private def box12133_0_gram31_left : Option (Grid 12) := box12133_0_gram31_leftRows.map Grid.ofRows
private theorem box12133_0_gram31_left_eq : splitChild? row12133Orientation.signs box12133_0_gram31_run0 0 0 4 8 (53233834805465) false = box12133_0_gram31_left := by decide +kernel

private def box12133_0_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram31_run0 0 0 4 8 (53233834805465) true).map Grid.toRows)
private def box12133_0_gram31_right : Option (Grid 12) := box12133_0_gram31_rightRows.map Grid.ofRows
private theorem box12133_0_gram31_right_eq : splitChild? row12133Orientation.signs box12133_0_gram31_run0 0 0 4 8 (53233834805465) true = box12133_0_gram31_right := by decide +kernel

private def box12133_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram31_left.bind (run row12133Orientation.signs 1 0xb498))).map Grid.toRows)
private def box12133_0_gram32_run0 : Option (Grid 12) := box12133_0_gram32_run0Rows.map Grid.ofRows
private theorem box12133_0_gram32_run0_eq : (box12133_0_gram31_left.bind (run row12133Orientation.signs 1 0xb498)) = box12133_0_gram32_run0 := by decide +kernel

private theorem box12133_0_gram32_run : box12133_0_gram31_left.bind (run row12133Orientation.signs 1 0xb498) = box12133_0_gram32_run0 :=
  box12133_0_gram32_run0_eq

private def box12133_0_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram32_run0 0 0 1 10 (85065168438236) false).map Grid.toRows)
private def box12133_0_gram32_left : Option (Grid 12) := box12133_0_gram32_leftRows.map Grid.ofRows
private theorem box12133_0_gram32_left_eq : splitChild? row12133Orientation.signs box12133_0_gram32_run0 0 0 1 10 (85065168438236) false = box12133_0_gram32_left := by decide +kernel

private def box12133_0_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram32_run0 0 0 1 10 (85065168438236) true).map Grid.toRows)
private def box12133_0_gram32_right : Option (Grid 12) := box12133_0_gram32_rightRows.map Grid.ofRows
private theorem box12133_0_gram32_right_eq : splitChild? row12133Orientation.signs box12133_0_gram32_run0 0 0 1 10 (85065168438236) true = box12133_0_gram32_right := by decide +kernel

private def box12133_0_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram32_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_0_gram33_run0 : Option (Grid 12) := box12133_0_gram33_run0Rows.map Grid.ofRows
private theorem box12133_0_gram33_run0_eq : (box12133_0_gram32_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_0_gram33_run0 := by decide +kernel

private theorem box12133_0_gram33_run : box12133_0_gram32_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_0_gram33_run0 :=
  box12133_0_gram33_run0_eq

private def box12133_0_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram33_run0 0 0 1 8 (88111547529221) false).map Grid.toRows)
private def box12133_0_gram33_left : Option (Grid 12) := box12133_0_gram33_leftRows.map Grid.ofRows
private theorem box12133_0_gram33_left_eq : splitChild? row12133Orientation.signs box12133_0_gram33_run0 0 0 1 8 (88111547529221) false = box12133_0_gram33_left := by decide +kernel

private def box12133_0_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram33_run0 0 0 1 8 (88111547529221) true).map Grid.toRows)
private def box12133_0_gram33_right : Option (Grid 12) := box12133_0_gram33_rightRows.map Grid.ofRows
private theorem box12133_0_gram33_right_eq : splitChild? row12133Orientation.signs box12133_0_gram33_run0 0 0 1 8 (88111547529221) true = box12133_0_gram33_right := by decide +kernel

private def box12133_0_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram33_left.bind (run row12133Orientation.signs 18 0x3240421042a121303240421042a12130ba85b58032404210b198b08443814081a8418031))).map Grid.toRows)
private def box12133_0_gram34_run0 : Option (Grid 12) := box12133_0_gram34_run0Rows.map Grid.ofRows
private theorem box12133_0_gram34_run0_eq : (box12133_0_gram33_left.bind (run row12133Orientation.signs 18 0x3240421042a121303240421042a12130ba85b58032404210b198b08443814081a8418031)) = box12133_0_gram34_run0 := by decide +kernel

private theorem box12133_0_gram34_run : box12133_0_gram33_left.bind (run row12133Orientation.signs 18 0x3240421042a121303240421042a12130ba85b58032404210b198b08443814081a8418031) = box12133_0_gram34_run0 :=
  box12133_0_gram34_run0_eq

private def box12133_0_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram34_run0 0 0 4 8 (33421856439687) false).map Grid.toRows)
private def box12133_0_gram34_left : Option (Grid 12) := box12133_0_gram34_leftRows.map Grid.ofRows
private theorem box12133_0_gram34_left_eq : splitChild? row12133Orientation.signs box12133_0_gram34_run0 0 0 4 8 (33421856439687) false = box12133_0_gram34_left := by decide +kernel

private def box12133_0_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram34_run0 0 0 4 8 (33421856439687) true).map Grid.toRows)
private def box12133_0_gram34_right : Option (Grid 12) := box12133_0_gram34_rightRows.map Grid.ofRows
private theorem box12133_0_gram34_right_eq : splitChild? row12133Orientation.signs box12133_0_gram34_run0 0 0 4 8 (33421856439687) true = box12133_0_gram34_right := by decide +kernel

private def box12133_0_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram34_left.bind (run row12133Orientation.signs 32 0x72b1b7a1b2a172a1b731ba212130321021a992b872b6ba85a28532b442a1ba814281b58082402130321021a992b842a5a285b184b084b2a192a18240421054b8b498b398b19882a5a285a98493849284918442a1ba814381a84182402130))).map Grid.toRows)
private def box12133_0_gram35_run0 : Option (Grid 12) := box12133_0_gram35_run0Rows.map Grid.ofRows
private theorem box12133_0_gram35_run0_eq : (box12133_0_gram34_left.bind (run row12133Orientation.signs 32 0x72b1b7a1b2a172a1b731ba212130321021a992b872b6ba85a28532b442a1ba814281b58082402130321021a992b842a5a285b184b084b2a192a18240421054b8b498b398b19882a5a285a98493849284918442a1ba814381a84182402130)) = box12133_0_gram35_run0 := by decide +kernel

private def box12133_0_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram35_run0.bind (run row12133Orientation.signs 15 0x72b1b7a1b2a172a1b731ba212130321021a992b872b6ba85a28532b442a1))).map Grid.toRows)
private def box12133_0_gram35_run32 : Option (Grid 12) := box12133_0_gram35_run32Rows.map Grid.ofRows
private theorem box12133_0_gram35_run32_eq : (box12133_0_gram35_run0.bind (run row12133Orientation.signs 15 0x72b1b7a1b2a172a1b731ba212130321021a992b872b6ba85a28532b442a1)) = box12133_0_gram35_run32 := by decide +kernel

private theorem box12133_0_gram35_run : box12133_0_gram34_left.bind (run row12133Orientation.signs 47 0x72b1b7a1b2a172a1b731ba212130321021a992b872b6ba85a28532b442a1ba814281b58082402130321021a992b842a5a285b184b084b2a192a18240421054b8b498b398b19882a5a285a98493849284918442a1ba814381a84182402130) = box12133_0_gram35_run32 :=
  run_from_eq row12133Orientation.signs 32 15 0x72b1b7a1b2a172a1b731ba212130321021a992b872b6ba85a28532b442a1ba814281b58082402130321021a992b842a5a285b184b084b2a192a18240421054b8b498b398b19882a5a285a98493849284918442a1ba814381a84182402130 box12133_0_gram35_run0_eq (box12133_0_gram35_run32_eq)

def box12133_0_gram35 : Tree 12 := .close 47 0x72b1b7a1b2a172a1b731ba212130321021a992b872b6ba85a28532b442a1ba814281b58082402130321021a992b842a5a285b184b084b2a192a18240421054b8b498b398b19882a5a285a98493849284918442a1ba814381a84182402130
private theorem box12133_0_gram35_checked : box12133_0_gram35.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram34_left = true :=
  Tree.checkToFrom_close_eq box12133_0_gram35_run (by decide +kernel)

private def box12133_0_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram34_right.bind (run row12133Orientation.signs 15 0xa072a2b172b1b2a1ba71ba41b731b498b198ba85a2859184ba81a8418240))).map Grid.toRows)
private def box12133_0_gram36_run0 : Option (Grid 12) := box12133_0_gram36_run0Rows.map Grid.ofRows
private theorem box12133_0_gram36_run0_eq : (box12133_0_gram34_right.bind (run row12133Orientation.signs 15 0xa072a2b172b1b2a1ba71ba41b731b498b198ba85a2859184ba81a8418240)) = box12133_0_gram36_run0 := by decide +kernel

private theorem box12133_0_gram36_run : box12133_0_gram34_right.bind (run row12133Orientation.signs 15 0xa072a2b172b1b2a1ba71ba41b731b498b198ba85a2859184ba81a8418240) = box12133_0_gram36_run0 :=
  box12133_0_gram36_run0_eq

def box12133_0_gram36 : Tree 12 := .close 15 0xa072a2b172b1b2a1ba71ba41b731b498b198ba85a2859184ba81a8418240
private theorem box12133_0_gram36_checked : box12133_0_gram36.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram34_right = true :=
  Tree.checkToFrom_close_eq box12133_0_gram36_run (by decide +kernel)

def box12133_0_gram34 : Tree 12 := .split 18 0x3240421042a121303240421042a12130ba85b58032404210b198b08443814081a8418031 4 8 (33421856439687) box12133_0_gram35 box12133_0_gram36
private theorem box12133_0_gram34_checked : box12133_0_gram34.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram33_left = true :=
  Tree.checkToFrom_split_eq box12133_0_gram34_run box12133_0_gram34_left_eq box12133_0_gram34_right_eq box12133_0_gram35_checked box12133_0_gram36_checked

private def box12133_0_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram33_right.bind (run row12133Orientation.signs 3 0x4210b1984081))).map Grid.toRows)
private def box12133_0_gram37_run0 : Option (Grid 12) := box12133_0_gram37_run0Rows.map Grid.ofRows
private theorem box12133_0_gram37_run0_eq : (box12133_0_gram33_right.bind (run row12133Orientation.signs 3 0x4210b1984081)) = box12133_0_gram37_run0 := by decide +kernel

private theorem box12133_0_gram37_run : box12133_0_gram33_right.bind (run row12133Orientation.signs 3 0x4210b1984081) = box12133_0_gram37_run0 :=
  box12133_0_gram37_run0_eq

private def box12133_0_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram37_run0 0 0 4 8 (33421856439687) false).map Grid.toRows)
private def box12133_0_gram37_left : Option (Grid 12) := box12133_0_gram37_leftRows.map Grid.ofRows
private theorem box12133_0_gram37_left_eq : splitChild? row12133Orientation.signs box12133_0_gram37_run0 0 0 4 8 (33421856439687) false = box12133_0_gram37_left := by decide +kernel

private def box12133_0_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram37_run0 0 0 4 8 (33421856439687) true).map Grid.toRows)
private def box12133_0_gram37_right : Option (Grid 12) := box12133_0_gram37_rightRows.map Grid.ofRows
private theorem box12133_0_gram37_right_eq : splitChild? row12133Orientation.signs box12133_0_gram37_run0 0 0 4 8 (33421856439687) true = box12133_0_gram37_right := by decide +kernel

private def box12133_0_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram37_left.bind (run row12133Orientation.signs 32 0x932121b093402130b120b210321092b891b890b821b38243b1a2b0626032b2a192a142a1928021304210321021baa2858240213042a5324054b842a5ba85b58054b8b0849081ba71a941b7319031b580b498b19882a593849184b0848043ba814381a841))).map Grid.toRows)
private def box12133_0_gram38_run0 : Option (Grid 12) := box12133_0_gram38_run0Rows.map Grid.ofRows
private theorem box12133_0_gram38_run0_eq : (box12133_0_gram37_left.bind (run row12133Orientation.signs 32 0x932121b093402130b120b210321092b891b890b821b38243b1a2b0626032b2a192a142a1928021304210321021baa2858240213042a5324054b842a5ba85b58054b8b0849081ba71a941b7319031b580b498b19882a593849184b0848043ba814381a841)) = box12133_0_gram38_run0 := by decide +kernel

private def box12133_0_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram38_run0.bind (run row12133Orientation.signs 18 0x932121b093402130b120b210321092b891b890b821b38243b1a2b0626032b2a192a142a1))).map Grid.toRows)
private def box12133_0_gram38_run32 : Option (Grid 12) := box12133_0_gram38_run32Rows.map Grid.ofRows
private theorem box12133_0_gram38_run32_eq : (box12133_0_gram38_run0.bind (run row12133Orientation.signs 18 0x932121b093402130b120b210321092b891b890b821b38243b1a2b0626032b2a192a142a1)) = box12133_0_gram38_run32 := by decide +kernel

private theorem box12133_0_gram38_run : box12133_0_gram37_left.bind (run row12133Orientation.signs 50 0x932121b093402130b120b210321092b891b890b821b38243b1a2b0626032b2a192a142a1928021304210321021baa2858240213042a5324054b842a5ba85b58054b8b0849081ba71a941b7319031b580b498b19882a593849184b0848043ba814381a841) = box12133_0_gram38_run32 :=
  run_from_eq row12133Orientation.signs 32 18 0x932121b093402130b120b210321092b891b890b821b38243b1a2b0626032b2a192a142a1928021304210321021baa2858240213042a5324054b842a5ba85b58054b8b0849081ba71a941b7319031b580b498b19882a593849184b0848043ba814381a841 box12133_0_gram38_run0_eq (box12133_0_gram38_run32_eq)

def box12133_0_gram38 : Tree 12 := .close 50 0x932121b093402130b120b210321092b891b890b821b38243b1a2b0626032b2a192a142a1928021304210321021baa2858240213042a5324054b842a5ba85b58054b8b0849081ba71a941b7319031b580b498b19882a593849184b0848043ba814381a841
private theorem box12133_0_gram38_checked : box12133_0_gram38.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram37_left = true :=
  Tree.checkToFrom_close_eq box12133_0_gram38_run (by decide +kernel)

private def box12133_0_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram37_right.bind (run row12133Orientation.signs 21 0xa072a2b172b12130ba8532b4b384b243ba71ba41b731b5804210b498b1989184b084ba8143814081a841))).map Grid.toRows)
private def box12133_0_gram39_run0 : Option (Grid 12) := box12133_0_gram39_run0Rows.map Grid.ofRows
private theorem box12133_0_gram39_run0_eq : (box12133_0_gram37_right.bind (run row12133Orientation.signs 21 0xa072a2b172b12130ba8532b4b384b243ba71ba41b731b5804210b498b1989184b084ba8143814081a841)) = box12133_0_gram39_run0 := by decide +kernel

private theorem box12133_0_gram39_run : box12133_0_gram37_right.bind (run row12133Orientation.signs 21 0xa072a2b172b12130ba8532b4b384b243ba71ba41b731b5804210b498b1989184b084ba8143814081a841) = box12133_0_gram39_run0 :=
  box12133_0_gram39_run0_eq

def box12133_0_gram39 : Tree 12 := .close 21 0xa072a2b172b12130ba8532b4b384b243ba71ba41b731b5804210b498b1989184b084ba8143814081a841
private theorem box12133_0_gram39_checked : box12133_0_gram39.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram37_right = true :=
  Tree.checkToFrom_close_eq box12133_0_gram39_run (by decide +kernel)

def box12133_0_gram37 : Tree 12 := .split 3 0x4210b1984081 4 8 (33421856439687) box12133_0_gram38 box12133_0_gram39
private theorem box12133_0_gram37_checked : box12133_0_gram37.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram33_right = true :=
  Tree.checkToFrom_split_eq box12133_0_gram37_run box12133_0_gram37_left_eq box12133_0_gram37_right_eq box12133_0_gram38_checked box12133_0_gram39_checked

def box12133_0_gram33 : Tree 12 := .split 1 0x42a1 1 8 (88111547529221) box12133_0_gram34 box12133_0_gram37
private theorem box12133_0_gram33_checked : box12133_0_gram33.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram32_left = true :=
  Tree.checkToFrom_split_eq box12133_0_gram33_run box12133_0_gram33_left_eq box12133_0_gram33_right_eq box12133_0_gram34_checked box12133_0_gram37_checked

private theorem box12133_0_gram40_run : box12133_0_gram32_right.bind (run row12133Orientation.signs 0 0x0) = box12133_0_gram32_right :=
  run_from_zero row12133Orientation.signs 0 box12133_0_gram32_right

private def box12133_0_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram32_right 0 0 1 8 (88111547529221) false).map Grid.toRows)
private def box12133_0_gram40_left : Option (Grid 12) := box12133_0_gram40_leftRows.map Grid.ofRows
private theorem box12133_0_gram40_left_eq : splitChild? row12133Orientation.signs box12133_0_gram32_right 0 0 1 8 (88111547529221) false = box12133_0_gram40_left := by decide +kernel

private def box12133_0_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram32_right 0 0 1 8 (88111547529221) true).map Grid.toRows)
private def box12133_0_gram40_right : Option (Grid 12) := box12133_0_gram40_rightRows.map Grid.ofRows
private theorem box12133_0_gram40_right_eq : splitChild? row12133Orientation.signs box12133_0_gram32_right 0 0 1 8 (88111547529221) true = box12133_0_gram40_right := by decide +kernel

private def box12133_0_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram40_left.bind (run row12133Orientation.signs 6 0xa041b5804210b08440818031))).map Grid.toRows)
private def box12133_0_gram41_run0 : Option (Grid 12) := box12133_0_gram41_run0Rows.map Grid.ofRows
private theorem box12133_0_gram41_run0_eq : (box12133_0_gram40_left.bind (run row12133Orientation.signs 6 0xa041b5804210b08440818031)) = box12133_0_gram41_run0 := by decide +kernel

private theorem box12133_0_gram41_run : box12133_0_gram40_left.bind (run row12133Orientation.signs 6 0xa041b5804210b08440818031) = box12133_0_gram41_run0 :=
  box12133_0_gram41_run0_eq

private def box12133_0_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram41_run0 0 0 4 8 (33421856439687) false).map Grid.toRows)
private def box12133_0_gram41_left : Option (Grid 12) := box12133_0_gram41_leftRows.map Grid.ofRows
private theorem box12133_0_gram41_left_eq : splitChild? row12133Orientation.signs box12133_0_gram41_run0 0 0 4 8 (33421856439687) false = box12133_0_gram41_left := by decide +kernel

private def box12133_0_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram41_run0 0 0 4 8 (33421856439687) true).map Grid.toRows)
private def box12133_0_gram41_right : Option (Grid 12) := box12133_0_gram41_rightRows.map Grid.ofRows
private theorem box12133_0_gram41_right_eq : splitChild? row12133Orientation.signs box12133_0_gram41_run0 0 0 4 8 (33421856439687) true = box12133_0_gram41_right := by decide +kernel

private def box12133_0_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram41_left.bind (run row12133Orientation.signs 25 0xb432b2a142a12130321021ba42a5ba85a285ba81b580824054b842a5b184b084b58054b8b498b19882a5b0844381a841a840))).map Grid.toRows)
private def box12133_0_gram42_run0 : Option (Grid 12) := box12133_0_gram42_run0Rows.map Grid.ofRows
private theorem box12133_0_gram42_run0_eq : (box12133_0_gram41_left.bind (run row12133Orientation.signs 25 0xb432b2a142a12130321021ba42a5ba85a285ba81b580824054b842a5b184b084b58054b8b498b19882a5b0844381a841a840)) = box12133_0_gram42_run0 := by decide +kernel

private theorem box12133_0_gram42_run : box12133_0_gram41_left.bind (run row12133Orientation.signs 25 0xb432b2a142a12130321021ba42a5ba85a285ba81b580824054b842a5b184b084b58054b8b498b19882a5b0844381a841a840) = box12133_0_gram42_run0 :=
  box12133_0_gram42_run0_eq

def box12133_0_gram42 : Tree 12 := .close 25 0xb432b2a142a12130321021ba42a5ba85a285ba81b580824054b842a5b184b084b58054b8b498b19882a5b0844381a841a840
private theorem box12133_0_gram42_checked : box12133_0_gram42.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram41_left = true :=
  Tree.checkToFrom_close_eq box12133_0_gram42_run (by decide +kernel)

private def box12133_0_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram41_right.bind (run row12133Orientation.signs 9 0xb432324042a5b384421054b8b49843814081))).map Grid.toRows)
private def box12133_0_gram43_run0 : Option (Grid 12) := box12133_0_gram43_run0Rows.map Grid.ofRows
private theorem box12133_0_gram43_run0_eq : (box12133_0_gram41_right.bind (run row12133Orientation.signs 9 0xb432324042a5b384421054b8b49843814081)) = box12133_0_gram43_run0 := by decide +kernel

private theorem box12133_0_gram43_run : box12133_0_gram41_right.bind (run row12133Orientation.signs 9 0xb432324042a5b384421054b8b49843814081) = box12133_0_gram43_run0 :=
  box12133_0_gram43_run0_eq

def box12133_0_gram43 : Tree 12 := .close 9 0xb432324042a5b384421054b8b49843814081
private theorem box12133_0_gram43_checked : box12133_0_gram43.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram41_right = true :=
  Tree.checkToFrom_close_eq box12133_0_gram43_run (by decide +kernel)

def box12133_0_gram41 : Tree 12 := .split 6 0xa041b5804210b08440818031 4 8 (33421856439687) box12133_0_gram42 box12133_0_gram43
private theorem box12133_0_gram41_checked : box12133_0_gram41.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram40_left = true :=
  Tree.checkToFrom_split_eq box12133_0_gram41_run box12133_0_gram41_left_eq box12133_0_gram41_right_eq box12133_0_gram42_checked box12133_0_gram43_checked

private def box12133_0_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram40_right.bind (run row12133Orientation.signs 4 0xa041421040818031))).map Grid.toRows)
private def box12133_0_gram44_run0 : Option (Grid 12) := box12133_0_gram44_run0Rows.map Grid.ofRows
private theorem box12133_0_gram44_run0_eq : (box12133_0_gram40_right.bind (run row12133Orientation.signs 4 0xa041421040818031)) = box12133_0_gram44_run0 := by decide +kernel

private theorem box12133_0_gram44_run : box12133_0_gram40_right.bind (run row12133Orientation.signs 4 0xa041421040818031) = box12133_0_gram44_run0 :=
  box12133_0_gram44_run0_eq

private def box12133_0_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram44_run0 0 0 4 8 (33421856439687) false).map Grid.toRows)
private def box12133_0_gram44_left : Option (Grid 12) := box12133_0_gram44_leftRows.map Grid.ofRows
private theorem box12133_0_gram44_left_eq : splitChild? row12133Orientation.signs box12133_0_gram44_run0 0 0 4 8 (33421856439687) false = box12133_0_gram44_left := by decide +kernel

private def box12133_0_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram44_run0 0 0 4 8 (33421856439687) true).map Grid.toRows)
private def box12133_0_gram44_right : Option (Grid 12) := box12133_0_gram44_rightRows.map Grid.ofRows
private theorem box12133_0_gram44_right_eq : splitChild? row12133Orientation.signs box12133_0_gram44_run0 0 0 4 8 (33421856439687) true = box12133_0_gram44_right := by decide +kernel

private def box12133_0_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram44_left.bind (run row12133Orientation.signs 28 0xa24142a02130321021a992b842b8a285b24392808240324042a554b8b58050a9b0849081a9419031b49882a5a285938491844381a081a841))).map Grid.toRows)
private def box12133_0_gram45_run0 : Option (Grid 12) := box12133_0_gram45_run0Rows.map Grid.ofRows
private theorem box12133_0_gram45_run0_eq : (box12133_0_gram44_left.bind (run row12133Orientation.signs 28 0xa24142a02130321021a992b842b8a285b24392808240324042a554b8b58050a9b0849081a9419031b49882a5a285938491844381a081a841)) = box12133_0_gram45_run0 := by decide +kernel

private theorem box12133_0_gram45_run : box12133_0_gram44_left.bind (run row12133Orientation.signs 28 0xa24142a02130321021a992b842b8a285b24392808240324042a554b8b58050a9b0849081a9419031b49882a5a285938491844381a081a841) = box12133_0_gram45_run0 :=
  box12133_0_gram45_run0_eq

def box12133_0_gram45 : Tree 12 := .close 28 0xa24142a02130321021a992b842b8a285b24392808240324042a554b8b58050a9b0849081a9419031b49882a5a285938491844381a081a841
private theorem box12133_0_gram45_checked : box12133_0_gram45.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram44_left = true :=
  Tree.checkToFrom_close_eq box12133_0_gram45_run (by decide +kernel)

private def box12133_0_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram44_right.bind (run row12133Orientation.signs 14 0xb052b580b28050a95098b08490849081a941a0419031b49891844081))).map Grid.toRows)
private def box12133_0_gram46_run0 : Option (Grid 12) := box12133_0_gram46_run0Rows.map Grid.ofRows
private theorem box12133_0_gram46_run0_eq : (box12133_0_gram44_right.bind (run row12133Orientation.signs 14 0xb052b580b28050a95098b08490849081a941a0419031b49891844081)) = box12133_0_gram46_run0 := by decide +kernel

private theorem box12133_0_gram46_run : box12133_0_gram44_right.bind (run row12133Orientation.signs 14 0xb052b580b28050a95098b08490849081a941a0419031b49891844081) = box12133_0_gram46_run0 :=
  box12133_0_gram46_run0_eq

def box12133_0_gram46 : Tree 12 := .close 14 0xb052b580b28050a95098b08490849081a941a0419031b49891844081
private theorem box12133_0_gram46_checked : box12133_0_gram46.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram44_right = true :=
  Tree.checkToFrom_close_eq box12133_0_gram46_run (by decide +kernel)

def box12133_0_gram44 : Tree 12 := .split 4 0xa041421040818031 4 8 (33421856439687) box12133_0_gram45 box12133_0_gram46
private theorem box12133_0_gram44_checked : box12133_0_gram44.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram40_right = true :=
  Tree.checkToFrom_split_eq box12133_0_gram44_run box12133_0_gram44_left_eq box12133_0_gram44_right_eq box12133_0_gram45_checked box12133_0_gram46_checked

def box12133_0_gram40 : Tree 12 := .split 0 0x0 1 8 (88111547529221) box12133_0_gram41 box12133_0_gram44
private theorem box12133_0_gram40_checked : box12133_0_gram40.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram32_right = true :=
  Tree.checkToFrom_split_eq box12133_0_gram40_run box12133_0_gram40_left_eq box12133_0_gram40_right_eq box12133_0_gram41_checked box12133_0_gram44_checked

def box12133_0_gram32 : Tree 12 := .split 1 0xb498 1 10 (85065168438236) box12133_0_gram33 box12133_0_gram40
private theorem box12133_0_gram32_checked : box12133_0_gram32.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram31_left = true :=
  Tree.checkToFrom_split_eq box12133_0_gram32_run box12133_0_gram32_left_eq box12133_0_gram32_right_eq box12133_0_gram33_checked box12133_0_gram40_checked

private def box12133_0_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram31_right.bind (run row12133Orientation.signs 10 0xb5405098b0849084904154b8b498b19891844081))).map Grid.toRows)
private def box12133_0_gram47_run0 : Option (Grid 12) := box12133_0_gram47_run0Rows.map Grid.ofRows
private theorem box12133_0_gram47_run0_eq : (box12133_0_gram31_right.bind (run row12133Orientation.signs 10 0xb5405098b0849084904154b8b498b19891844081)) = box12133_0_gram47_run0 := by decide +kernel

private theorem box12133_0_gram47_run : box12133_0_gram31_right.bind (run row12133Orientation.signs 10 0xb5405098b0849084904154b8b498b19891844081) = box12133_0_gram47_run0 :=
  box12133_0_gram47_run0_eq

private def box12133_0_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram47_run0 0 0 1 10 (85065168438236) false).map Grid.toRows)
private def box12133_0_gram47_left : Option (Grid 12) := box12133_0_gram47_leftRows.map Grid.ofRows
private theorem box12133_0_gram47_left_eq : splitChild? row12133Orientation.signs box12133_0_gram47_run0 0 0 1 10 (85065168438236) false = box12133_0_gram47_left := by decide +kernel

private def box12133_0_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram47_run0 0 0 1 10 (85065168438236) true).map Grid.toRows)
private def box12133_0_gram47_right : Option (Grid 12) := box12133_0_gram47_rightRows.map Grid.ofRows
private theorem box12133_0_gram47_right_eq : splitChild? row12133Orientation.signs box12133_0_gram47_run0 0 0 1 10 (85065168438236) true = box12133_0_gram47_right := by decide +kernel

private def box12133_0_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram47_left.bind (run row12133Orientation.signs 2 0x42a1a041))).map Grid.toRows)
private def box12133_0_gram48_run0 : Option (Grid 12) := box12133_0_gram48_run0Rows.map Grid.ofRows
private theorem box12133_0_gram48_run0_eq : (box12133_0_gram47_left.bind (run row12133Orientation.signs 2 0x42a1a041)) = box12133_0_gram48_run0 := by decide +kernel

private theorem box12133_0_gram48_run : box12133_0_gram47_left.bind (run row12133Orientation.signs 2 0x42a1a041) = box12133_0_gram48_run0 :=
  box12133_0_gram48_run0_eq

private def box12133_0_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram48_run0 0 0 1 8 (88111547529221) false).map Grid.toRows)
private def box12133_0_gram48_left : Option (Grid 12) := box12133_0_gram48_leftRows.map Grid.ofRows
private theorem box12133_0_gram48_left_eq : splitChild? row12133Orientation.signs box12133_0_gram48_run0 0 0 1 8 (88111547529221) false = box12133_0_gram48_left := by decide +kernel

private def box12133_0_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram48_run0 0 0 1 8 (88111547529221) true).map Grid.toRows)
private def box12133_0_gram48_right : Option (Grid 12) := box12133_0_gram48_rightRows.map Grid.ofRows
private theorem box12133_0_gram48_right_eq : splitChild? row12133Orientation.signs box12133_0_gram48_run0 0 0 1 8 (88111547529221) true = box12133_0_gram48_right := by decide +kernel

private def box12133_0_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram48_left.bind (run row12133Orientation.signs 15 0xb27672b1b7a1b2a1ba71b731ba40a210b198ba85ba849184a0814081a841))).map Grid.toRows)
private def box12133_0_gram49_run0 : Option (Grid 12) := box12133_0_gram49_run0Rows.map Grid.ofRows
private theorem box12133_0_gram49_run0_eq : (box12133_0_gram48_left.bind (run row12133Orientation.signs 15 0xb27672b1b7a1b2a1ba71b731ba40a210b198ba85ba849184a0814081a841)) = box12133_0_gram49_run0 := by decide +kernel

private theorem box12133_0_gram49_run : box12133_0_gram48_left.bind (run row12133Orientation.signs 15 0xb27672b1b7a1b2a1ba71b731ba40a210b198ba85ba849184a0814081a841) = box12133_0_gram49_run0 :=
  box12133_0_gram49_run0_eq

def box12133_0_gram49 : Tree 12 := .close 15 0xb27672b1b7a1b2a1ba71b731ba40a210b198ba85ba849184a0814081a841
private theorem box12133_0_gram49_checked : box12133_0_gram49.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram48_left = true :=
  Tree.checkToFrom_close_eq box12133_0_gram49_run (by decide +kernel)

private def box12133_0_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram48_right.bind (run row12133Orientation.signs 20 0x72b1b271b731b721213072b632b4b243b7a1ba4132404210b198ba85ba84b384918443814081a841))).map Grid.toRows)
private def box12133_0_gram50_run0 : Option (Grid 12) := box12133_0_gram50_run0Rows.map Grid.ofRows
private theorem box12133_0_gram50_run0_eq : (box12133_0_gram48_right.bind (run row12133Orientation.signs 20 0x72b1b271b731b721213072b632b4b243b7a1ba4132404210b198ba85ba84b384918443814081a841)) = box12133_0_gram50_run0 := by decide +kernel

private theorem box12133_0_gram50_run : box12133_0_gram48_right.bind (run row12133Orientation.signs 20 0x72b1b271b731b721213072b632b4b243b7a1ba4132404210b198ba85ba84b384918443814081a841) = box12133_0_gram50_run0 :=
  box12133_0_gram50_run0_eq

def box12133_0_gram50 : Tree 12 := .close 20 0x72b1b271b731b721213072b632b4b243b7a1ba4132404210b198ba85ba84b384918443814081a841
private theorem box12133_0_gram50_checked : box12133_0_gram50.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram48_right = true :=
  Tree.checkToFrom_close_eq box12133_0_gram50_run (by decide +kernel)

def box12133_0_gram48 : Tree 12 := .split 2 0x42a1a041 1 8 (88111547529221) box12133_0_gram49 box12133_0_gram50
private theorem box12133_0_gram48_checked : box12133_0_gram48.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram47_left = true :=
  Tree.checkToFrom_split_eq box12133_0_gram48_run box12133_0_gram48_left_eq box12133_0_gram48_right_eq box12133_0_gram49_checked box12133_0_gram50_checked

private def box12133_0_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram47_right.bind (run row12133Orientation.signs 1 0xa041))).map Grid.toRows)
private def box12133_0_gram51_run0 : Option (Grid 12) := box12133_0_gram51_run0Rows.map Grid.ofRows
private theorem box12133_0_gram51_run0_eq : (box12133_0_gram47_right.bind (run row12133Orientation.signs 1 0xa041)) = box12133_0_gram51_run0 := by decide +kernel

private theorem box12133_0_gram51_run : box12133_0_gram47_right.bind (run row12133Orientation.signs 1 0xa041) = box12133_0_gram51_run0 :=
  box12133_0_gram51_run0_eq

private def box12133_0_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram51_run0 0 0 1 8 (88111547529221) false).map Grid.toRows)
private def box12133_0_gram51_left : Option (Grid 12) := box12133_0_gram51_leftRows.map Grid.ofRows
private theorem box12133_0_gram51_left_eq : splitChild? row12133Orientation.signs box12133_0_gram51_run0 0 0 1 8 (88111547529221) false = box12133_0_gram51_left := by decide +kernel

private def box12133_0_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram51_run0 0 0 1 8 (88111547529221) true).map Grid.toRows)
private def box12133_0_gram51_right : Option (Grid 12) := box12133_0_gram51_rightRows.map Grid.ofRows
private theorem box12133_0_gram51_right_eq : splitChild? row12133Orientation.signs box12133_0_gram51_run0 0 0 1 8 (88111547529221) true = box12133_0_gram51_right := by decide +kernel

private def box12133_0_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram51_left.bind (run row12133Orientation.signs 27 0xa072a2b172b1b7a1ba71b271b7312130ba8532b4b384b173b243b7a142a0ba40b54043104210b198ba85ba8491844381a0814081a841))).map Grid.toRows)
private def box12133_0_gram52_run0 : Option (Grid 12) := box12133_0_gram52_run0Rows.map Grid.ofRows
private theorem box12133_0_gram52_run0_eq : (box12133_0_gram51_left.bind (run row12133Orientation.signs 27 0xa072a2b172b1b7a1ba71b271b7312130ba8532b4b384b173b243b7a142a0ba40b54043104210b198ba85ba8491844381a0814081a841)) = box12133_0_gram52_run0 := by decide +kernel

private theorem box12133_0_gram52_run : box12133_0_gram51_left.bind (run row12133Orientation.signs 27 0xa072a2b172b1b7a1ba71b271b7312130ba8532b4b384b173b243b7a142a0ba40b54043104210b198ba85ba8491844381a0814081a841) = box12133_0_gram52_run0 :=
  box12133_0_gram52_run0_eq

def box12133_0_gram52 : Tree 12 := .close 27 0xa072a2b172b1b7a1ba71b271b7312130ba8532b4b384b173b243b7a142a0ba40b54043104210b198ba85ba8491844381a0814081a841
private theorem box12133_0_gram52_checked : box12133_0_gram52.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram51_left = true :=
  Tree.checkToFrom_close_eq box12133_0_gram52_run (by decide +kernel)

private def box12133_0_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram51_right.bind (run row12133Orientation.signs 20 0x40b8b062b2a1a25151a460b35480ba40b19851985098ba85a0859184b0849084ba814081a8418031))).map Grid.toRows)
private def box12133_0_gram53_run0 : Option (Grid 12) := box12133_0_gram53_run0Rows.map Grid.ofRows
private theorem box12133_0_gram53_run0_eq : (box12133_0_gram51_right.bind (run row12133Orientation.signs 20 0x40b8b062b2a1a25151a460b35480ba40b19851985098ba85a0859184b0849084ba814081a8418031)) = box12133_0_gram53_run0 := by decide +kernel

private theorem box12133_0_gram53_run : box12133_0_gram51_right.bind (run row12133Orientation.signs 20 0x40b8b062b2a1a25151a460b35480ba40b19851985098ba85a0859184b0849084ba814081a8418031) = box12133_0_gram53_run0 :=
  box12133_0_gram53_run0_eq

def box12133_0_gram53 : Tree 12 := .close 20 0x40b8b062b2a1a25151a460b35480ba40b19851985098ba85a0859184b0849084ba814081a8418031
private theorem box12133_0_gram53_checked : box12133_0_gram53.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram51_right = true :=
  Tree.checkToFrom_close_eq box12133_0_gram53_run (by decide +kernel)

def box12133_0_gram51 : Tree 12 := .split 1 0xa041 1 8 (88111547529221) box12133_0_gram52 box12133_0_gram53
private theorem box12133_0_gram51_checked : box12133_0_gram51.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram47_right = true :=
  Tree.checkToFrom_split_eq box12133_0_gram51_run box12133_0_gram51_left_eq box12133_0_gram51_right_eq box12133_0_gram52_checked box12133_0_gram53_checked

def box12133_0_gram47 : Tree 12 := .split 10 0xb5405098b0849084904154b8b498b19891844081 1 10 (85065168438236) box12133_0_gram48 box12133_0_gram51
private theorem box12133_0_gram47_checked : box12133_0_gram47.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram31_right = true :=
  Tree.checkToFrom_split_eq box12133_0_gram47_run box12133_0_gram47_left_eq box12133_0_gram47_right_eq box12133_0_gram48_checked box12133_0_gram51_checked

def box12133_0_gram31 : Tree 12 := .split 1 0x8031 4 8 (53233834805465) box12133_0_gram32 box12133_0_gram47
private theorem box12133_0_gram31_checked : box12133_0_gram31.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram23_right = true :=
  Tree.checkToFrom_split_eq box12133_0_gram31_run box12133_0_gram31_left_eq box12133_0_gram31_right_eq box12133_0_gram32_checked box12133_0_gram47_checked

def box12133_0_gram23 : Tree 12 := .split 0 0x0 1 8 (64902393225976) box12133_0_gram24 box12133_0_gram31
private theorem box12133_0_gram23_checked : box12133_0_gram23.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box12133_0_gram23_run box12133_0_gram23_left_eq box12133_0_gram23_right_eq box12133_0_gram24_checked box12133_0_gram31_checked

def box12133_0_gram3 : Tree 12 := .split 1 0x4081 1 10 (61246738316794) box12133_0_gram4 box12133_0_gram23
theorem box12133_0_gram3_checked : box12133_0_gram3.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box12133_0_gram3_run box12133_0_gram3_left_eq box12133_0_gram3_right_eq box12133_0_gram4_checked box12133_0_gram23_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
