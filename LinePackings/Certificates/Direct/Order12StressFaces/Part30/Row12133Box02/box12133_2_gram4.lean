module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box02.Bounds

/-! # Gram checks for row 12133 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram3_left.bind (run row12133Orientation.signs 2 0x42a1a041))).map Grid.toRows)
private def box12133_2_gram4_run0 : Option (Grid 12) := box12133_2_gram4_run0Rows.map Grid.ofRows
private theorem box12133_2_gram4_run0_eq : (box12133_2_gram3_left.bind (run row12133Orientation.signs 2 0x42a1a041)) = box12133_2_gram4_run0 := by decide +kernel

private theorem box12133_2_gram4_run : box12133_2_gram3_left.bind (run row12133Orientation.signs 2 0x42a1a041) = box12133_2_gram4_run0 :=
  box12133_2_gram4_run0_eq

private def box12133_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram4_run0 0 0 1 8 (66588335732533) false).map Grid.toRows)
private def box12133_2_gram4_left : Option (Grid 12) := box12133_2_gram4_leftRows.map Grid.ofRows
private theorem box12133_2_gram4_left_eq : splitChild? row12133Orientation.signs box12133_2_gram4_run0 0 0 1 8 (66588335732533) false = box12133_2_gram4_left := by decide +kernel

private def box12133_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram4_run0 0 0 1 8 (66588335732533) true).map Grid.toRows)
private def box12133_2_gram4_right : Option (Grid 12) := box12133_2_gram4_rightRows.map Grid.ofRows
private theorem box12133_2_gram4_right_eq : splitChild? row12133Orientation.signs box12133_2_gram4_run0 0 0 1 8 (66588335732533) true = box12133_2_gram4_right := by decide +kernel

private def box12133_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram4_left.bind (run row12133Orientation.signs 4 0xa320a081a8418731))).map Grid.toRows)
private def box12133_2_gram5_run0 : Option (Grid 12) := box12133_2_gram5_run0Rows.map Grid.ofRows
private theorem box12133_2_gram5_run0_eq : (box12133_2_gram4_left.bind (run row12133Orientation.signs 4 0xa320a081a8418731)) = box12133_2_gram5_run0 := by decide +kernel

private theorem box12133_2_gram5_run : box12133_2_gram4_left.bind (run row12133Orientation.signs 4 0xa320a081a8418731) = box12133_2_gram5_run0 :=
  box12133_2_gram5_run0_eq

private def box12133_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram5_run0 0 0 4 8 (55087741612920) false).map Grid.toRows)
private def box12133_2_gram5_left : Option (Grid 12) := box12133_2_gram5_leftRows.map Grid.ofRows
private theorem box12133_2_gram5_left_eq : splitChild? row12133Orientation.signs box12133_2_gram5_run0 0 0 4 8 (55087741612920) false = box12133_2_gram5_left := by decide +kernel

private def box12133_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram5_run0 0 0 4 8 (55087741612920) true).map Grid.toRows)
private def box12133_2_gram5_right : Option (Grid 12) := box12133_2_gram5_rightRows.map Grid.ofRows
private theorem box12133_2_gram5_right_eq : splitChild? row12133Orientation.signs box12133_2_gram5_run0 0 0 4 8 (55087741612920) true = box12133_2_gram5_right := by decide +kernel

private def box12133_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram5_left.bind (run row12133Orientation.signs 12 0x87a1a871a87387a1a87387a1a873a3203240431042104081))).map Grid.toRows)
private def box12133_2_gram6_run0 : Option (Grid 12) := box12133_2_gram6_run0Rows.map Grid.ofRows
private theorem box12133_2_gram6_run0_eq : (box12133_2_gram5_left.bind (run row12133Orientation.signs 12 0x87a1a871a87387a1a87387a1a873a3203240431042104081)) = box12133_2_gram6_run0 := by decide +kernel

private theorem box12133_2_gram6_run : box12133_2_gram5_left.bind (run row12133Orientation.signs 12 0x87a1a871a87387a1a87387a1a873a3203240431042104081) = box12133_2_gram6_run0 :=
  box12133_2_gram6_run0_eq

def box12133_2_gram6 : Tree 12 := .close 12 0x87a1a871a87387a1a87387a1a873a3203240431042104081
private theorem box12133_2_gram6_checked : box12133_2_gram6.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box12133_2_gram6_run (by decide +kernel)

private def box12133_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram5_right.bind (run row12133Orientation.signs 5 0x81a7a87387a1a871a841))).map Grid.toRows)
private def box12133_2_gram7_run0 : Option (Grid 12) := box12133_2_gram7_run0Rows.map Grid.ofRows
private theorem box12133_2_gram7_run0_eq : (box12133_2_gram5_right.bind (run row12133Orientation.signs 5 0x81a7a87387a1a871a841)) = box12133_2_gram7_run0 := by decide +kernel

private theorem box12133_2_gram7_run : box12133_2_gram5_right.bind (run row12133Orientation.signs 5 0x81a7a87387a1a871a841) = box12133_2_gram7_run0 :=
  box12133_2_gram7_run0_eq

def box12133_2_gram7 : Tree 12 := .close 5 0x81a7a87387a1a871a841
private theorem box12133_2_gram7_checked : box12133_2_gram7.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box12133_2_gram7_run (by decide +kernel)

def box12133_2_gram5 : Tree 12 := .split 4 0xa320a081a8418731 4 8 (55087741612920) box12133_2_gram6 box12133_2_gram7
private theorem box12133_2_gram5_checked : box12133_2_gram5.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box12133_2_gram5_run box12133_2_gram5_left_eq box12133_2_gram5_right_eq box12133_2_gram6_checked box12133_2_gram7_checked

private def box12133_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram4_right.bind (run row12133Orientation.signs 2 0x40818731))).map Grid.toRows)
private def box12133_2_gram8_run0 : Option (Grid 12) := box12133_2_gram8_run0Rows.map Grid.ofRows
private theorem box12133_2_gram8_run0_eq : (box12133_2_gram4_right.bind (run row12133Orientation.signs 2 0x40818731)) = box12133_2_gram8_run0 := by decide +kernel

private theorem box12133_2_gram8_run : box12133_2_gram4_right.bind (run row12133Orientation.signs 2 0x40818731) = box12133_2_gram8_run0 :=
  box12133_2_gram8_run0_eq

private def box12133_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram8_run0 0 0 4 8 (55087741612920) false).map Grid.toRows)
private def box12133_2_gram8_left : Option (Grid 12) := box12133_2_gram8_leftRows.map Grid.ofRows
private theorem box12133_2_gram8_left_eq : splitChild? row12133Orientation.signs box12133_2_gram8_run0 0 0 4 8 (55087741612920) false = box12133_2_gram8_left := by decide +kernel

private def box12133_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram8_run0 0 0 4 8 (55087741612920) true).map Grid.toRows)
private def box12133_2_gram8_right : Option (Grid 12) := box12133_2_gram8_rightRows.map Grid.ofRows
private theorem box12133_2_gram8_right_eq : splitChild? row12133Orientation.signs box12133_2_gram8_run0 0 0 4 8 (55087741612920) true = box12133_2_gram8_right := by decide +kernel

private def box12133_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram8_left.bind (run row12133Orientation.signs 2 0xb4984381))).map Grid.toRows)
private def box12133_2_gram9_run0 : Option (Grid 12) := box12133_2_gram9_run0Rows.map Grid.ofRows
private theorem box12133_2_gram9_run0_eq : (box12133_2_gram8_left.bind (run row12133Orientation.signs 2 0xb4984381)) = box12133_2_gram9_run0 := by decide +kernel

private theorem box12133_2_gram9_run : box12133_2_gram8_left.bind (run row12133Orientation.signs 2 0xb4984381) = box12133_2_gram9_run0 :=
  box12133_2_gram9_run0_eq

private def box12133_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram9_run0 0 0 1 10 (39396362540814) false).map Grid.toRows)
private def box12133_2_gram9_left : Option (Grid 12) := box12133_2_gram9_leftRows.map Grid.ofRows
private theorem box12133_2_gram9_left_eq : splitChild? row12133Orientation.signs box12133_2_gram9_run0 0 0 1 10 (39396362540814) false = box12133_2_gram9_left := by decide +kernel

private def box12133_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram9_run0 0 0 1 10 (39396362540814) true).map Grid.toRows)
private def box12133_2_gram9_right : Option (Grid 12) := box12133_2_gram9_rightRows.map Grid.ofRows
private theorem box12133_2_gram9_right_eq : splitChild? row12133Orientation.signs box12133_2_gram9_run0 0 0 1 10 (39396362540814) true = box12133_2_gram9_right := by decide +kernel

private def box12133_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram9_left.bind (run row12133Orientation.signs 16 0x3240421042a121303240421021303240421021303240421042a1a850a341a041))).map Grid.toRows)
private def box12133_2_gram10_run0 : Option (Grid 12) := box12133_2_gram10_run0Rows.map Grid.ofRows
private theorem box12133_2_gram10_run0_eq : (box12133_2_gram9_left.bind (run row12133Orientation.signs 16 0x3240421042a121303240421021303240421021303240421042a1a850a341a041)) = box12133_2_gram10_run0 := by decide +kernel

private theorem box12133_2_gram10_run : box12133_2_gram9_left.bind (run row12133Orientation.signs 16 0x3240421042a121303240421021303240421021303240421042a1a850a341a041) = box12133_2_gram10_run0 :=
  box12133_2_gram10_run0_eq

private def box12133_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram10_run0 0 0 1 8 (89639644920329) false).map Grid.toRows)
private def box12133_2_gram10_left : Option (Grid 12) := box12133_2_gram10_leftRows.map Grid.ofRows
private theorem box12133_2_gram10_left_eq : splitChild? row12133Orientation.signs box12133_2_gram10_run0 0 0 1 8 (89639644920329) false = box12133_2_gram10_left := by decide +kernel

private def box12133_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram10_run0 0 0 1 8 (89639644920329) true).map Grid.toRows)
private def box12133_2_gram10_right : Option (Grid 12) := box12133_2_gram10_rightRows.map Grid.ofRows
private theorem box12133_2_gram10_right_eq : splitChild? row12133Orientation.signs box12133_2_gram10_run0 0 0 1 8 (89639644920329) true = box12133_2_gram10_right := by decide +kernel

private def box12133_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram10_left.bind (run row12133Orientation.signs 6 0x84a1a871a87387a1a8418731))).map Grid.toRows)
private def box12133_2_gram11_run0 : Option (Grid 12) := box12133_2_gram11_run0Rows.map Grid.ofRows
private theorem box12133_2_gram11_run0_eq : (box12133_2_gram10_left.bind (run row12133Orientation.signs 6 0x84a1a871a87387a1a8418731)) = box12133_2_gram11_run0 := by decide +kernel

private theorem box12133_2_gram11_run : box12133_2_gram10_left.bind (run row12133Orientation.signs 6 0x84a1a871a87387a1a8418731) = box12133_2_gram11_run0 :=
  box12133_2_gram11_run0_eq

def box12133_2_gram11 : Tree 12 := .close 6 0x84a1a871a87387a1a8418731
private theorem box12133_2_gram11_checked : box12133_2_gram11.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram10_left = true :=
  Tree.checkToFrom_close_eq box12133_2_gram11_run (by decide +kernel)

private def box12133_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram10_right.bind (run row12133Orientation.signs 30 0xb143b132b231b321432121b0b480214021303210b184b08442b3b062b4326032324021402130432042b3b24332404210b19891844381408180312130))).map Grid.toRows)
private def box12133_2_gram12_run0 : Option (Grid 12) := box12133_2_gram12_run0Rows.map Grid.ofRows
private theorem box12133_2_gram12_run0_eq : (box12133_2_gram10_right.bind (run row12133Orientation.signs 30 0xb143b132b231b321432121b0b480214021303210b184b08442b3b062b4326032324021402130432042b3b24332404210b19891844381408180312130)) = box12133_2_gram12_run0 := by decide +kernel

private theorem box12133_2_gram12_run : box12133_2_gram10_right.bind (run row12133Orientation.signs 30 0xb143b132b231b321432121b0b480214021303210b184b08442b3b062b4326032324021402130432042b3b24332404210b19891844381408180312130) = box12133_2_gram12_run0 :=
  box12133_2_gram12_run0_eq

def box12133_2_gram12 : Tree 12 := .close 30 0xb143b132b231b321432121b0b480214021303210b184b08442b3b062b4326032324021402130432042b3b24332404210b19891844381408180312130
private theorem box12133_2_gram12_checked : box12133_2_gram12.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram10_right = true :=
  Tree.checkToFrom_close_eq box12133_2_gram12_run (by decide +kernel)

def box12133_2_gram10 : Tree 12 := .split 16 0x3240421042a121303240421021303240421021303240421042a1a850a341a041 1 8 (89639644920329) box12133_2_gram11 box12133_2_gram12
private theorem box12133_2_gram10_checked : box12133_2_gram10.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram9_left = true :=
  Tree.checkToFrom_split_eq box12133_2_gram10_run box12133_2_gram10_left_eq box12133_2_gram10_right_eq box12133_2_gram11_checked box12133_2_gram12_checked

private def box12133_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram9_right.bind (run row12133Orientation.signs 3 0x3240421042a1))).map Grid.toRows)
private def box12133_2_gram13_run0 : Option (Grid 12) := box12133_2_gram13_run0Rows.map Grid.ofRows
private theorem box12133_2_gram13_run0_eq : (box12133_2_gram9_right.bind (run row12133Orientation.signs 3 0x3240421042a1)) = box12133_2_gram13_run0 := by decide +kernel

private theorem box12133_2_gram13_run : box12133_2_gram9_right.bind (run row12133Orientation.signs 3 0x3240421042a1) = box12133_2_gram13_run0 :=
  box12133_2_gram13_run0_eq

private def box12133_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram13_run0 0 0 1 8 (89639644920329) false).map Grid.toRows)
private def box12133_2_gram13_left : Option (Grid 12) := box12133_2_gram13_leftRows.map Grid.ofRows
private theorem box12133_2_gram13_left_eq : splitChild? row12133Orientation.signs box12133_2_gram13_run0 0 0 1 8 (89639644920329) false = box12133_2_gram13_left := by decide +kernel

private def box12133_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram13_run0 0 0 1 8 (89639644920329) true).map Grid.toRows)
private def box12133_2_gram13_right : Option (Grid 12) := box12133_2_gram13_rightRows.map Grid.ofRows
private theorem box12133_2_gram13_right_eq : splitChild? row12133Orientation.signs box12133_2_gram13_run0 0 0 1 8 (89639644920329) true = box12133_2_gram13_right := by decide +kernel

private def box12133_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram13_left.bind (run row12133Orientation.signs 32 0x6073706363b270b260b26372b0626032b2a172a1ba712130321021bab198a28591a2b76292a172a18240421092b872b6b2a142a12130ba85a285ba81b781b580824032404210b19882a5a984b184b084438170814081a871a841873180312130))).map Grid.toRows)
private def box12133_2_gram14_run0 : Option (Grid 12) := box12133_2_gram14_run0Rows.map Grid.ofRows
private theorem box12133_2_gram14_run0_eq : (box12133_2_gram13_left.bind (run row12133Orientation.signs 32 0x6073706363b270b260b26372b0626032b2a172a1ba712130321021bab198a28591a2b76292a172a18240421092b872b6b2a142a12130ba85a285ba81b781b580824032404210b19882a5a984b184b084438170814081a871a841873180312130)) = box12133_2_gram14_run0 := by decide +kernel

private def box12133_2_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram14_run0.bind (run row12133Orientation.signs 16 0x6073706363b270b260b26372b0626032b2a172a1ba712130321021bab198a285))).map Grid.toRows)
private def box12133_2_gram14_run32 : Option (Grid 12) := box12133_2_gram14_run32Rows.map Grid.ofRows
private theorem box12133_2_gram14_run32_eq : (box12133_2_gram14_run0.bind (run row12133Orientation.signs 16 0x6073706363b270b260b26372b0626032b2a172a1ba712130321021bab198a285)) = box12133_2_gram14_run32 := by decide +kernel

private theorem box12133_2_gram14_run : box12133_2_gram13_left.bind (run row12133Orientation.signs 48 0x6073706363b270b260b26372b0626032b2a172a1ba712130321021bab198a28591a2b76292a172a18240421092b872b6b2a142a12130ba85a285ba81b781b580824032404210b19882a5a984b184b084438170814081a871a841873180312130) = box12133_2_gram14_run32 :=
  run_from_eq row12133Orientation.signs 32 16 0x6073706363b270b260b26372b0626032b2a172a1ba712130321021bab198a28591a2b76292a172a18240421092b872b6b2a142a12130ba85a285ba81b781b580824032404210b19882a5a984b184b084438170814081a871a841873180312130 box12133_2_gram14_run0_eq (box12133_2_gram14_run32_eq)

def box12133_2_gram14 : Tree 12 := .close 48 0x6073706363b270b260b26372b0626032b2a172a1ba712130321021bab198a28591a2b76292a172a18240421092b872b6b2a142a12130ba85a285ba81b781b580824032404210b19882a5a984b184b084438170814081a871a841873180312130
private theorem box12133_2_gram14_checked : box12133_2_gram14.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram13_left = true :=
  Tree.checkToFrom_close_eq box12133_2_gram14_run (by decide +kernel)

private def box12133_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram13_right.bind (run row12133Orientation.signs 13 0x3240421042a12130b5803240b1989184b0844381708140818031))).map Grid.toRows)
private def box12133_2_gram15_run0 : Option (Grid 12) := box12133_2_gram15_run0Rows.map Grid.ofRows
private theorem box12133_2_gram15_run0_eq : (box12133_2_gram13_right.bind (run row12133Orientation.signs 13 0x3240421042a12130b5803240b1989184b0844381708140818031)) = box12133_2_gram15_run0 := by decide +kernel

private theorem box12133_2_gram15_run : box12133_2_gram13_right.bind (run row12133Orientation.signs 13 0x3240421042a12130b5803240b1989184b0844381708140818031) = box12133_2_gram15_run0 :=
  box12133_2_gram15_run0_eq

private def box12133_2_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram15_run0 0 0 4 8 (35420635768403) false).map Grid.toRows)
private def box12133_2_gram15_left : Option (Grid 12) := box12133_2_gram15_leftRows.map Grid.ofRows
private theorem box12133_2_gram15_left_eq : splitChild? row12133Orientation.signs box12133_2_gram15_run0 0 0 4 8 (35420635768403) false = box12133_2_gram15_left := by decide +kernel

private def box12133_2_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram15_run0 0 0 4 8 (35420635768403) true).map Grid.toRows)
private def box12133_2_gram15_right : Option (Grid 12) := box12133_2_gram15_rightRows.map Grid.ofRows
private theorem box12133_2_gram15_right_eq : splitChild? row12133Orientation.signs box12133_2_gram15_run0 0 0 4 8 (35420635768403) true = box12133_2_gram15_right := by decide +kernel

private def box12133_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram15_left.bind (run row12133Orientation.signs 32 0x6073706363b270b260b2b762b0626032b2a172a1ba7132402140421042b872b6ba85b762b2a172a1b580213072b6ba85a285b084b2a1b731b580824032404210b498b19882a5ba85a2859184b084804342a1ba814381a84182402130))).map Grid.toRows)
private def box12133_2_gram16_run0 : Option (Grid 12) := box12133_2_gram16_run0Rows.map Grid.ofRows
private theorem box12133_2_gram16_run0_eq : (box12133_2_gram15_left.bind (run row12133Orientation.signs 32 0x6073706363b270b260b2b762b0626032b2a172a1ba7132402140421042b872b6ba85b762b2a172a1b580213072b6ba85a285b084b2a1b731b580824032404210b498b19882a5ba85a2859184b084804342a1ba814381a84182402130)) = box12133_2_gram16_run0 := by decide +kernel

private def box12133_2_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram16_run0.bind (run row12133Orientation.signs 14 0x6073706363b270b260b2b762b0626032b2a172a1ba71324021404210))).map Grid.toRows)
private def box12133_2_gram16_run32 : Option (Grid 12) := box12133_2_gram16_run32Rows.map Grid.ofRows
private theorem box12133_2_gram16_run32_eq : (box12133_2_gram16_run0.bind (run row12133Orientation.signs 14 0x6073706363b270b260b2b762b0626032b2a172a1ba71324021404210)) = box12133_2_gram16_run32 := by decide +kernel

private theorem box12133_2_gram16_run : box12133_2_gram15_left.bind (run row12133Orientation.signs 46 0x6073706363b270b260b2b762b0626032b2a172a1ba7132402140421042b872b6ba85b762b2a172a1b580213072b6ba85a285b084b2a1b731b580824032404210b498b19882a5ba85a2859184b084804342a1ba814381a84182402130) = box12133_2_gram16_run32 :=
  run_from_eq row12133Orientation.signs 32 14 0x6073706363b270b260b2b762b0626032b2a172a1ba7132402140421042b872b6ba85b762b2a172a1b580213072b6ba85a285b084b2a1b731b580824032404210b498b19882a5ba85a2859184b084804342a1ba814381a84182402130 box12133_2_gram16_run0_eq (box12133_2_gram16_run32_eq)

def box12133_2_gram16 : Tree 12 := .close 46 0x6073706363b270b260b2b762b0626032b2a172a1ba7132402140421042b872b6ba85b762b2a172a1b580213072b6ba85a285b084b2a1b731b580824032404210b498b19882a5ba85a2859184b084804342a1ba814381a84182402130
private theorem box12133_2_gram16_checked : box12133_2_gram16.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram15_left = true :=
  Tree.checkToFrom_close_eq box12133_2_gram16_run (by decide +kernel)

private def box12133_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram15_right.bind (run row12133Orientation.signs 15 0xb276b24372b1b7a1b2a172a1ba81b731b498b198ba85a2859184a8418240))).map Grid.toRows)
private def box12133_2_gram17_run0 : Option (Grid 12) := box12133_2_gram17_run0Rows.map Grid.ofRows
private theorem box12133_2_gram17_run0_eq : (box12133_2_gram15_right.bind (run row12133Orientation.signs 15 0xb276b24372b1b7a1b2a172a1ba81b731b498b198ba85a2859184a8418240)) = box12133_2_gram17_run0 := by decide +kernel

private theorem box12133_2_gram17_run : box12133_2_gram15_right.bind (run row12133Orientation.signs 15 0xb276b24372b1b7a1b2a172a1ba81b731b498b198ba85a2859184a8418240) = box12133_2_gram17_run0 :=
  box12133_2_gram17_run0_eq

def box12133_2_gram17 : Tree 12 := .close 15 0xb276b24372b1b7a1b2a172a1ba81b731b498b198ba85a2859184a8418240
private theorem box12133_2_gram17_checked : box12133_2_gram17.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram15_right = true :=
  Tree.checkToFrom_close_eq box12133_2_gram17_run (by decide +kernel)

def box12133_2_gram15 : Tree 12 := .split 13 0x3240421042a12130b5803240b1989184b0844381708140818031 4 8 (35420635768403) box12133_2_gram16 box12133_2_gram17
private theorem box12133_2_gram15_checked : box12133_2_gram15.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram13_right = true :=
  Tree.checkToFrom_split_eq box12133_2_gram15_run box12133_2_gram15_left_eq box12133_2_gram15_right_eq box12133_2_gram16_checked box12133_2_gram17_checked

def box12133_2_gram13 : Tree 12 := .split 3 0x3240421042a1 1 8 (89639644920329) box12133_2_gram14 box12133_2_gram15
private theorem box12133_2_gram13_checked : box12133_2_gram13.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram9_right = true :=
  Tree.checkToFrom_split_eq box12133_2_gram13_run box12133_2_gram13_left_eq box12133_2_gram13_right_eq box12133_2_gram14_checked box12133_2_gram15_checked

def box12133_2_gram9 : Tree 12 := .split 2 0xb4984381 1 10 (39396362540814) box12133_2_gram10 box12133_2_gram13
private theorem box12133_2_gram9_checked : box12133_2_gram9.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram8_left = true :=
  Tree.checkToFrom_split_eq box12133_2_gram9_run box12133_2_gram9_left_eq box12133_2_gram9_right_eq box12133_2_gram10_checked box12133_2_gram13_checked

private def box12133_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram8_right.bind (run row12133Orientation.signs 12 0x32404210213032404210a850b184a0414310b498b1984081))).map Grid.toRows)
private def box12133_2_gram18_run0 : Option (Grid 12) := box12133_2_gram18_run0Rows.map Grid.ofRows
private theorem box12133_2_gram18_run0_eq : (box12133_2_gram8_right.bind (run row12133Orientation.signs 12 0x32404210213032404210a850b184a0414310b498b1984081)) = box12133_2_gram18_run0 := by decide +kernel

private theorem box12133_2_gram18_run : box12133_2_gram8_right.bind (run row12133Orientation.signs 12 0x32404210213032404210a850b184a0414310b498b1984081) = box12133_2_gram18_run0 :=
  box12133_2_gram18_run0_eq

private def box12133_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram18_run0 0 0 1 10 (39396362540814) false).map Grid.toRows)
private def box12133_2_gram18_left : Option (Grid 12) := box12133_2_gram18_leftRows.map Grid.ofRows
private theorem box12133_2_gram18_left_eq : splitChild? row12133Orientation.signs box12133_2_gram18_run0 0 0 1 10 (39396362540814) false = box12133_2_gram18_left := by decide +kernel

private def box12133_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram18_run0 0 0 1 10 (39396362540814) true).map Grid.toRows)
private def box12133_2_gram18_right : Option (Grid 12) := box12133_2_gram18_rightRows.map Grid.ofRows
private theorem box12133_2_gram18_right_eq : splitChild? row12133Orientation.signs box12133_2_gram18_run0 0 0 1 10 (39396362540814) true = box12133_2_gram18_right := by decide +kernel

private def box12133_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram18_left.bind (run row12133Orientation.signs 14 0xa87272b187a182a1b781a871a2107183b24387a142a1a081a8412130))).map Grid.toRows)
private def box12133_2_gram19_run0 : Option (Grid 12) := box12133_2_gram19_run0Rows.map Grid.ofRows
private theorem box12133_2_gram19_run0_eq : (box12133_2_gram18_left.bind (run row12133Orientation.signs 14 0xa87272b187a182a1b781a871a2107183b24387a142a1a081a8412130)) = box12133_2_gram19_run0 := by decide +kernel

private theorem box12133_2_gram19_run : box12133_2_gram18_left.bind (run row12133Orientation.signs 14 0xa87272b187a182a1b781a871a2107183b24387a142a1a081a8412130) = box12133_2_gram19_run0 :=
  box12133_2_gram19_run0_eq

def box12133_2_gram19 : Tree 12 := .close 14 0xa87272b187a182a1b781a871a2107183b24387a142a1a081a8412130
private theorem box12133_2_gram19_checked : box12133_2_gram19.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram18_left = true :=
  Tree.checkToFrom_close_eq box12133_2_gram19_run (by decide +kernel)

private def box12133_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram18_right.bind (run row12133Orientation.signs 4 0x42102130324042a1))).map Grid.toRows)
private def box12133_2_gram20_run0 : Option (Grid 12) := box12133_2_gram20_run0Rows.map Grid.ofRows
private theorem box12133_2_gram20_run0_eq : (box12133_2_gram18_right.bind (run row12133Orientation.signs 4 0x42102130324042a1)) = box12133_2_gram20_run0 := by decide +kernel

private theorem box12133_2_gram20_run : box12133_2_gram18_right.bind (run row12133Orientation.signs 4 0x42102130324042a1) = box12133_2_gram20_run0 :=
  box12133_2_gram20_run0_eq

private def box12133_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram20_run0 0 0 1 8 (89639644920329) false).map Grid.toRows)
private def box12133_2_gram20_left : Option (Grid 12) := box12133_2_gram20_leftRows.map Grid.ofRows
private theorem box12133_2_gram20_left_eq : splitChild? row12133Orientation.signs box12133_2_gram20_run0 0 0 1 8 (89639644920329) false = box12133_2_gram20_left := by decide +kernel

private def box12133_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram20_run0 0 0 1 8 (89639644920329) true).map Grid.toRows)
private def box12133_2_gram20_right : Option (Grid 12) := box12133_2_gram20_rightRows.map Grid.ofRows
private theorem box12133_2_gram20_right_eq : splitChild? row12133Orientation.signs box12133_2_gram20_run0 0 0 1 8 (89639644920329) true = box12133_2_gram20_right := by decide +kernel

private def box12133_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram20_left.bind (run row12133Orientation.signs 5 0x81a7a87387a1a381a841))).map Grid.toRows)
private def box12133_2_gram21_run0 : Option (Grid 12) := box12133_2_gram21_run0Rows.map Grid.ofRows
private theorem box12133_2_gram21_run0_eq : (box12133_2_gram20_left.bind (run row12133Orientation.signs 5 0x81a7a87387a1a381a841)) = box12133_2_gram21_run0 := by decide +kernel

private theorem box12133_2_gram21_run : box12133_2_gram20_left.bind (run row12133Orientation.signs 5 0x81a7a87387a1a381a841) = box12133_2_gram21_run0 :=
  box12133_2_gram21_run0_eq

def box12133_2_gram21 : Tree 12 := .close 5 0x81a7a87387a1a381a841
private theorem box12133_2_gram21_checked : box12133_2_gram21.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram20_left = true :=
  Tree.checkToFrom_close_eq box12133_2_gram21_run (by decide +kernel)

private def box12133_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram20_right.bind (run row12133Orientation.signs 20 0x21b772b6b276b76272b1b731b24021304210b19872b632b4b3849184b084b24342a1438140818031))).map Grid.toRows)
private def box12133_2_gram22_run0 : Option (Grid 12) := box12133_2_gram22_run0Rows.map Grid.ofRows
private theorem box12133_2_gram22_run0_eq : (box12133_2_gram20_right.bind (run row12133Orientation.signs 20 0x21b772b6b276b76272b1b731b24021304210b19872b632b4b3849184b084b24342a1438140818031)) = box12133_2_gram22_run0 := by decide +kernel

private theorem box12133_2_gram22_run : box12133_2_gram20_right.bind (run row12133Orientation.signs 20 0x21b772b6b276b76272b1b731b24021304210b19872b632b4b3849184b084b24342a1438140818031) = box12133_2_gram22_run0 :=
  box12133_2_gram22_run0_eq

def box12133_2_gram22 : Tree 12 := .close 20 0x21b772b6b276b76272b1b731b24021304210b19872b632b4b3849184b084b24342a1438140818031
private theorem box12133_2_gram22_checked : box12133_2_gram22.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram20_right = true :=
  Tree.checkToFrom_close_eq box12133_2_gram22_run (by decide +kernel)

def box12133_2_gram20 : Tree 12 := .split 4 0x42102130324042a1 1 8 (89639644920329) box12133_2_gram21 box12133_2_gram22
private theorem box12133_2_gram20_checked : box12133_2_gram20.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram18_right = true :=
  Tree.checkToFrom_split_eq box12133_2_gram20_run box12133_2_gram20_left_eq box12133_2_gram20_right_eq box12133_2_gram21_checked box12133_2_gram22_checked

def box12133_2_gram18 : Tree 12 := .split 12 0x32404210213032404210a850b184a0414310b498b1984081 1 10 (39396362540814) box12133_2_gram19 box12133_2_gram20
private theorem box12133_2_gram18_checked : box12133_2_gram18.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram8_right = true :=
  Tree.checkToFrom_split_eq box12133_2_gram18_run box12133_2_gram18_left_eq box12133_2_gram18_right_eq box12133_2_gram19_checked box12133_2_gram20_checked

def box12133_2_gram8 : Tree 12 := .split 2 0x40818731 4 8 (55087741612920) box12133_2_gram9 box12133_2_gram18
private theorem box12133_2_gram8_checked : box12133_2_gram8.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box12133_2_gram8_run box12133_2_gram8_left_eq box12133_2_gram8_right_eq box12133_2_gram9_checked box12133_2_gram18_checked

def box12133_2_gram4 : Tree 12 := .split 2 0x42a1a041 1 8 (66588335732533) box12133_2_gram5 box12133_2_gram8
theorem box12133_2_gram4_checked : box12133_2_gram4.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram3_left = true :=
  Tree.checkToFrom_split_eq box12133_2_gram4_run box12133_2_gram4_left_eq box12133_2_gram4_right_eq box12133_2_gram5_checked box12133_2_gram8_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
