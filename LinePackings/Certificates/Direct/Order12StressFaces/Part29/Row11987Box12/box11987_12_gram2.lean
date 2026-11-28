module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box12.Bounds

/-! # Gram checks for row 11987 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11987_12_gram2_run : box11987_12_gram1_left.bind (run row11987Orientation.signs 0 0x0) = box11987_12_gram1_left :=
  run_from_zero row11987Orientation.signs 0 box11987_12_gram1_left

private def box11987_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_12_gram1_left 0 0 0 7 (74252552800060) false).map Grid.toRows)
private def box11987_12_gram2_left : Option (Grid 12) := box11987_12_gram2_leftRows.map Grid.ofRows
private theorem box11987_12_gram2_left_eq : splitChild? row11987Orientation.signs box11987_12_gram1_left 0 0 0 7 (74252552800060) false = box11987_12_gram2_left := by decide +kernel

private def box11987_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_12_gram1_left 0 0 0 7 (74252552800060) true).map Grid.toRows)
private def box11987_12_gram2_right : Option (Grid 12) := box11987_12_gram2_rightRows.map Grid.ofRows
private theorem box11987_12_gram2_right_eq : splitChild? row11987Orientation.signs box11987_12_gram1_left 0 0 0 7 (74252552800060) true = box11987_12_gram2_right := by decide +kernel

private def box11987_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_12_gram2_left.bind (run row11987Orientation.signs 8 0x42705120421051a4a183407181702170))).map Grid.toRows)
private def box11987_12_gram3_run0 : Option (Grid 12) := box11987_12_gram3_run0Rows.map Grid.ofRows
private theorem box11987_12_gram3_run0_eq : (box11987_12_gram2_left.bind (run row11987Orientation.signs 8 0x42705120421051a4a183407181702170)) = box11987_12_gram3_run0 := by decide +kernel

private theorem box11987_12_gram3_run : box11987_12_gram2_left.bind (run row11987Orientation.signs 8 0x42705120421051a4a183407181702170) = box11987_12_gram3_run0 :=
  box11987_12_gram3_run0_eq

private def box11987_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_12_gram3_run0 0 0 0 5 (70153573028455) false).map Grid.toRows)
private def box11987_12_gram3_left : Option (Grid 12) := box11987_12_gram3_leftRows.map Grid.ofRows
private theorem box11987_12_gram3_left_eq : splitChild? row11987Orientation.signs box11987_12_gram3_run0 0 0 0 5 (70153573028455) false = box11987_12_gram3_left := by decide +kernel

private def box11987_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_12_gram3_run0 0 0 0 5 (70153573028455) true).map Grid.toRows)
private def box11987_12_gram3_right : Option (Grid 12) := box11987_12_gram3_rightRows.map Grid.ofRows
private theorem box11987_12_gram3_right_eq : splitChild? row11987Orientation.signs box11987_12_gram3_run0 0 0 0 5 (70153573028455) true = box11987_12_gram3_right := by decide +kernel

private def box11987_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_12_gram3_left.bind (run row11987Orientation.signs 2 0x74505420))).map Grid.toRows)
private def box11987_12_gram4_run0 : Option (Grid 12) := box11987_12_gram4_run0Rows.map Grid.ofRows
private theorem box11987_12_gram4_run0_eq : (box11987_12_gram3_left.bind (run row11987Orientation.signs 2 0x74505420)) = box11987_12_gram4_run0 := by decide +kernel

private theorem box11987_12_gram4_run : box11987_12_gram3_left.bind (run row11987Orientation.signs 2 0x74505420) = box11987_12_gram4_run0 :=
  box11987_12_gram4_run0_eq

def box11987_12_gram4 : Tree 12 := .close 2 0x74505420
private theorem box11987_12_gram4_checked : box11987_12_gram4.checkToFrom row11987Orientation.signs (fun _ => false) box11987_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box11987_12_gram4_run (by decide +kernel)

private def box11987_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_12_gram3_right.bind (run row11987Orientation.signs 1 0xa085))).map Grid.toRows)
private def box11987_12_gram5_run0 : Option (Grid 12) := box11987_12_gram5_run0Rows.map Grid.ofRows
private theorem box11987_12_gram5_run0_eq : (box11987_12_gram3_right.bind (run row11987Orientation.signs 1 0xa085)) = box11987_12_gram5_run0 := by decide +kernel

private theorem box11987_12_gram5_run : box11987_12_gram3_right.bind (run row11987Orientation.signs 1 0xa085) = box11987_12_gram5_run0 :=
  box11987_12_gram5_run0_eq

private def box11987_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_12_gram5_run0 0 0 0 7 (52452585152914) false).map Grid.toRows)
private def box11987_12_gram5_left : Option (Grid 12) := box11987_12_gram5_leftRows.map Grid.ofRows
private theorem box11987_12_gram5_left_eq : splitChild? row11987Orientation.signs box11987_12_gram5_run0 0 0 0 7 (52452585152914) false = box11987_12_gram5_left := by decide +kernel

private def box11987_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_12_gram5_run0 0 0 0 7 (52452585152914) true).map Grid.toRows)
private def box11987_12_gram5_right : Option (Grid 12) := box11987_12_gram5_rightRows.map Grid.ofRows
private theorem box11987_12_gram5_right_eq : splitChild? row11987Orientation.signs box11987_12_gram5_run0 0 0 0 7 (52452585152914) true = box11987_12_gram5_right := by decide +kernel

private def box11987_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_12_gram5_left.bind (run row11987Orientation.signs 9 0x547374524352534242515480847054704270))).map Grid.toRows)
private def box11987_12_gram6_run0 : Option (Grid 12) := box11987_12_gram6_run0Rows.map Grid.ofRows
private theorem box11987_12_gram6_run0_eq : (box11987_12_gram5_left.bind (run row11987Orientation.signs 9 0x547374524352534242515480847054704270)) = box11987_12_gram6_run0 := by decide +kernel

private theorem box11987_12_gram6_run : box11987_12_gram5_left.bind (run row11987Orientation.signs 9 0x547374524352534242515480847054704270) = box11987_12_gram6_run0 :=
  box11987_12_gram6_run0_eq

def box11987_12_gram6 : Tree 12 := .close 9 0x547374524352534242515480847054704270
private theorem box11987_12_gram6_checked : box11987_12_gram6.checkToFrom row11987Orientation.signs (fun _ => false) box11987_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box11987_12_gram6_run (by decide +kernel)

private def box11987_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_12_gram5_right.bind (run row11987Orientation.signs 4 0xa074427140717130))).map Grid.toRows)
private def box11987_12_gram7_run0 : Option (Grid 12) := box11987_12_gram7_run0Rows.map Grid.ofRows
private theorem box11987_12_gram7_run0_eq : (box11987_12_gram5_right.bind (run row11987Orientation.signs 4 0xa074427140717130)) = box11987_12_gram7_run0 := by decide +kernel

private theorem box11987_12_gram7_run : box11987_12_gram5_right.bind (run row11987Orientation.signs 4 0xa074427140717130) = box11987_12_gram7_run0 :=
  box11987_12_gram7_run0_eq

private def box11987_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_12_gram7_run0 0 0 0 5 (91936278800453) false).map Grid.toRows)
private def box11987_12_gram7_left : Option (Grid 12) := box11987_12_gram7_leftRows.map Grid.ofRows
private theorem box11987_12_gram7_left_eq : splitChild? row11987Orientation.signs box11987_12_gram7_run0 0 0 0 5 (91936278800453) false = box11987_12_gram7_left := by decide +kernel

private def box11987_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_12_gram7_run0 0 0 0 5 (91936278800453) true).map Grid.toRows)
private def box11987_12_gram7_right : Option (Grid 12) := box11987_12_gram7_rightRows.map Grid.ofRows
private theorem box11987_12_gram7_right_eq : splitChild? row11987Orientation.signs box11987_12_gram7_run0 0 0 0 5 (91936278800453) true = box11987_12_gram7_right := by decide +kernel

private def box11987_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_12_gram7_left.bind (run row11987Orientation.signs 2 0x74505420))).map Grid.toRows)
private def box11987_12_gram8_run0 : Option (Grid 12) := box11987_12_gram8_run0Rows.map Grid.ofRows
private theorem box11987_12_gram8_run0_eq : (box11987_12_gram7_left.bind (run row11987Orientation.signs 2 0x74505420)) = box11987_12_gram8_run0 := by decide +kernel

private theorem box11987_12_gram8_run : box11987_12_gram7_left.bind (run row11987Orientation.signs 2 0x74505420) = box11987_12_gram8_run0 :=
  box11987_12_gram8_run0_eq

def box11987_12_gram8 : Tree 12 := .close 2 0x74505420
private theorem box11987_12_gram8_checked : box11987_12_gram8.checkToFrom row11987Orientation.signs (fun _ => false) box11987_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box11987_12_gram8_run (by decide +kernel)

private def box11987_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_12_gram7_right.bind (run row11987Orientation.signs 11 0x74304310407550747054407154707450407554a0a075))).map Grid.toRows)
private def box11987_12_gram9_run0 : Option (Grid 12) := box11987_12_gram9_run0Rows.map Grid.ofRows
private theorem box11987_12_gram9_run0_eq : (box11987_12_gram7_right.bind (run row11987Orientation.signs 11 0x74304310407550747054407154707450407554a0a075)) = box11987_12_gram9_run0 := by decide +kernel

private theorem box11987_12_gram9_run : box11987_12_gram7_right.bind (run row11987Orientation.signs 11 0x74304310407550747054407154707450407554a0a075) = box11987_12_gram9_run0 :=
  box11987_12_gram9_run0_eq

def box11987_12_gram9 : Tree 12 := .close 11 0x74304310407550747054407154707450407554a0a075
private theorem box11987_12_gram9_checked : box11987_12_gram9.checkToFrom row11987Orientation.signs (fun _ => false) box11987_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box11987_12_gram9_run (by decide +kernel)

def box11987_12_gram7 : Tree 12 := .split 4 0xa074427140717130 0 5 (91936278800453) box11987_12_gram8 box11987_12_gram9
private theorem box11987_12_gram7_checked : box11987_12_gram7.checkToFrom row11987Orientation.signs (fun _ => false) box11987_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box11987_12_gram7_run box11987_12_gram7_left_eq box11987_12_gram7_right_eq box11987_12_gram8_checked box11987_12_gram9_checked

def box11987_12_gram5 : Tree 12 := .split 1 0xa085 0 7 (52452585152914) box11987_12_gram6 box11987_12_gram7
private theorem box11987_12_gram5_checked : box11987_12_gram5.checkToFrom row11987Orientation.signs (fun _ => false) box11987_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box11987_12_gram5_run box11987_12_gram5_left_eq box11987_12_gram5_right_eq box11987_12_gram6_checked box11987_12_gram7_checked

def box11987_12_gram3 : Tree 12 := .split 8 0x42705120421051a4a183407181702170 0 5 (70153573028455) box11987_12_gram4 box11987_12_gram5
private theorem box11987_12_gram3_checked : box11987_12_gram3.checkToFrom row11987Orientation.signs (fun _ => false) box11987_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box11987_12_gram3_run box11987_12_gram3_left_eq box11987_12_gram3_right_eq box11987_12_gram4_checked box11987_12_gram5_checked

private def box11987_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_12_gram2_right.bind (run row11987Orientation.signs 5 0x42102130b07240713270))).map Grid.toRows)
private def box11987_12_gram10_run0 : Option (Grid 12) := box11987_12_gram10_run0Rows.map Grid.ofRows
private theorem box11987_12_gram10_run0_eq : (box11987_12_gram2_right.bind (run row11987Orientation.signs 5 0x42102130b07240713270)) = box11987_12_gram10_run0 := by decide +kernel

private theorem box11987_12_gram10_run : box11987_12_gram2_right.bind (run row11987Orientation.signs 5 0x42102130b07240713270) = box11987_12_gram10_run0 :=
  box11987_12_gram10_run0_eq

private def box11987_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_12_gram10_run0 0 0 0 5 (70153573028455) false).map Grid.toRows)
private def box11987_12_gram10_left : Option (Grid 12) := box11987_12_gram10_leftRows.map Grid.ofRows
private theorem box11987_12_gram10_left_eq : splitChild? row11987Orientation.signs box11987_12_gram10_run0 0 0 0 5 (70153573028455) false = box11987_12_gram10_left := by decide +kernel

private def box11987_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_12_gram10_run0 0 0 0 5 (70153573028455) true).map Grid.toRows)
private def box11987_12_gram10_right : Option (Grid 12) := box11987_12_gram10_rightRows.map Grid.ofRows
private theorem box11987_12_gram10_right_eq : splitChild? row11987Orientation.signs box11987_12_gram10_run0 0 0 0 5 (70153573028455) true = box11987_12_gram10_right := by decide +kernel

private theorem box11987_12_gram11_run : box11987_12_gram10_left.bind (run row11987Orientation.signs 0 0x0) = box11987_12_gram10_left :=
  run_from_zero row11987Orientation.signs 0 box11987_12_gram10_left

private def box11987_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_12_gram10_left 0 0 0 7 (96052520447206) false).map Grid.toRows)
private def box11987_12_gram11_left : Option (Grid 12) := box11987_12_gram11_leftRows.map Grid.ofRows
private theorem box11987_12_gram11_left_eq : splitChild? row11987Orientation.signs box11987_12_gram10_left 0 0 0 7 (96052520447206) false = box11987_12_gram11_left := by decide +kernel

private def box11987_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_12_gram10_left 0 0 0 7 (96052520447206) true).map Grid.toRows)
private def box11987_12_gram11_right : Option (Grid 12) := box11987_12_gram11_rightRows.map Grid.ofRows
private theorem box11987_12_gram11_right_eq : splitChild? row11987Orientation.signs box11987_12_gram10_left 0 0 0 7 (96052520447206) true = box11987_12_gram11_right := by decide +kernel

private def box11987_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_12_gram11_left.bind (run row11987Orientation.signs 4 0x5480847054708750))).map Grid.toRows)
private def box11987_12_gram12_run0 : Option (Grid 12) := box11987_12_gram12_run0Rows.map Grid.ofRows
private theorem box11987_12_gram12_run0_eq : (box11987_12_gram11_left.bind (run row11987Orientation.signs 4 0x5480847054708750)) = box11987_12_gram12_run0 := by decide +kernel

private theorem box11987_12_gram12_run : box11987_12_gram11_left.bind (run row11987Orientation.signs 4 0x5480847054708750) = box11987_12_gram12_run0 :=
  box11987_12_gram12_run0_eq

def box11987_12_gram12 : Tree 12 := .close 4 0x5480847054708750
private theorem box11987_12_gram12_checked : box11987_12_gram12.checkToFrom row11987Orientation.signs (fun _ => false) box11987_12_gram11_left = true :=
  Tree.checkToFrom_close_eq box11987_12_gram12_run (by decide +kernel)

private def box11987_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_12_gram11_right.bind (run row11987Orientation.signs 19 0x7054704140314370745054104310407551745074705454a051405120a075a0b7a07440717130))).map Grid.toRows)
private def box11987_12_gram13_run0 : Option (Grid 12) := box11987_12_gram13_run0Rows.map Grid.ofRows
private theorem box11987_12_gram13_run0_eq : (box11987_12_gram11_right.bind (run row11987Orientation.signs 19 0x7054704140314370745054104310407551745074705454a051405120a075a0b7a07440717130)) = box11987_12_gram13_run0 := by decide +kernel

private theorem box11987_12_gram13_run : box11987_12_gram11_right.bind (run row11987Orientation.signs 19 0x7054704140314370745054104310407551745074705454a051405120a075a0b7a07440717130) = box11987_12_gram13_run0 :=
  box11987_12_gram13_run0_eq

def box11987_12_gram13 : Tree 12 := .close 19 0x7054704140314370745054104310407551745074705454a051405120a075a0b7a07440717130
private theorem box11987_12_gram13_checked : box11987_12_gram13.checkToFrom row11987Orientation.signs (fun _ => false) box11987_12_gram11_right = true :=
  Tree.checkToFrom_close_eq box11987_12_gram13_run (by decide +kernel)

def box11987_12_gram11 : Tree 12 := .split 0 0x0 0 7 (96052520447206) box11987_12_gram12 box11987_12_gram13
private theorem box11987_12_gram11_checked : box11987_12_gram11.checkToFrom row11987Orientation.signs (fun _ => false) box11987_12_gram10_left = true :=
  Tree.checkToFrom_split_eq box11987_12_gram11_run box11987_12_gram11_left_eq box11987_12_gram11_right_eq box11987_12_gram12_checked box11987_12_gram13_checked

private def box11987_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_12_gram10_right.bind (run row11987Orientation.signs 1 0xa085))).map Grid.toRows)
private def box11987_12_gram14_run0 : Option (Grid 12) := box11987_12_gram14_run0Rows.map Grid.ofRows
private theorem box11987_12_gram14_run0_eq : (box11987_12_gram10_right.bind (run row11987Orientation.signs 1 0xa085)) = box11987_12_gram14_run0 := by decide +kernel

private theorem box11987_12_gram14_run : box11987_12_gram10_right.bind (run row11987Orientation.signs 1 0xa085) = box11987_12_gram14_run0 :=
  box11987_12_gram14_run0_eq

private def box11987_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_12_gram14_run0 0 0 0 7 (96052520447206) false).map Grid.toRows)
private def box11987_12_gram14_left : Option (Grid 12) := box11987_12_gram14_leftRows.map Grid.ofRows
private theorem box11987_12_gram14_left_eq : splitChild? row11987Orientation.signs box11987_12_gram14_run0 0 0 0 7 (96052520447206) false = box11987_12_gram14_left := by decide +kernel

private def box11987_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_12_gram14_run0 0 0 0 7 (96052520447206) true).map Grid.toRows)
private def box11987_12_gram14_right : Option (Grid 12) := box11987_12_gram14_rightRows.map Grid.ofRows
private theorem box11987_12_gram14_right_eq : splitChild? row11987Orientation.signs box11987_12_gram14_run0 0 0 0 7 (96052520447206) true = box11987_12_gram14_right := by decide +kernel

private def box11987_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_12_gram14_left.bind (run row11987Orientation.signs 3 0xa07440717130))).map Grid.toRows)
private def box11987_12_gram15_run0 : Option (Grid 12) := box11987_12_gram15_run0Rows.map Grid.ofRows
private theorem box11987_12_gram15_run0_eq : (box11987_12_gram14_left.bind (run row11987Orientation.signs 3 0xa07440717130)) = box11987_12_gram15_run0 := by decide +kernel

private theorem box11987_12_gram15_run : box11987_12_gram14_left.bind (run row11987Orientation.signs 3 0xa07440717130) = box11987_12_gram15_run0 :=
  box11987_12_gram15_run0_eq

private def box11987_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_12_gram15_run0 0 0 0 5 (91936278800453) false).map Grid.toRows)
private def box11987_12_gram15_left : Option (Grid 12) := box11987_12_gram15_leftRows.map Grid.ofRows
private theorem box11987_12_gram15_left_eq : splitChild? row11987Orientation.signs box11987_12_gram15_run0 0 0 0 5 (91936278800453) false = box11987_12_gram15_left := by decide +kernel

private def box11987_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_12_gram15_run0 0 0 0 5 (91936278800453) true).map Grid.toRows)
private def box11987_12_gram15_right : Option (Grid 12) := box11987_12_gram15_rightRows.map Grid.ofRows
private theorem box11987_12_gram15_right_eq : splitChild? row11987Orientation.signs box11987_12_gram15_run0 0 0 0 5 (91936278800453) true = box11987_12_gram15_right := by decide +kernel

private def box11987_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_12_gram15_left.bind (run row11987Orientation.signs 6 0x703171404075705454a0a075))).map Grid.toRows)
private def box11987_12_gram16_run0 : Option (Grid 12) := box11987_12_gram16_run0Rows.map Grid.ofRows
private theorem box11987_12_gram16_run0_eq : (box11987_12_gram15_left.bind (run row11987Orientation.signs 6 0x703171404075705454a0a075)) = box11987_12_gram16_run0 := by decide +kernel

private theorem box11987_12_gram16_run : box11987_12_gram15_left.bind (run row11987Orientation.signs 6 0x703171404075705454a0a075) = box11987_12_gram16_run0 :=
  box11987_12_gram16_run0_eq

def box11987_12_gram16 : Tree 12 := .close 6 0x703171404075705454a0a075
private theorem box11987_12_gram16_checked : box11987_12_gram16.checkToFrom row11987Orientation.signs (fun _ => false) box11987_12_gram15_left = true :=
  Tree.checkToFrom_close_eq box11987_12_gram16_run (by decide +kernel)

private def box11987_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_12_gram15_right.bind (run row11987Orientation.signs 4 0xb085a08551708750))).map Grid.toRows)
private def box11987_12_gram17_run0 : Option (Grid 12) := box11987_12_gram17_run0Rows.map Grid.ofRows
private theorem box11987_12_gram17_run0_eq : (box11987_12_gram15_right.bind (run row11987Orientation.signs 4 0xb085a08551708750)) = box11987_12_gram17_run0 := by decide +kernel

private theorem box11987_12_gram17_run : box11987_12_gram15_right.bind (run row11987Orientation.signs 4 0xb085a08551708750) = box11987_12_gram17_run0 :=
  box11987_12_gram17_run0_eq

private def box11987_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_12_gram17_run0 0 0 0 7 (85152536623633) false).map Grid.toRows)
private def box11987_12_gram17_left : Option (Grid 12) := box11987_12_gram17_leftRows.map Grid.ofRows
private theorem box11987_12_gram17_left_eq : splitChild? row11987Orientation.signs box11987_12_gram17_run0 0 0 0 7 (85152536623633) false = box11987_12_gram17_left := by decide +kernel

private def box11987_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_12_gram17_run0 0 0 0 7 (85152536623633) true).map Grid.toRows)
private def box11987_12_gram17_right : Option (Grid 12) := box11987_12_gram17_rightRows.map Grid.ofRows
private theorem box11987_12_gram17_right_eq : splitChild? row11987Orientation.signs box11987_12_gram17_run0 0 0 0 7 (85152536623633) true = box11987_12_gram17_right := by decide +kernel

private def box11987_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_12_gram17_left.bind (run row11987Orientation.signs 32 0xa0b7b1a49084b054a183807354a0845095a8a0b787b581b5a875b1a45174b850b054a18354a0b470847043704310b0a7a07590a4a0748254427140718470817021707130))).map Grid.toRows)
private def box11987_12_gram18_run0 : Option (Grid 12) := box11987_12_gram18_run0Rows.map Grid.ofRows
private theorem box11987_12_gram18_run0_eq : (box11987_12_gram17_left.bind (run row11987Orientation.signs 32 0xa0b7b1a49084b054a183807354a0845095a8a0b787b581b5a875b1a45174b850b054a18354a0b470847043704310b0a7a07590a4a0748254427140718470817021707130)) = box11987_12_gram18_run0 := by decide +kernel

private def box11987_12_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_12_gram18_run0.bind (run row11987Orientation.signs 2 0xa0b7b1a4))).map Grid.toRows)
private def box11987_12_gram18_run32 : Option (Grid 12) := box11987_12_gram18_run32Rows.map Grid.ofRows
private theorem box11987_12_gram18_run32_eq : (box11987_12_gram18_run0.bind (run row11987Orientation.signs 2 0xa0b7b1a4)) = box11987_12_gram18_run32 := by decide +kernel

private theorem box11987_12_gram18_run : box11987_12_gram17_left.bind (run row11987Orientation.signs 34 0xa0b7b1a49084b054a183807354a0845095a8a0b787b581b5a875b1a45174b850b054a18354a0b470847043704310b0a7a07590a4a0748254427140718470817021707130) = box11987_12_gram18_run32 :=
  run_from_eq row11987Orientation.signs 32 2 0xa0b7b1a49084b054a183807354a0845095a8a0b787b581b5a875b1a45174b850b054a18354a0b470847043704310b0a7a07590a4a0748254427140718470817021707130 box11987_12_gram18_run0_eq (box11987_12_gram18_run32_eq)

private def box11987_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_12_gram18_run32 0 0 0 5 (102827631686452) false).map Grid.toRows)
private def box11987_12_gram18_left : Option (Grid 12) := box11987_12_gram18_leftRows.map Grid.ofRows
private theorem box11987_12_gram18_left_eq : splitChild? row11987Orientation.signs box11987_12_gram18_run32 0 0 0 5 (102827631686452) false = box11987_12_gram18_left := by decide +kernel

private def box11987_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_12_gram18_run32 0 0 0 5 (102827631686452) true).map Grid.toRows)
private def box11987_12_gram18_right : Option (Grid 12) := box11987_12_gram18_rightRows.map Grid.ofRows
private theorem box11987_12_gram18_right_eq : splitChild? row11987Orientation.signs box11987_12_gram18_run32 0 0 0 5 (102827631686452) true = box11987_12_gram18_right := by decide +kernel

private def box11987_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_12_gram18_left.bind (run row11987Orientation.signs 6 0x705474514051547051705120))).map Grid.toRows)
private def box11987_12_gram19_run0 : Option (Grid 12) := box11987_12_gram19_run0Rows.map Grid.ofRows
private theorem box11987_12_gram19_run0_eq : (box11987_12_gram18_left.bind (run row11987Orientation.signs 6 0x705474514051547051705120)) = box11987_12_gram19_run0 := by decide +kernel

private theorem box11987_12_gram19_run : box11987_12_gram18_left.bind (run row11987Orientation.signs 6 0x705474514051547051705120) = box11987_12_gram19_run0 :=
  box11987_12_gram19_run0_eq

def box11987_12_gram19 : Tree 12 := .close 6 0x705474514051547051705120
private theorem box11987_12_gram19_checked : box11987_12_gram19.checkToFrom row11987Orientation.signs (fun _ => false) box11987_12_gram18_left = true :=
  Tree.checkToFrom_close_eq box11987_12_gram19_run (by decide +kernel)

private def box11987_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_12_gram18_right.bind (run row11987Orientation.signs 32 0x97429732927142719741327021707240429892b6b9859785b285728593849184924391729271958032702170b85084508250725095a892b681b5b98597857285a8759384918490845174b054807354a09580b85087508450b25082504250))).map Grid.toRows)
private def box11987_12_gram20_run0 : Option (Grid 12) := box11987_12_gram20_run0Rows.map Grid.ofRows
private theorem box11987_12_gram20_run0_eq : (box11987_12_gram18_right.bind (run row11987Orientation.signs 32 0x97429732927142719741327021707240429892b6b9859785b285728593849184924391729271958032702170b85084508250725095a892b681b5b98597857285a8759384918490845174b054807354a09580b85087508450b25082504250)) = box11987_12_gram20_run0 := by decide +kernel

private def box11987_12_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_12_gram20_run0.bind (run row11987Orientation.signs 15 0x97429732927142719741327021707240429892b6b9859785b28572859384))).map Grid.toRows)
private def box11987_12_gram20_run32 : Option (Grid 12) := box11987_12_gram20_run32Rows.map Grid.ofRows
private theorem box11987_12_gram20_run32_eq : (box11987_12_gram20_run0.bind (run row11987Orientation.signs 15 0x97429732927142719741327021707240429892b6b9859785b28572859384)) = box11987_12_gram20_run32 := by decide +kernel

private theorem box11987_12_gram20_run : box11987_12_gram18_right.bind (run row11987Orientation.signs 47 0x97429732927142719741327021707240429892b6b9859785b285728593849184924391729271958032702170b85084508250725095a892b681b5b98597857285a8759384918490845174b054807354a09580b85087508450b25082504250) = box11987_12_gram20_run32 :=
  run_from_eq row11987Orientation.signs 32 15 0x97429732927142719741327021707240429892b6b9859785b285728593849184924391729271958032702170b85084508250725095a892b681b5b98597857285a8759384918490845174b054807354a09580b85087508450b25082504250 box11987_12_gram20_run0_eq (box11987_12_gram20_run32_eq)

def box11987_12_gram20 : Tree 12 := .close 47 0x97429732927142719741327021707240429892b6b9859785b285728593849184924391729271958032702170b85084508250725095a892b681b5b98597857285a8759384918490845174b054807354a09580b85087508450b25082504250
private theorem box11987_12_gram20_checked : box11987_12_gram20.checkToFrom row11987Orientation.signs (fun _ => false) box11987_12_gram18_right = true :=
  Tree.checkToFrom_close_eq box11987_12_gram20_run (by decide +kernel)

def box11987_12_gram18 : Tree 12 := .split 34 0xa0b7b1a49084b054a183807354a0845095a8a0b787b581b5a875b1a45174b850b054a18354a0b470847043704310b0a7a07590a4a0748254427140718470817021707130 0 5 (102827631686452) box11987_12_gram19 box11987_12_gram20
private theorem box11987_12_gram18_checked : box11987_12_gram18.checkToFrom row11987Orientation.signs (fun _ => false) box11987_12_gram17_left = true :=
  Tree.checkToFrom_split_eq box11987_12_gram18_run box11987_12_gram18_left_eq box11987_12_gram18_right_eq box11987_12_gram19_checked box11987_12_gram20_checked

private def box11987_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_12_gram17_right.bind (run row11987Orientation.signs 23 0x9084517482a354a0b470847043708450a250431095a853a8b875a87590a4a0748073427140713270817087507130))).map Grid.toRows)
private def box11987_12_gram21_run0 : Option (Grid 12) := box11987_12_gram21_run0Rows.map Grid.ofRows
private theorem box11987_12_gram21_run0_eq : (box11987_12_gram17_right.bind (run row11987Orientation.signs 23 0x9084517482a354a0b470847043708450a250431095a853a8b875a87590a4a0748073427140713270817087507130)) = box11987_12_gram21_run0 := by decide +kernel

private theorem box11987_12_gram21_run : box11987_12_gram17_right.bind (run row11987Orientation.signs 23 0x9084517482a354a0b470847043708450a250431095a853a8b875a87590a4a0748073427140713270817087507130) = box11987_12_gram21_run0 :=
  box11987_12_gram21_run0_eq

private def box11987_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_12_gram21_run0 0 0 0 5 (102827631686452) false).map Grid.toRows)
private def box11987_12_gram21_left : Option (Grid 12) := box11987_12_gram21_leftRows.map Grid.ofRows
private theorem box11987_12_gram21_left_eq : splitChild? row11987Orientation.signs box11987_12_gram21_run0 0 0 0 5 (102827631686452) false = box11987_12_gram21_left := by decide +kernel

private def box11987_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_12_gram21_run0 0 0 0 5 (102827631686452) true).map Grid.toRows)
private def box11987_12_gram21_right : Option (Grid 12) := box11987_12_gram21_rightRows.map Grid.ofRows
private theorem box11987_12_gram21_right_eq : splitChild? row11987Orientation.signs box11987_12_gram21_run0 0 0 0 5 (102827631686452) true = box11987_12_gram21_right := by decide +kernel

private def box11987_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_12_gram21_left.bind (run row11987Orientation.signs 32 0x40929072905297429271407197417421429892b6b985b28591a482949274a9839783918393424271958032702170b850a150a3b792b6b985b28592857285b375a075938490845174b05454a0958051808450825042505310))).map Grid.toRows)
private def box11987_12_gram22_run0 : Option (Grid 12) := box11987_12_gram22_run0Rows.map Grid.ofRows
private theorem box11987_12_gram22_run0_eq : (box11987_12_gram21_left.bind (run row11987Orientation.signs 32 0x40929072905297429271407197417421429892b6b985b28591a482949274a9839783918393424271958032702170b850a150a3b792b6b985b28592857285b375a075938490845174b05454a0958051808450825042505310)) = box11987_12_gram22_run0 := by decide +kernel

private def box11987_12_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_12_gram22_run0.bind (run row11987Orientation.signs 12 0x40929072905297429271407197417421429892b6b985b285))).map Grid.toRows)
private def box11987_12_gram22_run32 : Option (Grid 12) := box11987_12_gram22_run32Rows.map Grid.ofRows
private theorem box11987_12_gram22_run32_eq : (box11987_12_gram22_run0.bind (run row11987Orientation.signs 12 0x40929072905297429271407197417421429892b6b985b285)) = box11987_12_gram22_run32 := by decide +kernel

private theorem box11987_12_gram22_run : box11987_12_gram21_left.bind (run row11987Orientation.signs 44 0x40929072905297429271407197417421429892b6b985b28591a482949274a9839783918393424271958032702170b850a150a3b792b6b985b28592857285b375a075938490845174b05454a0958051808450825042505310) = box11987_12_gram22_run32 :=
  run_from_eq row11987Orientation.signs 32 12 0x40929072905297429271407197417421429892b6b985b28591a482949274a9839783918393424271958032702170b850a150a3b792b6b985b28592857285b375a075938490845174b05454a0958051808450825042505310 box11987_12_gram22_run0_eq (box11987_12_gram22_run32_eq)

def box11987_12_gram22 : Tree 12 := .close 44 0x40929072905297429271407197417421429892b6b985b28591a482949274a9839783918393424271958032702170b850a150a3b792b6b985b28592857285b375a075938490845174b05454a0958051808450825042505310
private theorem box11987_12_gram22_checked : box11987_12_gram22.checkToFrom row11987Orientation.signs (fun _ => false) box11987_12_gram21_left = true :=
  Tree.checkToFrom_close_eq box11987_12_gram22_run (by decide +kernel)

private def box11987_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_12_gram21_right.bind (run row11987Orientation.signs 13 0x54a05420429892b6b985b2859285a085b8759580875084508250))).map Grid.toRows)
private def box11987_12_gram23_run0 : Option (Grid 12) := box11987_12_gram23_run0Rows.map Grid.ofRows
private theorem box11987_12_gram23_run0_eq : (box11987_12_gram21_right.bind (run row11987Orientation.signs 13 0x54a05420429892b6b985b2859285a085b8759580875084508250)) = box11987_12_gram23_run0 := by decide +kernel

private theorem box11987_12_gram23_run : box11987_12_gram21_right.bind (run row11987Orientation.signs 13 0x54a05420429892b6b985b2859285a085b8759580875084508250) = box11987_12_gram23_run0 :=
  box11987_12_gram23_run0_eq

def box11987_12_gram23 : Tree 12 := .close 13 0x54a05420429892b6b985b2859285a085b8759580875084508250
private theorem box11987_12_gram23_checked : box11987_12_gram23.checkToFrom row11987Orientation.signs (fun _ => false) box11987_12_gram21_right = true :=
  Tree.checkToFrom_close_eq box11987_12_gram23_run (by decide +kernel)

def box11987_12_gram21 : Tree 12 := .split 23 0x9084517482a354a0b470847043708450a250431095a853a8b875a87590a4a0748073427140713270817087507130 0 5 (102827631686452) box11987_12_gram22 box11987_12_gram23
private theorem box11987_12_gram21_checked : box11987_12_gram21.checkToFrom row11987Orientation.signs (fun _ => false) box11987_12_gram17_right = true :=
  Tree.checkToFrom_split_eq box11987_12_gram21_run box11987_12_gram21_left_eq box11987_12_gram21_right_eq box11987_12_gram22_checked box11987_12_gram23_checked

def box11987_12_gram17 : Tree 12 := .split 4 0xb085a08551708750 0 7 (85152536623633) box11987_12_gram18 box11987_12_gram21
private theorem box11987_12_gram17_checked : box11987_12_gram17.checkToFrom row11987Orientation.signs (fun _ => false) box11987_12_gram15_right = true :=
  Tree.checkToFrom_split_eq box11987_12_gram17_run box11987_12_gram17_left_eq box11987_12_gram17_right_eq box11987_12_gram18_checked box11987_12_gram21_checked

def box11987_12_gram15 : Tree 12 := .split 3 0xa07440717130 0 5 (91936278800453) box11987_12_gram16 box11987_12_gram17
private theorem box11987_12_gram15_checked : box11987_12_gram15.checkToFrom row11987Orientation.signs (fun _ => false) box11987_12_gram14_left = true :=
  Tree.checkToFrom_split_eq box11987_12_gram15_run box11987_12_gram15_left_eq box11987_12_gram15_right_eq box11987_12_gram16_checked box11987_12_gram17_checked

private def box11987_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_12_gram14_right.bind (run row11987Orientation.signs 6 0x321021303210217072307130))).map Grid.toRows)
private def box11987_12_gram24_run0 : Option (Grid 12) := box11987_12_gram24_run0Rows.map Grid.ofRows
private theorem box11987_12_gram24_run0_eq : (box11987_12_gram14_right.bind (run row11987Orientation.signs 6 0x321021303210217072307130)) = box11987_12_gram24_run0 := by decide +kernel

private theorem box11987_12_gram24_run : box11987_12_gram14_right.bind (run row11987Orientation.signs 6 0x321021303210217072307130) = box11987_12_gram24_run0 :=
  box11987_12_gram24_run0_eq

private def box11987_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_12_gram24_run0 0 0 0 5 (91936278800453) false).map Grid.toRows)
private def box11987_12_gram24_left : Option (Grid 12) := box11987_12_gram24_leftRows.map Grid.ofRows
private theorem box11987_12_gram24_left_eq : splitChild? row11987Orientation.signs box11987_12_gram24_run0 0 0 0 5 (91936278800453) false = box11987_12_gram24_left := by decide +kernel

private def box11987_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_12_gram24_run0 0 0 0 5 (91936278800453) true).map Grid.toRows)
private def box11987_12_gram24_right : Option (Grid 12) := box11987_12_gram24_rightRows.map Grid.ofRows
private theorem box11987_12_gram24_right_eq : splitChild? row11987Orientation.signs box11987_12_gram24_run0 0 0 0 5 (91936278800453) true = box11987_12_gram24_right := by decide +kernel

private def box11987_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_12_gram24_left.bind (run row11987Orientation.signs 1 0x5120))).map Grid.toRows)
private def box11987_12_gram25_run0 : Option (Grid 12) := box11987_12_gram25_run0Rows.map Grid.ofRows
private theorem box11987_12_gram25_run0_eq : (box11987_12_gram24_left.bind (run row11987Orientation.signs 1 0x5120)) = box11987_12_gram25_run0 := by decide +kernel

private theorem box11987_12_gram25_run : box11987_12_gram24_left.bind (run row11987Orientation.signs 1 0x5120) = box11987_12_gram25_run0 :=
  box11987_12_gram25_run0_eq

private def box11987_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_12_gram25_run0 0 0 0 7 (106952504270779) false).map Grid.toRows)
private def box11987_12_gram25_left : Option (Grid 12) := box11987_12_gram25_leftRows.map Grid.ofRows
private theorem box11987_12_gram25_left_eq : splitChild? row11987Orientation.signs box11987_12_gram25_run0 0 0 0 7 (106952504270779) false = box11987_12_gram25_left := by decide +kernel

private def box11987_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_12_gram25_run0 0 0 0 7 (106952504270779) true).map Grid.toRows)
private def box11987_12_gram25_right : Option (Grid 12) := box11987_12_gram25_rightRows.map Grid.ofRows
private theorem box11987_12_gram25_right_eq : splitChild? row11987Orientation.signs box11987_12_gram25_run0 0 0 0 7 (106952504270779) true = box11987_12_gram25_right := by decide +kernel

private def box11987_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_12_gram25_left.bind (run row11987Orientation.signs 8 0x51748254427154a08470a07440717130))).map Grid.toRows)
private def box11987_12_gram26_run0 : Option (Grid 12) := box11987_12_gram26_run0Rows.map Grid.ofRows
private theorem box11987_12_gram26_run0_eq : (box11987_12_gram25_left.bind (run row11987Orientation.signs 8 0x51748254427154a08470a07440717130)) = box11987_12_gram26_run0 := by decide +kernel

private theorem box11987_12_gram26_run : box11987_12_gram25_left.bind (run row11987Orientation.signs 8 0x51748254427154a08470a07440717130) = box11987_12_gram26_run0 :=
  box11987_12_gram26_run0_eq

private def box11987_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_12_gram26_run0 0 0 0 5 (81044925914454) false).map Grid.toRows)
private def box11987_12_gram26_left : Option (Grid 12) := box11987_12_gram26_leftRows.map Grid.ofRows
private theorem box11987_12_gram26_left_eq : splitChild? row11987Orientation.signs box11987_12_gram26_run0 0 0 0 5 (81044925914454) false = box11987_12_gram26_left := by decide +kernel

private def box11987_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_12_gram26_run0 0 0 0 5 (81044925914454) true).map Grid.toRows)
private def box11987_12_gram26_right : Option (Grid 12) := box11987_12_gram26_rightRows.map Grid.ofRows
private theorem box11987_12_gram26_right_eq : splitChild? row11987Orientation.signs box11987_12_gram26_run0 0 0 0 5 (81044925914454) true = box11987_12_gram26_right := by decide +kernel

private def box11987_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_12_gram26_left.bind (run row11987Orientation.signs 11 0x10755174507471547054745140515470517074505120))).map Grid.toRows)
private def box11987_12_gram27_run0 : Option (Grid 12) := box11987_12_gram27_run0Rows.map Grid.ofRows
private theorem box11987_12_gram27_run0_eq : (box11987_12_gram26_left.bind (run row11987Orientation.signs 11 0x10755174507471547054745140515470517074505120)) = box11987_12_gram27_run0 := by decide +kernel

private theorem box11987_12_gram27_run : box11987_12_gram26_left.bind (run row11987Orientation.signs 11 0x10755174507471547054745140515470517074505120) = box11987_12_gram27_run0 :=
  box11987_12_gram27_run0_eq

def box11987_12_gram27 : Tree 12 := .close 11 0x10755174507471547054745140515470517074505120
private theorem box11987_12_gram27_checked : box11987_12_gram27.checkToFrom row11987Orientation.signs (fun _ => false) box11987_12_gram26_left = true :=
  Tree.checkToFrom_close_eq box11987_12_gram27_run (by decide +kernel)

private def box11987_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_12_gram26_right.bind (run row11987Orientation.signs 32 0x809480739062605265b192b687b5b98561746074b15492436472617276b184a054a0958043702170b850b450728593849084b0548073617276b1407184a08450b25082504250321074ba95a8a0b787b5a875b154b0548073617276b1407154a04370b850b450215064206120431074baa0b787b55174b154b054407154a0b850b45074ba51b7a0b7b05476b2617260724271407154a0b1702170b4507450b2502150a0b7b2767285b07590a45174b154b05454a0b4508250b0a5a07580738750))).map Grid.toRows)
private def box11987_12_gram28_run0 : Option (Grid 12) := box11987_12_gram28_run0Rows.map Grid.ofRows
private theorem box11987_12_gram28_run0_eq : (box11987_12_gram26_right.bind (run row11987Orientation.signs 32 0x809480739062605265b192b687b5b98561746074b15492436472617276b184a054a0958043702170b850b450728593849084b0548073617276b1407184a08450b25082504250321074ba95a8a0b787b5a875b154b0548073617276b1407154a04370b850b450215064206120431074baa0b787b55174b154b054407154a0b850b45074ba51b7a0b7b05476b2617260724271407154a0b1702170b4507450b2502150a0b7b2767285b07590a45174b154b05454a0b4508250b0a5a07580738750)) = box11987_12_gram28_run0 := by decide +kernel

private def box11987_12_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_12_gram28_run0.bind (run row11987Orientation.signs 32 0x809480739062605265b192b687b5b98561746074b15492436472617276b184a054a0958043702170b850b450728593849084b0548073617276b1407184a08450b25082504250321074ba95a8a0b787b5a875b154b0548073617276b1407154a04370b850b450215064206120431074baa0b787b55174b154b054407154a0b850))).map Grid.toRows)
private def box11987_12_gram28_run32 : Option (Grid 12) := box11987_12_gram28_run32Rows.map Grid.ofRows
private theorem box11987_12_gram28_run32_eq : (box11987_12_gram28_run0.bind (run row11987Orientation.signs 32 0x809480739062605265b192b687b5b98561746074b15492436472617276b184a054a0958043702170b850b450728593849084b0548073617276b1407184a08450b25082504250321074ba95a8a0b787b5a875b154b0548073617276b1407154a04370b850b450215064206120431074baa0b787b55174b154b054407154a0b850)) = box11987_12_gram28_run32 := by decide +kernel

private def box11987_12_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_12_gram28_run32.bind (run row11987Orientation.signs 32 0x809480739062605265b192b687b5b98561746074b15492436472617276b184a054a0958043702170b850b450728593849084b0548073617276b1407184a08450))).map Grid.toRows)
private def box11987_12_gram28_run64 : Option (Grid 12) := box11987_12_gram28_run64Rows.map Grid.ofRows
private theorem box11987_12_gram28_run64_eq : (box11987_12_gram28_run32.bind (run row11987Orientation.signs 32 0x809480739062605265b192b687b5b98561746074b15492436472617276b184a054a0958043702170b850b450728593849084b0548073617276b1407184a08450)) = box11987_12_gram28_run64 := by decide +kernel

private theorem box11987_12_gram28_run : box11987_12_gram26_right.bind (run row11987Orientation.signs 96 0x809480739062605265b192b687b5b98561746074b15492436472617276b184a054a0958043702170b850b450728593849084b0548073617276b1407184a08450b25082504250321074ba95a8a0b787b5a875b154b0548073617276b1407154a04370b850b450215064206120431074baa0b787b55174b154b054407154a0b850b45074ba51b7a0b7b05476b2617260724271407154a0b1702170b4507450b2502150a0b7b2767285b07590a45174b154b05454a0b4508250b0a5a07580738750) = box11987_12_gram28_run64 :=
  run_from_eq row11987Orientation.signs 32 64 0x809480739062605265b192b687b5b98561746074b15492436472617276b184a054a0958043702170b850b450728593849084b0548073617276b1407184a08450b25082504250321074ba95a8a0b787b5a875b154b0548073617276b1407154a04370b850b450215064206120431074baa0b787b55174b154b054407154a0b850b45074ba51b7a0b7b05476b2617260724271407154a0b1702170b4507450b2502150a0b7b2767285b07590a45174b154b05454a0b4508250b0a5a07580738750 box11987_12_gram28_run0_eq (run_from_eq row11987Orientation.signs 32 32 0x809480739062605265b192b687b5b98561746074b15492436472617276b184a054a0958043702170b850b450728593849084b0548073617276b1407184a08450b25082504250321074ba95a8a0b787b5a875b154b0548073617276b1407154a04370b850b450215064206120431074baa0b787b55174b154b054407154a0b850 box11987_12_gram28_run32_eq (box11987_12_gram28_run64_eq))

def box11987_12_gram28 : Tree 12 := .close 96 0x809480739062605265b192b687b5b98561746074b15492436472617276b184a054a0958043702170b850b450728593849084b0548073617276b1407184a08450b25082504250321074ba95a8a0b787b5a875b154b0548073617276b1407154a04370b850b450215064206120431074baa0b787b55174b154b054407154a0b850b45074ba51b7a0b7b05476b2617260724271407154a0b1702170b4507450b2502150a0b7b2767285b07590a45174b154b05454a0b4508250b0a5a07580738750
private theorem box11987_12_gram28_checked : box11987_12_gram28.checkToFrom row11987Orientation.signs (fun _ => false) box11987_12_gram26_right = true :=
  Tree.checkToFrom_close_eq box11987_12_gram28_run (by decide +kernel)

def box11987_12_gram26 : Tree 12 := .split 8 0x51748254427154a08470a07440717130 0 5 (81044925914454) box11987_12_gram27 box11987_12_gram28
private theorem box11987_12_gram26_checked : box11987_12_gram26.checkToFrom row11987Orientation.signs (fun _ => false) box11987_12_gram25_left = true :=
  Tree.checkToFrom_split_eq box11987_12_gram26_run box11987_12_gram26_left_eq box11987_12_gram26_right_eq box11987_12_gram27_checked box11987_12_gram28_checked

private def box11987_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_12_gram25_right.bind (run row11987Orientation.signs 23 0x76b24271403161204310b2854370b17082502130b276b875b0758273807361726072407132702170875072307130))).map Grid.toRows)
private def box11987_12_gram29_run0 : Option (Grid 12) := box11987_12_gram29_run0Rows.map Grid.ofRows
private theorem box11987_12_gram29_run0_eq : (box11987_12_gram25_right.bind (run row11987Orientation.signs 23 0x76b24271403161204310b2854370b17082502130b276b875b0758273807361726072407132702170875072307130)) = box11987_12_gram29_run0 := by decide +kernel

private theorem box11987_12_gram29_run : box11987_12_gram25_right.bind (run row11987Orientation.signs 23 0x76b24271403161204310b2854370b17082502130b276b875b0758273807361726072407132702170875072307130) = box11987_12_gram29_run0 :=
  box11987_12_gram29_run0_eq

private def box11987_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_12_gram29_run0 0 0 0 5 (81044925914454) false).map Grid.toRows)
private def box11987_12_gram29_left : Option (Grid 12) := box11987_12_gram29_leftRows.map Grid.ofRows
private theorem box11987_12_gram29_left_eq : splitChild? row11987Orientation.signs box11987_12_gram29_run0 0 0 0 5 (81044925914454) false = box11987_12_gram29_left := by decide +kernel

private def box11987_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_12_gram29_run0 0 0 0 5 (81044925914454) true).map Grid.toRows)
private def box11987_12_gram29_right : Option (Grid 12) := box11987_12_gram29_rightRows.map Grid.ofRows
private theorem box11987_12_gram29_right_eq : splitChild? row11987Orientation.signs box11987_12_gram29_run0 0 0 0 5 (81044925914454) true = box11987_12_gram29_right := by decide +kernel

private def box11987_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_12_gram29_left.bind (run row11987Orientation.signs 32 0x80b6b08660858694b054658264728652605276b165b14271403184a054a04370b170b850b450845042507430213043103210a0b7b07586946174b154b0546472617276b1b451403184a054a0215074304310a0b7b0a5b175a0755174b154b05454714031b4704370517082504250542051204310))).map Grid.toRows)
private def box11987_12_gram30_run0 : Option (Grid 12) := box11987_12_gram30_run0Rows.map Grid.ofRows
private theorem box11987_12_gram30_run0_eq : (box11987_12_gram29_left.bind (run row11987Orientation.signs 32 0x80b6b08660858694b054658264728652605276b165b14271403184a054a04370b170b850b450845042507430213043103210a0b7b07586946174b154b0546472617276b1b451403184a054a0215074304310a0b7b0a5b175a0755174b154b05454714031b4704370517082504250542051204310)) = box11987_12_gram30_run0 := by decide +kernel

private def box11987_12_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_12_gram30_run0.bind (run row11987Orientation.signs 26 0x80b6b08660858694b054658264728652605276b165b14271403184a054a04370b170b850b450845042507430213043103210a0b7))).map Grid.toRows)
private def box11987_12_gram30_run32 : Option (Grid 12) := box11987_12_gram30_run32Rows.map Grid.ofRows
private theorem box11987_12_gram30_run32_eq : (box11987_12_gram30_run0.bind (run row11987Orientation.signs 26 0x80b6b08660858694b054658264728652605276b165b14271403184a054a04370b170b850b450845042507430213043103210a0b7)) = box11987_12_gram30_run32 := by decide +kernel

private theorem box11987_12_gram30_run : box11987_12_gram29_left.bind (run row11987Orientation.signs 58 0x80b6b08660858694b054658264728652605276b165b14271403184a054a04370b170b850b450845042507430213043103210a0b7b07586946174b154b0546472617276b1b451403184a054a0215074304310a0b7b0a5b175a0755174b154b05454714031b4704370517082504250542051204310) = box11987_12_gram30_run32 :=
  run_from_eq row11987Orientation.signs 32 26 0x80b6b08660858694b054658264728652605276b165b14271403184a054a04370b170b850b450845042507430213043103210a0b7b07586946174b154b0546472617276b1b451403184a054a0215074304310a0b7b0a5b175a0755174b154b05454714031b4704370517082504250542051204310 box11987_12_gram30_run0_eq (box11987_12_gram30_run32_eq)

def box11987_12_gram30 : Tree 12 := .close 58 0x80b6b08660858694b054658264728652605276b165b14271403184a054a04370b170b850b450845042507430213043103210a0b7b07586946174b154b0546472617276b1b451403184a054a0215074304310a0b7b0a5b175a0755174b154b05454714031b4704370517082504250542051204310
private theorem box11987_12_gram30_checked : box11987_12_gram30.checkToFrom row11987Orientation.signs (fun _ => false) box11987_12_gram29_left = true :=
  Tree.checkToFrom_close_eq box11987_12_gram30_run (by decide +kernel)

private def box11987_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_12_gram29_right.bind (run row11987Orientation.signs 20 0x429892b6b98592439580908490a4938484a095a8a0b7b285a085b875a875b0758073875084508250))).map Grid.toRows)
private def box11987_12_gram31_run0 : Option (Grid 12) := box11987_12_gram31_run0Rows.map Grid.ofRows
private theorem box11987_12_gram31_run0_eq : (box11987_12_gram29_right.bind (run row11987Orientation.signs 20 0x429892b6b98592439580908490a4938484a095a8a0b7b285a085b875a875b0758073875084508250)) = box11987_12_gram31_run0 := by decide +kernel

private theorem box11987_12_gram31_run : box11987_12_gram29_right.bind (run row11987Orientation.signs 20 0x429892b6b98592439580908490a4938484a095a8a0b7b285a085b875a875b0758073875084508250) = box11987_12_gram31_run0 :=
  box11987_12_gram31_run0_eq

def box11987_12_gram31 : Tree 12 := .close 20 0x429892b6b98592439580908490a4938484a095a8a0b7b285a085b875a875b0758073875084508250
private theorem box11987_12_gram31_checked : box11987_12_gram31.checkToFrom row11987Orientation.signs (fun _ => false) box11987_12_gram29_right = true :=
  Tree.checkToFrom_close_eq box11987_12_gram31_run (by decide +kernel)

def box11987_12_gram29 : Tree 12 := .split 23 0x76b24271403161204310b2854370b17082502130b276b875b0758273807361726072407132702170875072307130 0 5 (81044925914454) box11987_12_gram30 box11987_12_gram31
private theorem box11987_12_gram29_checked : box11987_12_gram29.checkToFrom row11987Orientation.signs (fun _ => false) box11987_12_gram25_right = true :=
  Tree.checkToFrom_split_eq box11987_12_gram29_run box11987_12_gram29_left_eq box11987_12_gram29_right_eq box11987_12_gram30_checked box11987_12_gram31_checked

def box11987_12_gram25 : Tree 12 := .split 1 0x5120 0 7 (106952504270779) box11987_12_gram26 box11987_12_gram29
private theorem box11987_12_gram25_checked : box11987_12_gram25.checkToFrom row11987Orientation.signs (fun _ => false) box11987_12_gram24_left = true :=
  Tree.checkToFrom_split_eq box11987_12_gram25_run box11987_12_gram25_left_eq box11987_12_gram25_right_eq box11987_12_gram26_checked box11987_12_gram29_checked

private def box11987_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_12_gram24_right.bind (run row11987Orientation.signs 13 0xb276b2858250b13095a8b085a085b875b075a075827380738750))).map Grid.toRows)
private def box11987_12_gram32_run0 : Option (Grid 12) := box11987_12_gram32_run0Rows.map Grid.ofRows
private theorem box11987_12_gram32_run0_eq : (box11987_12_gram24_right.bind (run row11987Orientation.signs 13 0xb276b2858250b13095a8b085a085b875b075a075827380738750)) = box11987_12_gram32_run0 := by decide +kernel

private theorem box11987_12_gram32_run : box11987_12_gram24_right.bind (run row11987Orientation.signs 13 0xb276b2858250b13095a8b085a085b875b075a075827380738750) = box11987_12_gram32_run0 :=
  box11987_12_gram32_run0_eq

private def box11987_12_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_12_gram32_run0 0 0 0 7 (106952504270779) false).map Grid.toRows)
private def box11987_12_gram32_left : Option (Grid 12) := box11987_12_gram32_leftRows.map Grid.ofRows
private theorem box11987_12_gram32_left_eq : splitChild? row11987Orientation.signs box11987_12_gram32_run0 0 0 0 7 (106952504270779) false = box11987_12_gram32_left := by decide +kernel

private def box11987_12_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_12_gram32_run0 0 0 0 7 (106952504270779) true).map Grid.toRows)
private def box11987_12_gram32_right : Option (Grid 12) := box11987_12_gram32_rightRows.map Grid.ofRows
private theorem box11987_12_gram32_right_eq : splitChild? row11987Orientation.signs box11987_12_gram32_run0 0 0 0 7 (106952504270779) true = box11987_12_gram32_right := by decide +kernel

private def box11987_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_12_gram32_left.bind (run row11987Orientation.signs 21 0x90529042427121303210429892b6b98592859580b285908484a084508250a0b790a48073407121707130))).map Grid.toRows)
private def box11987_12_gram33_run0 : Option (Grid 12) := box11987_12_gram33_run0Rows.map Grid.ofRows
private theorem box11987_12_gram33_run0_eq : (box11987_12_gram32_left.bind (run row11987Orientation.signs 21 0x90529042427121303210429892b6b98592859580b285908484a084508250a0b790a48073407121707130)) = box11987_12_gram33_run0 := by decide +kernel

private theorem box11987_12_gram33_run : box11987_12_gram32_left.bind (run row11987Orientation.signs 21 0x90529042427121303210429892b6b98592859580b285908484a084508250a0b790a48073407121707130) = box11987_12_gram33_run0 :=
  box11987_12_gram33_run0_eq

def box11987_12_gram33 : Tree 12 := .close 21 0x90529042427121303210429892b6b98592859580b285908484a084508250a0b790a48073407121707130
private theorem box11987_12_gram33_checked : box11987_12_gram33.checkToFrom row11987Orientation.signs (fun _ => false) box11987_12_gram32_left = true :=
  Tree.checkToFrom_close_eq box11987_12_gram33_run (by decide +kernel)

private def box11987_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_12_gram32_right.bind (run row11987Orientation.signs 32 0xb0866085869486b260b26472653276b1427186b063b084a082a0a250b13021306520612053104210b3a8a0b750b7a387b276b285b875a875b0758273807376b263726172607240713270b17051702170875072307130))).map Grid.toRows)
private def box11987_12_gram34_run0 : Option (Grid 12) := box11987_12_gram34_run0Rows.map Grid.ofRows
private theorem box11987_12_gram34_run0_eq : (box11987_12_gram32_right.bind (run row11987Orientation.signs 32 0xb0866085869486b260b26472653276b1427186b063b084a082a0a250b13021306520612053104210b3a8a0b750b7a387b276b285b875a875b0758273807376b263726172607240713270b17051702170875072307130)) = box11987_12_gram34_run0 := by decide +kernel

private def box11987_12_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_12_gram34_run0.bind (run row11987Orientation.signs 11 0xb0866085869486b260b26472653276b1427186b063b0))).map Grid.toRows)
private def box11987_12_gram34_run32 : Option (Grid 12) := box11987_12_gram34_run32Rows.map Grid.ofRows
private theorem box11987_12_gram34_run32_eq : (box11987_12_gram34_run0.bind (run row11987Orientation.signs 11 0xb0866085869486b260b26472653276b1427186b063b0)) = box11987_12_gram34_run32 := by decide +kernel

private theorem box11987_12_gram34_run : box11987_12_gram32_right.bind (run row11987Orientation.signs 43 0xb0866085869486b260b26472653276b1427186b063b084a082a0a250b13021306520612053104210b3a8a0b750b7a387b276b285b875a875b0758273807376b263726172607240713270b17051702170875072307130) = box11987_12_gram34_run32 :=
  run_from_eq row11987Orientation.signs 32 11 0xb0866085869486b260b26472653276b1427186b063b084a082a0a250b13021306520612053104210b3a8a0b750b7a387b276b285b875a875b0758273807376b263726172607240713270b17051702170875072307130 box11987_12_gram34_run0_eq (box11987_12_gram34_run32_eq)

def box11987_12_gram34 : Tree 12 := .close 43 0xb0866085869486b260b26472653276b1427186b063b084a082a0a250b13021306520612053104210b3a8a0b750b7a387b276b285b875a875b0758273807376b263726172607240713270b17051702170875072307130
private theorem box11987_12_gram34_checked : box11987_12_gram34.checkToFrom row11987Orientation.signs (fun _ => false) box11987_12_gram32_right = true :=
  Tree.checkToFrom_close_eq box11987_12_gram34_run (by decide +kernel)

def box11987_12_gram32 : Tree 12 := .split 13 0xb276b2858250b13095a8b085a085b875b075a075827380738750 0 7 (106952504270779) box11987_12_gram33 box11987_12_gram34
private theorem box11987_12_gram32_checked : box11987_12_gram32.checkToFrom row11987Orientation.signs (fun _ => false) box11987_12_gram24_right = true :=
  Tree.checkToFrom_split_eq box11987_12_gram32_run box11987_12_gram32_left_eq box11987_12_gram32_right_eq box11987_12_gram33_checked box11987_12_gram34_checked

def box11987_12_gram24 : Tree 12 := .split 6 0x321021303210217072307130 0 5 (91936278800453) box11987_12_gram25 box11987_12_gram32
private theorem box11987_12_gram24_checked : box11987_12_gram24.checkToFrom row11987Orientation.signs (fun _ => false) box11987_12_gram14_right = true :=
  Tree.checkToFrom_split_eq box11987_12_gram24_run box11987_12_gram24_left_eq box11987_12_gram24_right_eq box11987_12_gram25_checked box11987_12_gram32_checked

def box11987_12_gram14 : Tree 12 := .split 1 0xa085 0 7 (96052520447206) box11987_12_gram15 box11987_12_gram24
private theorem box11987_12_gram14_checked : box11987_12_gram14.checkToFrom row11987Orientation.signs (fun _ => false) box11987_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box11987_12_gram14_run box11987_12_gram14_left_eq box11987_12_gram14_right_eq box11987_12_gram15_checked box11987_12_gram24_checked

def box11987_12_gram10 : Tree 12 := .split 5 0x42102130b07240713270 0 5 (70153573028455) box11987_12_gram11 box11987_12_gram14
private theorem box11987_12_gram10_checked : box11987_12_gram10.checkToFrom row11987Orientation.signs (fun _ => false) box11987_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box11987_12_gram10_run box11987_12_gram10_left_eq box11987_12_gram10_right_eq box11987_12_gram11_checked box11987_12_gram14_checked

def box11987_12_gram2 : Tree 12 := .split 0 0x0 0 7 (74252552800060) box11987_12_gram3 box11987_12_gram10
theorem box11987_12_gram2_checked : box11987_12_gram2.checkToFrom row11987Orientation.signs (fun _ => false) box11987_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box11987_12_gram2_run box11987_12_gram2_left_eq box11987_12_gram2_right_eq box11987_12_gram3_checked box11987_12_gram10_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
