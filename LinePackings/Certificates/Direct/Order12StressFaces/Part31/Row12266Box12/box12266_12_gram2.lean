module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Box12.Bounds

/-! # Gram checks for row 12266 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12266_12_gram2_run : box12266_12_gram1_left.bind (run row12266Orientation.signs 0 0x0) = box12266_12_gram1_left :=
  run_from_zero row12266Orientation.signs 0 box12266_12_gram1_left

private def box12266_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram1_left 0 0 3 6 (115134239152676) false).map Grid.toRows)
private def box12266_12_gram2_left : Option (Grid 12) := box12266_12_gram2_leftRows.map Grid.ofRows
private theorem box12266_12_gram2_left_eq : splitChild? row12266Orientation.signs box12266_12_gram1_left 0 0 3 6 (115134239152676) false = box12266_12_gram2_left := by decide +kernel

private def box12266_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram1_left 0 0 3 6 (115134239152676) true).map Grid.toRows)
private def box12266_12_gram2_right : Option (Grid 12) := box12266_12_gram2_rightRows.map Grid.ofRows
private theorem box12266_12_gram2_right_eq : splitChild? row12266Orientation.signs box12266_12_gram1_left 0 0 3 6 (115134239152676) true = box12266_12_gram2_right := by decide +kernel

private theorem box12266_12_gram3_run : box12266_12_gram2_left.bind (run row12266Orientation.signs 0 0x0) = box12266_12_gram2_left :=
  run_from_zero row12266Orientation.signs 0 box12266_12_gram2_left

private def box12266_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram2_left 0 0 3 4 (72088758595503) false).map Grid.toRows)
private def box12266_12_gram3_left : Option (Grid 12) := box12266_12_gram3_leftRows.map Grid.ofRows
private theorem box12266_12_gram3_left_eq : splitChild? row12266Orientation.signs box12266_12_gram2_left 0 0 3 4 (72088758595503) false = box12266_12_gram3_left := by decide +kernel

private def box12266_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram2_left 0 0 3 4 (72088758595503) true).map Grid.toRows)
private def box12266_12_gram3_right : Option (Grid 12) := box12266_12_gram3_rightRows.map Grid.ofRows
private theorem box12266_12_gram3_right_eq : splitChild? row12266Orientation.signs box12266_12_gram2_left 0 0 3 4 (72088758595503) true = box12266_12_gram3_right := by decide +kernel

private def box12266_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram3_left.bind (run row12266Orientation.signs 2 0x74314031))).map Grid.toRows)
private def box12266_12_gram4_run0 : Option (Grid 12) := box12266_12_gram4_run0Rows.map Grid.ofRows
private theorem box12266_12_gram4_run0_eq : (box12266_12_gram3_left.bind (run row12266Orientation.signs 2 0x74314031)) = box12266_12_gram4_run0 := by decide +kernel

private theorem box12266_12_gram4_run : box12266_12_gram3_left.bind (run row12266Orientation.signs 2 0x74314031) = box12266_12_gram4_run0 :=
  box12266_12_gram4_run0_eq

private def box12266_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram4_run0 0 0 4 6 (-163089952817595) false).map Grid.toRows)
private def box12266_12_gram4_left : Option (Grid 12) := box12266_12_gram4_leftRows.map Grid.ofRows
private theorem box12266_12_gram4_left_eq : splitChild? row12266Orientation.signs box12266_12_gram4_run0 0 0 4 6 (-163089952817595) false = box12266_12_gram4_left := by decide +kernel

private def box12266_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram4_run0 0 0 4 6 (-163089952817595) true).map Grid.toRows)
private def box12266_12_gram4_right : Option (Grid 12) := box12266_12_gram4_rightRows.map Grid.ofRows
private theorem box12266_12_gram4_right_eq : splitChild? row12266Orientation.signs box12266_12_gram4_run0 0 0 4 6 (-163089952817595) true = box12266_12_gram4_right := by decide +kernel

private def box12266_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram4_left.bind (run row12266Orientation.signs 6 0x429674a692a642a6a796a964))).map Grid.toRows)
private def box12266_12_gram5_run0 : Option (Grid 12) := box12266_12_gram5_run0Rows.map Grid.ofRows
private theorem box12266_12_gram5_run0_eq : (box12266_12_gram4_left.bind (run row12266Orientation.signs 6 0x429674a692a642a6a796a964)) = box12266_12_gram5_run0 := by decide +kernel

private theorem box12266_12_gram5_run : box12266_12_gram4_left.bind (run row12266Orientation.signs 6 0x429674a692a642a6a796a964) = box12266_12_gram5_run0 :=
  box12266_12_gram5_run0_eq

private def box12266_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram5_run0 0 0 3 6 (70861200318567) false).map Grid.toRows)
private def box12266_12_gram5_left : Option (Grid 12) := box12266_12_gram5_leftRows.map Grid.ofRows
private theorem box12266_12_gram5_left_eq : splitChild? row12266Orientation.signs box12266_12_gram5_run0 0 0 3 6 (70861200318567) false = box12266_12_gram5_left := by decide +kernel

private def box12266_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram5_run0 0 0 3 6 (70861200318567) true).map Grid.toRows)
private def box12266_12_gram5_right : Option (Grid 12) := box12266_12_gram5_rightRows.map Grid.ofRows
private theorem box12266_12_gram5_right_eq : splitChild? row12266Orientation.signs box12266_12_gram5_run0 0 0 3 6 (70861200318567) true = box12266_12_gram5_right := by decide +kernel

private def box12266_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram5_left.bind (run row12266Orientation.signs 1 0xa376))).map Grid.toRows)
private def box12266_12_gram6_run0 : Option (Grid 12) := box12266_12_gram6_run0Rows.map Grid.ofRows
private theorem box12266_12_gram6_run0_eq : (box12266_12_gram5_left.bind (run row12266Orientation.signs 1 0xa376)) = box12266_12_gram6_run0 := by decide +kernel

private theorem box12266_12_gram6_run : box12266_12_gram5_left.bind (run row12266Orientation.signs 1 0xa376) = box12266_12_gram6_run0 :=
  box12266_12_gram6_run0_eq

private def box12266_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram6_run0 0 0 3 4 (49338460039980) false).map Grid.toRows)
private def box12266_12_gram6_left : Option (Grid 12) := box12266_12_gram6_leftRows.map Grid.ofRows
private theorem box12266_12_gram6_left_eq : splitChild? row12266Orientation.signs box12266_12_gram6_run0 0 0 3 4 (49338460039980) false = box12266_12_gram6_left := by decide +kernel

private def box12266_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram6_run0 0 0 3 4 (49338460039980) true).map Grid.toRows)
private def box12266_12_gram6_right : Option (Grid 12) := box12266_12_gram6_rightRows.map Grid.ofRows
private theorem box12266_12_gram6_right_eq : splitChild? row12266Orientation.signs box12266_12_gram6_run0 0 0 3 4 (49338460039980) true = box12266_12_gram6_right := by decide +kernel

private def box12266_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram6_left.bind (run row12266Orientation.signs 1 0xa394))).map Grid.toRows)
private def box12266_12_gram7_run0 : Option (Grid 12) := box12266_12_gram7_run0Rows.map Grid.ofRows
private theorem box12266_12_gram7_run0_eq : (box12266_12_gram6_left.bind (run row12266Orientation.signs 1 0xa394)) = box12266_12_gram7_run0 := by decide +kernel

private theorem box12266_12_gram7_run : box12266_12_gram6_left.bind (run row12266Orientation.signs 1 0xa394) = box12266_12_gram7_run0 :=
  box12266_12_gram7_run0_eq

private def box12266_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram7_run0 0 0 4 6 (-185840251373118) false).map Grid.toRows)
private def box12266_12_gram7_left : Option (Grid 12) := box12266_12_gram7_leftRows.map Grid.ofRows
private theorem box12266_12_gram7_left_eq : splitChild? row12266Orientation.signs box12266_12_gram7_run0 0 0 4 6 (-185840251373118) false = box12266_12_gram7_left := by decide +kernel

private def box12266_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram7_run0 0 0 4 6 (-185840251373118) true).map Grid.toRows)
private def box12266_12_gram7_right : Option (Grid 12) := box12266_12_gram7_rightRows.map Grid.ofRows
private theorem box12266_12_gram7_right_eq : splitChild? row12266Orientation.signs box12266_12_gram7_run0 0 0 4 6 (-185840251373118) true = box12266_12_gram7_right := by decide +kernel

private def box12266_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram7_left.bind (run row12266Orientation.signs 2 0x63a4a364))).map Grid.toRows)
private def box12266_12_gram8_run0 : Option (Grid 12) := box12266_12_gram8_run0Rows.map Grid.ofRows
private theorem box12266_12_gram8_run0_eq : (box12266_12_gram7_left.bind (run row12266Orientation.signs 2 0x63a4a364)) = box12266_12_gram8_run0 := by decide +kernel

private theorem box12266_12_gram8_run : box12266_12_gram7_left.bind (run row12266Orientation.signs 2 0x63a4a364) = box12266_12_gram8_run0 :=
  box12266_12_gram8_run0_eq

def box12266_12_gram8 : Tree 12 := .close 2 0x63a4a364
private theorem box12266_12_gram8_checked : box12266_12_gram8.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box12266_12_gram8_run (by decide +kernel)

private def box12266_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram7_right.bind (run row12266Orientation.signs 4 0x43a6a37663a4a364))).map Grid.toRows)
private def box12266_12_gram9_run0 : Option (Grid 12) := box12266_12_gram9_run0Rows.map Grid.ofRows
private theorem box12266_12_gram9_run0_eq : (box12266_12_gram7_right.bind (run row12266Orientation.signs 4 0x43a6a37663a4a364)) = box12266_12_gram9_run0 := by decide +kernel

private theorem box12266_12_gram9_run : box12266_12_gram7_right.bind (run row12266Orientation.signs 4 0x43a6a37663a4a364) = box12266_12_gram9_run0 :=
  box12266_12_gram9_run0_eq

def box12266_12_gram9 : Tree 12 := .close 4 0x43a6a37663a4a364
private theorem box12266_12_gram9_checked : box12266_12_gram9.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box12266_12_gram9_run (by decide +kernel)

def box12266_12_gram7 : Tree 12 := .split 1 0xa394 4 6 (-185840251373118) box12266_12_gram8 box12266_12_gram9
private theorem box12266_12_gram7_checked : box12266_12_gram7.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram6_left = true :=
  Tree.checkToFrom_split_eq box12266_12_gram7_run box12266_12_gram7_left_eq box12266_12_gram7_right_eq box12266_12_gram8_checked box12266_12_gram9_checked

private def box12266_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram6_right.bind (run row12266Orientation.signs 15 0x4310407374a6a796a97474a6a796a97474a6a796a9747430706360434031))).map Grid.toRows)
private def box12266_12_gram10_run0 : Option (Grid 12) := box12266_12_gram10_run0Rows.map Grid.ofRows
private theorem box12266_12_gram10_run0_eq : (box12266_12_gram6_right.bind (run row12266Orientation.signs 15 0x4310407374a6a796a97474a6a796a97474a6a796a9747430706360434031)) = box12266_12_gram10_run0 := by decide +kernel

private theorem box12266_12_gram10_run : box12266_12_gram6_right.bind (run row12266Orientation.signs 15 0x4310407374a6a796a97474a6a796a97474a6a796a9747430706360434031) = box12266_12_gram10_run0 :=
  box12266_12_gram10_run0_eq

def box12266_12_gram10 : Tree 12 := .close 15 0x4310407374a6a796a97474a6a796a97474a6a796a9747430706360434031
private theorem box12266_12_gram10_checked : box12266_12_gram10.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram6_right = true :=
  Tree.checkToFrom_close_eq box12266_12_gram10_run (by decide +kernel)

def box12266_12_gram6 : Tree 12 := .split 1 0xa376 3 4 (49338460039980) box12266_12_gram7 box12266_12_gram10
private theorem box12266_12_gram6_checked : box12266_12_gram6.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram5_left = true :=
  Tree.checkToFrom_split_eq box12266_12_gram6_run box12266_12_gram6_left_eq box12266_12_gram6_right_eq box12266_12_gram7_checked box12266_12_gram10_checked

private def box12266_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram5_right.bind (run row12266Orientation.signs 1 0xa376))).map Grid.toRows)
private def box12266_12_gram11_run0 : Option (Grid 12) := box12266_12_gram11_run0Rows.map Grid.ofRows
private theorem box12266_12_gram11_run0_eq : (box12266_12_gram5_right.bind (run row12266Orientation.signs 1 0xa376)) = box12266_12_gram11_run0 := by decide +kernel

private theorem box12266_12_gram11_run : box12266_12_gram5_right.bind (run row12266Orientation.signs 1 0xa376) = box12266_12_gram11_run0 :=
  box12266_12_gram11_run0_eq

private def box12266_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram11_run0 0 0 3 4 (49338460039980) false).map Grid.toRows)
private def box12266_12_gram11_left : Option (Grid 12) := box12266_12_gram11_leftRows.map Grid.ofRows
private theorem box12266_12_gram11_left_eq : splitChild? row12266Orientation.signs box12266_12_gram11_run0 0 0 3 4 (49338460039980) false = box12266_12_gram11_left := by decide +kernel

private def box12266_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram11_run0 0 0 3 4 (49338460039980) true).map Grid.toRows)
private def box12266_12_gram11_right : Option (Grid 12) := box12266_12_gram11_rightRows.map Grid.ofRows
private theorem box12266_12_gram11_right_eq : splitChild? row12266Orientation.signs box12266_12_gram11_run0 0 0 3 4 (49338460039980) true = box12266_12_gram11_right := by decide +kernel

private def box12266_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram11_left.bind (run row12266Orientation.signs 8 0x63a4a36464a3a342423032a4a3944031))).map Grid.toRows)
private def box12266_12_gram12_run0 : Option (Grid 12) := box12266_12_gram12_run0Rows.map Grid.ofRows
private theorem box12266_12_gram12_run0_eq : (box12266_12_gram11_left.bind (run row12266Orientation.signs 8 0x63a4a36464a3a342423032a4a3944031)) = box12266_12_gram12_run0 := by decide +kernel

private theorem box12266_12_gram12_run : box12266_12_gram11_left.bind (run row12266Orientation.signs 8 0x63a4a36464a3a342423032a4a3944031) = box12266_12_gram12_run0 :=
  box12266_12_gram12_run0_eq

def box12266_12_gram12 : Tree 12 := .close 8 0x63a4a36464a3a342423032a4a3944031
private theorem box12266_12_gram12_checked : box12266_12_gram12.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram11_left = true :=
  Tree.checkToFrom_close_eq box12266_12_gram12_run (by decide +kernel)

private def box12266_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram11_right.bind (run row12266Orientation.signs 21 0xa24332404296a37663a492a442a3a342a7323240a37642767263a732324042767263a3423240a3944031))).map Grid.toRows)
private def box12266_12_gram13_run0 : Option (Grid 12) := box12266_12_gram13_run0Rows.map Grid.ofRows
private theorem box12266_12_gram13_run0_eq : (box12266_12_gram11_right.bind (run row12266Orientation.signs 21 0xa24332404296a37663a492a442a3a342a7323240a37642767263a732324042767263a3423240a3944031)) = box12266_12_gram13_run0 := by decide +kernel

private theorem box12266_12_gram13_run : box12266_12_gram11_right.bind (run row12266Orientation.signs 21 0xa24332404296a37663a492a442a3a342a7323240a37642767263a732324042767263a3423240a3944031) = box12266_12_gram13_run0 :=
  box12266_12_gram13_run0_eq

def box12266_12_gram13 : Tree 12 := .close 21 0xa24332404296a37663a492a442a3a342a7323240a37642767263a732324042767263a3423240a3944031
private theorem box12266_12_gram13_checked : box12266_12_gram13.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram11_right = true :=
  Tree.checkToFrom_close_eq box12266_12_gram13_run (by decide +kernel)

def box12266_12_gram11 : Tree 12 := .split 1 0xa376 3 4 (49338460039980) box12266_12_gram12 box12266_12_gram13
private theorem box12266_12_gram11_checked : box12266_12_gram11.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box12266_12_gram11_run box12266_12_gram11_left_eq box12266_12_gram11_right_eq box12266_12_gram12_checked box12266_12_gram13_checked

def box12266_12_gram5 : Tree 12 := .split 6 0x429674a692a642a6a796a964 3 6 (70861200318567) box12266_12_gram6 box12266_12_gram11
private theorem box12266_12_gram5_checked : box12266_12_gram5.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box12266_12_gram5_run box12266_12_gram5_left_eq box12266_12_gram5_right_eq box12266_12_gram6_checked box12266_12_gram11_checked

private def box12266_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram4_right.bind (run row12266Orientation.signs 1 0xa964))).map Grid.toRows)
private def box12266_12_gram14_run0 : Option (Grid 12) := box12266_12_gram14_run0Rows.map Grid.ofRows
private theorem box12266_12_gram14_run0_eq : (box12266_12_gram4_right.bind (run row12266Orientation.signs 1 0xa964)) = box12266_12_gram14_run0 := by decide +kernel

private theorem box12266_12_gram14_run : box12266_12_gram4_right.bind (run row12266Orientation.signs 1 0xa964) = box12266_12_gram14_run0 :=
  box12266_12_gram14_run0_eq

private def box12266_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram14_run0 0 0 3 6 (70861200318567) false).map Grid.toRows)
private def box12266_12_gram14_left : Option (Grid 12) := box12266_12_gram14_leftRows.map Grid.ofRows
private theorem box12266_12_gram14_left_eq : splitChild? row12266Orientation.signs box12266_12_gram14_run0 0 0 3 6 (70861200318567) false = box12266_12_gram14_left := by decide +kernel

private def box12266_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram14_run0 0 0 3 6 (70861200318567) true).map Grid.toRows)
private def box12266_12_gram14_right : Option (Grid 12) := box12266_12_gram14_rightRows.map Grid.ofRows
private theorem box12266_12_gram14_right_eq : splitChild? row12266Orientation.signs box12266_12_gram14_run0 0 0 3 6 (70861200318567) true = box12266_12_gram14_right := by decide +kernel

private def box12266_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram14_left.bind (run row12266Orientation.signs 8 0x74a6a79474a6a79474a6743070636043))).map Grid.toRows)
private def box12266_12_gram15_run0 : Option (Grid 12) := box12266_12_gram15_run0Rows.map Grid.ofRows
private theorem box12266_12_gram15_run0_eq : (box12266_12_gram14_left.bind (run row12266Orientation.signs 8 0x74a6a79474a6a79474a6743070636043)) = box12266_12_gram15_run0 := by decide +kernel

private theorem box12266_12_gram15_run : box12266_12_gram14_left.bind (run row12266Orientation.signs 8 0x74a6a79474a6a79474a6743070636043) = box12266_12_gram15_run0 :=
  box12266_12_gram15_run0_eq

private def box12266_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram15_run0 0 0 4 6 (-140339654262072) false).map Grid.toRows)
private def box12266_12_gram15_left : Option (Grid 12) := box12266_12_gram15_leftRows.map Grid.ofRows
private theorem box12266_12_gram15_left_eq : splitChild? row12266Orientation.signs box12266_12_gram15_run0 0 0 4 6 (-140339654262072) false = box12266_12_gram15_left := by decide +kernel

private def box12266_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram15_run0 0 0 4 6 (-140339654262072) true).map Grid.toRows)
private def box12266_12_gram15_right : Option (Grid 12) := box12266_12_gram15_rightRows.map Grid.ofRows
private theorem box12266_12_gram15_right_eq : splitChild? row12266Orientation.signs box12266_12_gram15_run0 0 0 4 6 (-140339654262072) true = box12266_12_gram15_right := by decide +kernel

private def box12266_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram15_left.bind (run row12266Orientation.signs 7 0x704340314310407374a6a794a964))).map Grid.toRows)
private def box12266_12_gram16_run0 : Option (Grid 12) := box12266_12_gram16_run0Rows.map Grid.ofRows
private theorem box12266_12_gram16_run0_eq : (box12266_12_gram15_left.bind (run row12266Orientation.signs 7 0x704340314310407374a6a794a964)) = box12266_12_gram16_run0 := by decide +kernel

private theorem box12266_12_gram16_run : box12266_12_gram15_left.bind (run row12266Orientation.signs 7 0x704340314310407374a6a794a964) = box12266_12_gram16_run0 :=
  box12266_12_gram16_run0_eq

def box12266_12_gram16 : Tree 12 := .close 7 0x704340314310407374a6a794a964
private theorem box12266_12_gram16_checked : box12266_12_gram16.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram15_left = true :=
  Tree.checkToFrom_close_eq box12266_12_gram16_run (by decide +kernel)

private def box12266_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram15_right.bind (run row12266Orientation.signs 9 0x307440737043743074a6a794a96470636043))).map Grid.toRows)
private def box12266_12_gram17_run0 : Option (Grid 12) := box12266_12_gram17_run0Rows.map Grid.ofRows
private theorem box12266_12_gram17_run0_eq : (box12266_12_gram15_right.bind (run row12266Orientation.signs 9 0x307440737043743074a6a794a96470636043)) = box12266_12_gram17_run0 := by decide +kernel

private theorem box12266_12_gram17_run : box12266_12_gram15_right.bind (run row12266Orientation.signs 9 0x307440737043743074a6a794a96470636043) = box12266_12_gram17_run0 :=
  box12266_12_gram17_run0_eq

def box12266_12_gram17 : Tree 12 := .close 9 0x307440737043743074a6a794a96470636043
private theorem box12266_12_gram17_checked : box12266_12_gram17.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram15_right = true :=
  Tree.checkToFrom_close_eq box12266_12_gram17_run (by decide +kernel)

def box12266_12_gram15 : Tree 12 := .split 8 0x74a6a79474a6a79474a6743070636043 4 6 (-140339654262072) box12266_12_gram16 box12266_12_gram17
private theorem box12266_12_gram15_checked : box12266_12_gram15.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram14_left = true :=
  Tree.checkToFrom_split_eq box12266_12_gram15_run box12266_12_gram15_left_eq box12266_12_gram15_right_eq box12266_12_gram16_checked box12266_12_gram17_checked

private def box12266_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram14_right.bind (run row12266Orientation.signs 12 0xa36464a343a6a37663a4a364a39493a6a39493a6a376a394))).map Grid.toRows)
private def box12266_12_gram18_run0 : Option (Grid 12) := box12266_12_gram18_run0Rows.map Grid.ofRows
private theorem box12266_12_gram18_run0_eq : (box12266_12_gram14_right.bind (run row12266Orientation.signs 12 0xa36464a343a6a37663a4a364a39493a6a39493a6a376a394)) = box12266_12_gram18_run0 := by decide +kernel

private theorem box12266_12_gram18_run : box12266_12_gram14_right.bind (run row12266Orientation.signs 12 0xa36464a343a6a37663a4a364a39493a6a39493a6a376a394) = box12266_12_gram18_run0 :=
  box12266_12_gram18_run0_eq

def box12266_12_gram18 : Tree 12 := .close 12 0xa36464a343a6a37663a4a364a39493a6a39493a6a376a394
private theorem box12266_12_gram18_checked : box12266_12_gram18.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box12266_12_gram18_run (by decide +kernel)

def box12266_12_gram14 : Tree 12 := .split 1 0xa964 3 6 (70861200318567) box12266_12_gram15 box12266_12_gram18
private theorem box12266_12_gram14_checked : box12266_12_gram14.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box12266_12_gram14_run box12266_12_gram14_left_eq box12266_12_gram14_right_eq box12266_12_gram15_checked box12266_12_gram18_checked

def box12266_12_gram4 : Tree 12 := .split 2 0x74314031 4 6 (-163089952817595) box12266_12_gram5 box12266_12_gram14
private theorem box12266_12_gram4_checked : box12266_12_gram4.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box12266_12_gram4_run box12266_12_gram4_left_eq box12266_12_gram4_right_eq box12266_12_gram5_checked box12266_12_gram14_checked

private def box12266_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram3_right.bind (run row12266Orientation.signs 1 0x4031))).map Grid.toRows)
private def box12266_12_gram19_run0 : Option (Grid 12) := box12266_12_gram19_run0Rows.map Grid.ofRows
private theorem box12266_12_gram19_run0_eq : (box12266_12_gram3_right.bind (run row12266Orientation.signs 1 0x4031)) = box12266_12_gram19_run0 := by decide +kernel

private theorem box12266_12_gram19_run : box12266_12_gram3_right.bind (run row12266Orientation.signs 1 0x4031) = box12266_12_gram19_run0 :=
  box12266_12_gram19_run0_eq

private def box12266_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram19_run0 0 0 4 6 (-163089952817595) false).map Grid.toRows)
private def box12266_12_gram19_left : Option (Grid 12) := box12266_12_gram19_leftRows.map Grid.ofRows
private theorem box12266_12_gram19_left_eq : splitChild? row12266Orientation.signs box12266_12_gram19_run0 0 0 4 6 (-163089952817595) false = box12266_12_gram19_left := by decide +kernel

private def box12266_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram19_run0 0 0 4 6 (-163089952817595) true).map Grid.toRows)
private def box12266_12_gram19_right : Option (Grid 12) := box12266_12_gram19_rightRows.map Grid.ofRows
private theorem box12266_12_gram19_right_eq : splitChild? row12266Orientation.signs box12266_12_gram19_run0 0 0 4 6 (-163089952817595) true = box12266_12_gram19_right := by decide +kernel

private def box12266_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram19_left.bind (run row12266Orientation.signs 5 0x429674a692a6a796a964))).map Grid.toRows)
private def box12266_12_gram20_run0 : Option (Grid 12) := box12266_12_gram20_run0Rows.map Grid.ofRows
private theorem box12266_12_gram20_run0_eq : (box12266_12_gram19_left.bind (run row12266Orientation.signs 5 0x429674a692a6a796a964)) = box12266_12_gram20_run0 := by decide +kernel

private theorem box12266_12_gram20_run : box12266_12_gram19_left.bind (run row12266Orientation.signs 5 0x429674a692a6a796a964) = box12266_12_gram20_run0 :=
  box12266_12_gram20_run0_eq

private def box12266_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram20_run0 0 0 3 6 (70861200318567) false).map Grid.toRows)
private def box12266_12_gram20_left : Option (Grid 12) := box12266_12_gram20_leftRows.map Grid.ofRows
private theorem box12266_12_gram20_left_eq : splitChild? row12266Orientation.signs box12266_12_gram20_run0 0 0 3 6 (70861200318567) false = box12266_12_gram20_left := by decide +kernel

private def box12266_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram20_run0 0 0 3 6 (70861200318567) true).map Grid.toRows)
private def box12266_12_gram20_right : Option (Grid 12) := box12266_12_gram20_rightRows.map Grid.ofRows
private theorem box12266_12_gram20_right_eq : splitChild? row12266Orientation.signs box12266_12_gram20_run0 0 0 3 6 (70861200318567) true = box12266_12_gram20_right := by decide +kernel

private theorem box12266_12_gram21_run : box12266_12_gram20_left.bind (run row12266Orientation.signs 0 0x0) = box12266_12_gram20_left :=
  run_from_zero row12266Orientation.signs 0 box12266_12_gram20_left

private def box12266_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram20_left 0 0 3 4 (94839057151026) false).map Grid.toRows)
private def box12266_12_gram21_left : Option (Grid 12) := box12266_12_gram21_leftRows.map Grid.ofRows
private theorem box12266_12_gram21_left_eq : splitChild? row12266Orientation.signs box12266_12_gram20_left 0 0 3 4 (94839057151026) false = box12266_12_gram21_left := by decide +kernel

private def box12266_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram20_left 0 0 3 4 (94839057151026) true).map Grid.toRows)
private def box12266_12_gram21_right : Option (Grid 12) := box12266_12_gram21_rightRows.map Grid.ofRows
private theorem box12266_12_gram21_right_eq : splitChild? row12266Orientation.signs box12266_12_gram20_left 0 0 3 4 (94839057151026) true = box12266_12_gram21_right := by decide +kernel

private def box12266_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram21_left.bind (run row12266Orientation.signs 9 0x423132407430213042637063604340313240))).map Grid.toRows)
private def box12266_12_gram22_run0 : Option (Grid 12) := box12266_12_gram22_run0Rows.map Grid.ofRows
private theorem box12266_12_gram22_run0_eq : (box12266_12_gram21_left.bind (run row12266Orientation.signs 9 0x423132407430213042637063604340313240)) = box12266_12_gram22_run0 := by decide +kernel

private theorem box12266_12_gram22_run : box12266_12_gram21_left.bind (run row12266Orientation.signs 9 0x423132407430213042637063604340313240) = box12266_12_gram22_run0 :=
  box12266_12_gram22_run0_eq

private def box12266_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram22_run0 0 0 4 6 (-185840251373118) false).map Grid.toRows)
private def box12266_12_gram22_left : Option (Grid 12) := box12266_12_gram22_leftRows.map Grid.ofRows
private theorem box12266_12_gram22_left_eq : splitChild? row12266Orientation.signs box12266_12_gram22_run0 0 0 4 6 (-185840251373118) false = box12266_12_gram22_left := by decide +kernel

private def box12266_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram22_run0 0 0 4 6 (-185840251373118) true).map Grid.toRows)
private def box12266_12_gram22_right : Option (Grid 12) := box12266_12_gram22_rightRows.map Grid.ofRows
private theorem box12266_12_gram22_right_eq : splitChild? row12266Orientation.signs box12266_12_gram22_run0 0 0 4 6 (-185840251373118) true = box12266_12_gram22_right := by decide +kernel

private def box12266_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram22_left.bind (run row12266Orientation.signs 24 0x706460734073704374a6a74242317430213070947263724390626032324042964231213072a974a692a6a796a9643240))).map Grid.toRows)
private def box12266_12_gram23_run0 : Option (Grid 12) := box12266_12_gram23_run0Rows.map Grid.ofRows
private theorem box12266_12_gram23_run0_eq : (box12266_12_gram22_left.bind (run row12266Orientation.signs 24 0x706460734073704374a6a74242317430213070947263724390626032324042964231213072a974a692a6a796a9643240)) = box12266_12_gram23_run0 := by decide +kernel

private theorem box12266_12_gram23_run : box12266_12_gram22_left.bind (run row12266Orientation.signs 24 0x706460734073704374a6a74242317430213070947263724390626032324042964231213072a974a692a6a796a9643240) = box12266_12_gram23_run0 :=
  box12266_12_gram23_run0_eq

def box12266_12_gram23 : Tree 12 := .close 24 0x706460734073704374a6a74242317430213070947263724390626032324042964231213072a974a692a6a796a9643240
private theorem box12266_12_gram23_checked : box12266_12_gram23.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram22_left = true :=
  Tree.checkToFrom_close_eq box12266_12_gram23_run (by decide +kernel)

private def box12266_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram22_right.bind (run row12266Orientation.signs 4 0x704374a6a794a964))).map Grid.toRows)
private def box12266_12_gram24_run0 : Option (Grid 12) := box12266_12_gram24_run0Rows.map Grid.ofRows
private theorem box12266_12_gram24_run0_eq : (box12266_12_gram22_right.bind (run row12266Orientation.signs 4 0x704374a6a794a964)) = box12266_12_gram24_run0 := by decide +kernel

private theorem box12266_12_gram24_run : box12266_12_gram22_right.bind (run row12266Orientation.signs 4 0x704374a6a794a964) = box12266_12_gram24_run0 :=
  box12266_12_gram24_run0_eq

def box12266_12_gram24 : Tree 12 := .close 4 0x704374a6a794a964
private theorem box12266_12_gram24_checked : box12266_12_gram24.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram22_right = true :=
  Tree.checkToFrom_close_eq box12266_12_gram24_run (by decide +kernel)

def box12266_12_gram22 : Tree 12 := .split 9 0x423132407430213042637063604340313240 4 6 (-185840251373118) box12266_12_gram23 box12266_12_gram24
private theorem box12266_12_gram22_checked : box12266_12_gram22.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram21_left = true :=
  Tree.checkToFrom_split_eq box12266_12_gram22_run box12266_12_gram22_left_eq box12266_12_gram22_right_eq box12266_12_gram23_checked box12266_12_gram24_checked

private def box12266_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram21_right.bind (run row12266Orientation.signs 32 0x74a64296927472634231a7213240a1407430213074a64296a076927472632143a042603242314031a7213240a1402130431074a64296a07692747263603242314031a7213240a14074302130431074a6a07672634263706321436043a04242314031a7213240a1402130a076726342632143a04260324231a7213240a14021304310a07672634263706321436043a042603242314031324021304310426342314031324021304310426342314031324021304310426342314031324021304310a3414231403132402130431042314031324043104031))).map Grid.toRows)
private def box12266_12_gram25_run0 : Option (Grid 12) := box12266_12_gram25_run0Rows.map Grid.ofRows
private theorem box12266_12_gram25_run0_eq : (box12266_12_gram21_right.bind (run row12266Orientation.signs 32 0x74a64296927472634231a7213240a1407430213074a64296a076927472632143a042603242314031a7213240a1402130431074a64296a07692747263603242314031a7213240a14074302130431074a6a07672634263706321436043a04242314031a7213240a1402130a076726342632143a04260324231a7213240a14021304310a07672634263706321436043a042603242314031324021304310426342314031324021304310426342314031324021304310426342314031324021304310a3414231403132402130431042314031324043104031)) = box12266_12_gram25_run0 := by decide +kernel

private def box12266_12_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram25_run0.bind (run row12266Orientation.signs 32 0x74a64296927472634231a7213240a1407430213074a64296a076927472632143a042603242314031a7213240a1402130431074a64296a07692747263603242314031a7213240a14074302130431074a6a07672634263706321436043a04242314031a7213240a1402130a076726342632143a04260324231a7213240a14021304310a07672634263706321436043a042603242314031))).map Grid.toRows)
private def box12266_12_gram25_run32 : Option (Grid 12) := box12266_12_gram25_run32Rows.map Grid.ofRows
private theorem box12266_12_gram25_run32_eq : (box12266_12_gram25_run0.bind (run row12266Orientation.signs 32 0x74a64296927472634231a7213240a1407430213074a64296a076927472632143a042603242314031a7213240a1402130431074a64296a07692747263603242314031a7213240a14074302130431074a6a07672634263706321436043a04242314031a7213240a1402130a076726342632143a04260324231a7213240a14021304310a07672634263706321436043a042603242314031)) = box12266_12_gram25_run32 := by decide +kernel

private def box12266_12_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram25_run32.bind (run row12266Orientation.signs 32 0x74a64296927472634231a7213240a1407430213074a64296a076927472632143a042603242314031a7213240a1402130431074a64296a07692747263603242314031a7213240a14074302130431074a6a07672634263))).map Grid.toRows)
private def box12266_12_gram25_run64 : Option (Grid 12) := box12266_12_gram25_run64Rows.map Grid.ofRows
private theorem box12266_12_gram25_run64_eq : (box12266_12_gram25_run32.bind (run row12266Orientation.signs 32 0x74a64296927472634231a7213240a1407430213074a64296a076927472632143a042603242314031a7213240a1402130431074a64296a07692747263603242314031a7213240a14074302130431074a6a07672634263)) = box12266_12_gram25_run64 := by decide +kernel

private def box12266_12_gram25_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram25_run64.bind (run row12266Orientation.signs 11 0x74a64296927472634231a7213240a1407430213074a6))).map Grid.toRows)
private def box12266_12_gram25_run96 : Option (Grid 12) := box12266_12_gram25_run96Rows.map Grid.ofRows
private theorem box12266_12_gram25_run96_eq : (box12266_12_gram25_run64.bind (run row12266Orientation.signs 11 0x74a64296927472634231a7213240a1407430213074a6)) = box12266_12_gram25_run96 := by decide +kernel

private theorem box12266_12_gram25_run : box12266_12_gram21_right.bind (run row12266Orientation.signs 107 0x74a64296927472634231a7213240a1407430213074a64296a076927472632143a042603242314031a7213240a1402130431074a64296a07692747263603242314031a7213240a14074302130431074a6a07672634263706321436043a04242314031a7213240a1402130a076726342632143a04260324231a7213240a14021304310a07672634263706321436043a042603242314031324021304310426342314031324021304310426342314031324021304310426342314031324021304310a3414231403132402130431042314031324043104031) = box12266_12_gram25_run96 :=
  run_from_eq row12266Orientation.signs 32 75 0x74a64296927472634231a7213240a1407430213074a64296a076927472632143a042603242314031a7213240a1402130431074a64296a07692747263603242314031a7213240a14074302130431074a6a07672634263706321436043a04242314031a7213240a1402130a076726342632143a04260324231a7213240a14021304310a07672634263706321436043a042603242314031324021304310426342314031324021304310426342314031324021304310426342314031324021304310a3414231403132402130431042314031324043104031 box12266_12_gram25_run0_eq (run_from_eq row12266Orientation.signs 32 43 0x74a64296927472634231a7213240a1407430213074a64296a076927472632143a042603242314031a7213240a1402130431074a64296a07692747263603242314031a7213240a14074302130431074a6a07672634263706321436043a04242314031a7213240a1402130a076726342632143a04260324231a7213240a14021304310a07672634263706321436043a042603242314031 box12266_12_gram25_run32_eq (run_from_eq row12266Orientation.signs 32 11 0x74a64296927472634231a7213240a1407430213074a64296a076927472632143a042603242314031a7213240a1402130431074a64296a07692747263603242314031a7213240a14074302130431074a6a07672634263 box12266_12_gram25_run64_eq (box12266_12_gram25_run96_eq)))

private def box12266_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram25_run96 0 0 4 6 (-185840251373118) false).map Grid.toRows)
private def box12266_12_gram25_left : Option (Grid 12) := box12266_12_gram25_leftRows.map Grid.ofRows
private theorem box12266_12_gram25_left_eq : splitChild? row12266Orientation.signs box12266_12_gram25_run96 0 0 4 6 (-185840251373118) false = box12266_12_gram25_left := by decide +kernel

private def box12266_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram25_run96 0 0 4 6 (-185840251373118) true).map Grid.toRows)
private def box12266_12_gram25_right : Option (Grid 12) := box12266_12_gram25_rightRows.map Grid.ofRows
private theorem box12266_12_gram25_right_eq : splitChild? row12266Orientation.signs box12266_12_gram25_run96 0 0 4 6 (-185840251373118) true = box12266_12_gram25_right := by decide +kernel

private def box12266_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram25_left.bind (run row12266Orientation.signs 32 0xa27121a0a240a140a730a130a0737143a043a372a742a342a0424231724032407430213072a94296a0767094927472639062603242314031324074302130431072a974a692a6a79642969274a96472637063604342314031324021304310))).map Grid.toRows)
private def box12266_12_gram26_run0 : Option (Grid 12) := box12266_12_gram26_run0Rows.map Grid.ofRows
private theorem box12266_12_gram26_run0_eq : (box12266_12_gram25_left.bind (run row12266Orientation.signs 32 0xa27121a0a240a140a730a130a0737143a043a372a742a342a0424231724032407430213072a94296a0767094927472639062603242314031324074302130431072a974a692a6a79642969274a96472637063604342314031324021304310)) = box12266_12_gram26_run0 := by decide +kernel

private def box12266_12_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram26_run0.bind (run row12266Orientation.signs 15 0xa27121a0a240a140a730a130a0737143a043a372a742a342a04242317240))).map Grid.toRows)
private def box12266_12_gram26_run32 : Option (Grid 12) := box12266_12_gram26_run32Rows.map Grid.ofRows
private theorem box12266_12_gram26_run32_eq : (box12266_12_gram26_run0.bind (run row12266Orientation.signs 15 0xa27121a0a240a140a730a130a0737143a043a372a742a342a04242317240)) = box12266_12_gram26_run32 := by decide +kernel

private theorem box12266_12_gram26_run : box12266_12_gram25_left.bind (run row12266Orientation.signs 47 0xa27121a0a240a140a730a130a0737143a043a372a742a342a0424231724032407430213072a94296a0767094927472639062603242314031324074302130431072a974a692a6a79642969274a96472637063604342314031324021304310) = box12266_12_gram26_run32 :=
  run_from_eq row12266Orientation.signs 32 15 0xa27121a0a240a140a730a130a0737143a043a372a742a342a0424231724032407430213072a94296a0767094927472639062603242314031324074302130431072a974a692a6a79642969274a96472637063604342314031324021304310 box12266_12_gram26_run0_eq (box12266_12_gram26_run32_eq)

def box12266_12_gram26 : Tree 12 := .close 47 0xa27121a0a240a140a730a130a0737143a043a372a742a342a0424231724032407430213072a94296a0767094927472639062603242314031324074302130431072a974a692a6a79642969274a96472637063604342314031324021304310
private theorem box12266_12_gram26_checked : box12266_12_gram26.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram25_left = true :=
  Tree.checkToFrom_close_eq box12266_12_gram26_run (by decide +kernel)

private def box12266_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram25_right.bind (run row12266Orientation.signs 10 0x74327240324074a6429692a4a794a96470636043))).map Grid.toRows)
private def box12266_12_gram27_run0 : Option (Grid 12) := box12266_12_gram27_run0Rows.map Grid.ofRows
private theorem box12266_12_gram27_run0_eq : (box12266_12_gram25_right.bind (run row12266Orientation.signs 10 0x74327240324074a6429692a4a794a96470636043)) = box12266_12_gram27_run0 := by decide +kernel

private theorem box12266_12_gram27_run : box12266_12_gram25_right.bind (run row12266Orientation.signs 10 0x74327240324074a6429692a4a794a96470636043) = box12266_12_gram27_run0 :=
  box12266_12_gram27_run0_eq

def box12266_12_gram27 : Tree 12 := .close 10 0x74327240324074a6429692a4a794a96470636043
private theorem box12266_12_gram27_checked : box12266_12_gram27.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram25_right = true :=
  Tree.checkToFrom_close_eq box12266_12_gram27_run (by decide +kernel)

def box12266_12_gram25 : Tree 12 := .split 107 0x74a64296927472634231a7213240a1407430213074a64296a076927472632143a042603242314031a7213240a1402130431074a64296a07692747263603242314031a7213240a14074302130431074a6a07672634263706321436043a04242314031a7213240a1402130a076726342632143a04260324231a7213240a14021304310a07672634263706321436043a042603242314031324021304310426342314031324021304310426342314031324021304310426342314031324021304310a3414231403132402130431042314031324043104031 4 6 (-185840251373118) box12266_12_gram26 box12266_12_gram27
private theorem box12266_12_gram25_checked : box12266_12_gram25.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram21_right = true :=
  Tree.checkToFrom_split_eq box12266_12_gram25_run box12266_12_gram25_left_eq box12266_12_gram25_right_eq box12266_12_gram26_checked box12266_12_gram27_checked

def box12266_12_gram21 : Tree 12 := .split 0 0x0 3 4 (94839057151026) box12266_12_gram22 box12266_12_gram25
private theorem box12266_12_gram21_checked : box12266_12_gram21.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram20_left = true :=
  Tree.checkToFrom_split_eq box12266_12_gram21_run box12266_12_gram21_left_eq box12266_12_gram21_right_eq box12266_12_gram22_checked box12266_12_gram25_checked

private def box12266_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram20_right.bind (run row12266Orientation.signs 2 0x93a6a376))).map Grid.toRows)
private def box12266_12_gram28_run0 : Option (Grid 12) := box12266_12_gram28_run0Rows.map Grid.ofRows
private theorem box12266_12_gram28_run0_eq : (box12266_12_gram20_right.bind (run row12266Orientation.signs 2 0x93a6a376)) = box12266_12_gram28_run0 := by decide +kernel

private theorem box12266_12_gram28_run : box12266_12_gram20_right.bind (run row12266Orientation.signs 2 0x93a6a376) = box12266_12_gram28_run0 :=
  box12266_12_gram28_run0_eq

private def box12266_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram28_run0 0 0 3 4 (94839057151026) false).map Grid.toRows)
private def box12266_12_gram28_left : Option (Grid 12) := box12266_12_gram28_leftRows.map Grid.ofRows
private theorem box12266_12_gram28_left_eq : splitChild? row12266Orientation.signs box12266_12_gram28_run0 0 0 3 4 (94839057151026) false = box12266_12_gram28_left := by decide +kernel

private def box12266_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram28_run0 0 0 3 4 (94839057151026) true).map Grid.toRows)
private def box12266_12_gram28_right : Option (Grid 12) := box12266_12_gram28_rightRows.map Grid.ofRows
private theorem box12266_12_gram28_right_eq : splitChild? row12266Orientation.signs box12266_12_gram28_run0 0 0 3 4 (94839057151026) true = box12266_12_gram28_right := by decide +kernel

private def box12266_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram28_left.bind (run row12266Orientation.signs 32 0x432042963276729442a3a2439243a3427432324074a6a37642a3a73293a6a3767263a342a7324231324021307263a3424231324021304276a394726340313240))).map Grid.toRows)
private def box12266_12_gram29_run0 : Option (Grid 12) := box12266_12_gram29_run0Rows.map Grid.ofRows
private theorem box12266_12_gram29_run0_eq : (box12266_12_gram28_left.bind (run row12266Orientation.signs 32 0x432042963276729442a3a2439243a3427432324074a6a37642a3a73293a6a3767263a342a7324231324021307263a3424231324021304276a394726340313240)) = box12266_12_gram29_run0 := by decide +kernel

private theorem box12266_12_gram29_run : box12266_12_gram28_left.bind (run row12266Orientation.signs 32 0x432042963276729442a3a2439243a3427432324074a6a37642a3a73293a6a3767263a342a7324231324021307263a3424231324021304276a394726340313240) = box12266_12_gram29_run0 :=
  box12266_12_gram29_run0_eq

def box12266_12_gram29 : Tree 12 := .close 32 0x432042963276729442a3a2439243a3427432324074a6a37642a3a73293a6a3767263a342a7324231324021307263a3424231324021304276a394726340313240
private theorem box12266_12_gram29_checked : box12266_12_gram29.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram28_left = true :=
  Tree.checkToFrom_close_eq box12266_12_gram29_run (by decide +kernel)

private def box12266_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram28_right.bind (run row12266Orientation.signs 32 0x4320429632767294927442a3a3427432324074a64296a37672639243a7324231324021304310429672639243a34242314031324021304310a39442314031324043104031))).map Grid.toRows)
private def box12266_12_gram30_run0 : Option (Grid 12) := box12266_12_gram30_run0Rows.map Grid.ofRows
private theorem box12266_12_gram30_run0_eq : (box12266_12_gram28_right.bind (run row12266Orientation.signs 32 0x4320429632767294927442a3a3427432324074a64296a37672639243a7324231324021304310429672639243a34242314031324021304310a39442314031324043104031)) = box12266_12_gram30_run0 := by decide +kernel

private def box12266_12_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram30_run0.bind (run row12266Orientation.signs 2 0x43204296))).map Grid.toRows)
private def box12266_12_gram30_run32 : Option (Grid 12) := box12266_12_gram30_run32Rows.map Grid.ofRows
private theorem box12266_12_gram30_run32_eq : (box12266_12_gram30_run0.bind (run row12266Orientation.signs 2 0x43204296)) = box12266_12_gram30_run32 := by decide +kernel

private theorem box12266_12_gram30_run : box12266_12_gram28_right.bind (run row12266Orientation.signs 34 0x4320429632767294927442a3a3427432324074a64296a37672639243a7324231324021304310429672639243a34242314031324021304310a39442314031324043104031) = box12266_12_gram30_run32 :=
  run_from_eq row12266Orientation.signs 32 2 0x4320429632767294927442a3a3427432324074a64296a37672639243a7324231324021304310429672639243a34242314031324021304310a39442314031324043104031 box12266_12_gram30_run0_eq (box12266_12_gram30_run32_eq)

def box12266_12_gram30 : Tree 12 := .close 34 0x4320429632767294927442a3a3427432324074a64296a37672639243a7324231324021304310429672639243a34242314031324021304310a39442314031324043104031
private theorem box12266_12_gram30_checked : box12266_12_gram30.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram28_right = true :=
  Tree.checkToFrom_close_eq box12266_12_gram30_run (by decide +kernel)

def box12266_12_gram28 : Tree 12 := .split 2 0x93a6a376 3 4 (94839057151026) box12266_12_gram29 box12266_12_gram30
private theorem box12266_12_gram28_checked : box12266_12_gram28.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram20_right = true :=
  Tree.checkToFrom_split_eq box12266_12_gram28_run box12266_12_gram28_left_eq box12266_12_gram28_right_eq box12266_12_gram29_checked box12266_12_gram30_checked

def box12266_12_gram20 : Tree 12 := .split 5 0x429674a692a6a796a964 3 6 (70861200318567) box12266_12_gram21 box12266_12_gram28
private theorem box12266_12_gram20_checked : box12266_12_gram20.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram19_left = true :=
  Tree.checkToFrom_split_eq box12266_12_gram20_run box12266_12_gram20_left_eq box12266_12_gram20_right_eq box12266_12_gram21_checked box12266_12_gram28_checked

private def box12266_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram19_right.bind (run row12266Orientation.signs 2 0x74a6a964))).map Grid.toRows)
private def box12266_12_gram31_run0 : Option (Grid 12) := box12266_12_gram31_run0Rows.map Grid.ofRows
private theorem box12266_12_gram31_run0_eq : (box12266_12_gram19_right.bind (run row12266Orientation.signs 2 0x74a6a964)) = box12266_12_gram31_run0 := by decide +kernel

private theorem box12266_12_gram31_run : box12266_12_gram19_right.bind (run row12266Orientation.signs 2 0x74a6a964) = box12266_12_gram31_run0 :=
  box12266_12_gram31_run0_eq

private def box12266_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram31_run0 0 0 3 6 (70861200318567) false).map Grid.toRows)
private def box12266_12_gram31_left : Option (Grid 12) := box12266_12_gram31_leftRows.map Grid.ofRows
private theorem box12266_12_gram31_left_eq : splitChild? row12266Orientation.signs box12266_12_gram31_run0 0 0 3 6 (70861200318567) false = box12266_12_gram31_left := by decide +kernel

private def box12266_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram31_run0 0 0 3 6 (70861200318567) true).map Grid.toRows)
private def box12266_12_gram31_right : Option (Grid 12) := box12266_12_gram31_rightRows.map Grid.ofRows
private theorem box12266_12_gram31_right_eq : splitChild? row12266Orientation.signs box12266_12_gram31_run0 0 0 3 6 (70861200318567) true = box12266_12_gram31_right := by decide +kernel

private def box12266_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram31_left.bind (run row12266Orientation.signs 32 0x70424271724142a072607430213032102196a07661a470946094726342639062a142a0426032923142a0324021402130a096a076639442639062a04260329341904132404210429691749271213074a6a176a794619491747263326074a6a7946032326074306173706360436032))).map Grid.toRows)
private def box12266_12_gram32_run0 : Option (Grid 12) := box12266_12_gram32_run0Rows.map Grid.ofRows
private theorem box12266_12_gram32_run0_eq : (box12266_12_gram31_left.bind (run row12266Orientation.signs 32 0x70424271724142a072607430213032102196a07661a470946094726342639062a142a0426032923142a0324021402130a096a076639442639062a04260329341904132404210429691749271213074a6a176a794619491747263326074a6a7946032326074306173706360436032)) = box12266_12_gram32_run0 := by decide +kernel

private def box12266_12_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram32_run0.bind (run row12266Orientation.signs 23 0x70424271724142a072607430213032102196a07661a470946094726342639062a142a0426032923142a032402140))).map Grid.toRows)
private def box12266_12_gram32_run32 : Option (Grid 12) := box12266_12_gram32_run32Rows.map Grid.ofRows
private theorem box12266_12_gram32_run32_eq : (box12266_12_gram32_run0.bind (run row12266Orientation.signs 23 0x70424271724142a072607430213032102196a07661a470946094726342639062a142a0426032923142a032402140)) = box12266_12_gram32_run32 := by decide +kernel

private theorem box12266_12_gram32_run : box12266_12_gram31_left.bind (run row12266Orientation.signs 55 0x70424271724142a072607430213032102196a07661a470946094726342639062a142a0426032923142a0324021402130a096a076639442639062a04260329341904132404210429691749271213074a6a176a794619491747263326074a6a7946032326074306173706360436032) = box12266_12_gram32_run32 :=
  run_from_eq row12266Orientation.signs 32 23 0x70424271724142a072607430213032102196a07661a470946094726342639062a142a0426032923142a0324021402130a096a076639442639062a04260329341904132404210429691749271213074a6a176a794619491747263326074a6a7946032326074306173706360436032 box12266_12_gram32_run0_eq (box12266_12_gram32_run32_eq)

def box12266_12_gram32 : Tree 12 := .close 55 0x70424271724142a072607430213032102196a07661a470946094726342639062a142a0426032923142a0324021402130a096a076639442639062a04260329341904132404210429691749271213074a6a176a794619491747263326074a6a7946032326074306173706360436032
private theorem box12266_12_gram32_checked : box12266_12_gram32.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram31_left = true :=
  Tree.checkToFrom_close_eq box12266_12_gram32_run (by decide +kernel)

private theorem box12266_12_gram33_run : box12266_12_gram31_right.bind (run row12266Orientation.signs 0 0x0) = box12266_12_gram31_right :=
  run_from_zero row12266Orientation.signs 0 box12266_12_gram31_right

private def box12266_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram31_right 0 0 3 4 (94839057151026) false).map Grid.toRows)
private def box12266_12_gram33_left : Option (Grid 12) := box12266_12_gram33_leftRows.map Grid.ofRows
private theorem box12266_12_gram33_left_eq : splitChild? row12266Orientation.signs box12266_12_gram31_right 0 0 3 4 (94839057151026) false = box12266_12_gram33_left := by decide +kernel

private def box12266_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram31_right 0 0 3 4 (94839057151026) true).map Grid.toRows)
private def box12266_12_gram33_right : Option (Grid 12) := box12266_12_gram33_rightRows.map Grid.ofRows
private theorem box12266_12_gram33_right_eq : splitChild? row12266Orientation.signs box12266_12_gram31_right 0 0 3 4 (94839057151026) true = box12266_12_gram33_right := by decide +kernel

private def box12266_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram33_left.bind (run row12266Orientation.signs 3 0x421074314031))).map Grid.toRows)
private def box12266_12_gram34_run0 : Option (Grid 12) := box12266_12_gram34_run0Rows.map Grid.ofRows
private theorem box12266_12_gram34_run0_eq : (box12266_12_gram33_left.bind (run row12266Orientation.signs 3 0x421074314031)) = box12266_12_gram34_run0 := by decide +kernel

private theorem box12266_12_gram34_run : box12266_12_gram33_left.bind (run row12266Orientation.signs 3 0x421074314031) = box12266_12_gram34_run0 :=
  box12266_12_gram34_run0_eq

private def box12266_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram34_run0 0 0 4 6 (-140339654262072) false).map Grid.toRows)
private def box12266_12_gram34_left : Option (Grid 12) := box12266_12_gram34_leftRows.map Grid.ofRows
private theorem box12266_12_gram34_left_eq : splitChild? row12266Orientation.signs box12266_12_gram34_run0 0 0 4 6 (-140339654262072) false = box12266_12_gram34_left := by decide +kernel

private def box12266_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram34_run0 0 0 4 6 (-140339654262072) true).map Grid.toRows)
private def box12266_12_gram34_right : Option (Grid 12) := box12266_12_gram34_rightRows.map Grid.ofRows
private theorem box12266_12_gram34_right_eq : splitChild? row12266Orientation.signs box12266_12_gram34_run0 0 0 4 6 (-140339654262072) true = box12266_12_gram34_right := by decide +kernel

private def box12266_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram34_left.bind (run row12266Orientation.signs 12 0x4063607270626032724032404296704374a692a6a796a964))).map Grid.toRows)
private def box12266_12_gram35_run0 : Option (Grid 12) := box12266_12_gram35_run0Rows.map Grid.ofRows
private theorem box12266_12_gram35_run0_eq : (box12266_12_gram34_left.bind (run row12266Orientation.signs 12 0x4063607270626032724032404296704374a692a6a796a964)) = box12266_12_gram35_run0 := by decide +kernel

private theorem box12266_12_gram35_run : box12266_12_gram34_left.bind (run row12266Orientation.signs 12 0x4063607270626032724032404296704374a692a6a796a964) = box12266_12_gram35_run0 :=
  box12266_12_gram35_run0_eq

def box12266_12_gram35 : Tree 12 := .close 12 0x4063607270626032724032404296704374a692a6a796a964
private theorem box12266_12_gram35_checked : box12266_12_gram35.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram34_left = true :=
  Tree.checkToFrom_close_eq box12266_12_gram35_run (by decide +kernel)

private def box12266_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram34_right.bind (run row12266Orientation.signs 9 0xa694a97474636340743074a6a96470636043))).map Grid.toRows)
private def box12266_12_gram36_run0 : Option (Grid 12) := box12266_12_gram36_run0Rows.map Grid.ofRows
private theorem box12266_12_gram36_run0_eq : (box12266_12_gram34_right.bind (run row12266Orientation.signs 9 0xa694a97474636340743074a6a96470636043)) = box12266_12_gram36_run0 := by decide +kernel

private theorem box12266_12_gram36_run : box12266_12_gram34_right.bind (run row12266Orientation.signs 9 0xa694a97474636340743074a6a96470636043) = box12266_12_gram36_run0 :=
  box12266_12_gram36_run0_eq

def box12266_12_gram36 : Tree 12 := .close 9 0xa694a97474636340743074a6a96470636043
private theorem box12266_12_gram36_checked : box12266_12_gram36.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram34_right = true :=
  Tree.checkToFrom_close_eq box12266_12_gram36_run (by decide +kernel)

def box12266_12_gram34 : Tree 12 := .split 3 0x421074314031 4 6 (-140339654262072) box12266_12_gram35 box12266_12_gram36
private theorem box12266_12_gram34_checked : box12266_12_gram34.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram33_left = true :=
  Tree.checkToFrom_split_eq box12266_12_gram34_run box12266_12_gram34_left_eq box12266_12_gram34_right_eq box12266_12_gram35_checked box12266_12_gram36_checked

private def box12266_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram33_right.bind (run row12266Orientation.signs 5 0x40314310403143104031))).map Grid.toRows)
private def box12266_12_gram37_run0 : Option (Grid 12) := box12266_12_gram37_run0Rows.map Grid.ofRows
private theorem box12266_12_gram37_run0_eq : (box12266_12_gram33_right.bind (run row12266Orientation.signs 5 0x40314310403143104031)) = box12266_12_gram37_run0 := by decide +kernel

private theorem box12266_12_gram37_run : box12266_12_gram33_right.bind (run row12266Orientation.signs 5 0x40314310403143104031) = box12266_12_gram37_run0 :=
  box12266_12_gram37_run0_eq

private def box12266_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram37_run0 0 0 4 6 (-140339654262072) false).map Grid.toRows)
private def box12266_12_gram37_left : Option (Grid 12) := box12266_12_gram37_leftRows.map Grid.ofRows
private theorem box12266_12_gram37_left_eq : splitChild? row12266Orientation.signs box12266_12_gram37_run0 0 0 4 6 (-140339654262072) false = box12266_12_gram37_left := by decide +kernel

private def box12266_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram37_run0 0 0 4 6 (-140339654262072) true).map Grid.toRows)
private def box12266_12_gram37_right : Option (Grid 12) := box12266_12_gram37_rightRows.map Grid.ofRows
private theorem box12266_12_gram37_right_eq : splitChild? row12266Orientation.signs box12266_12_gram37_run0 0 0 4 6 (-140339654262072) true = box12266_12_gram37_right := by decide +kernel

private def box12266_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram37_left.bind (run row12266Orientation.signs 29 0x7432724074a6429692437042a732743270324231324021304296a376a39493647263423132404310421074a692a6a7964296a964743140314310))).map Grid.toRows)
private def box12266_12_gram38_run0 : Option (Grid 12) := box12266_12_gram38_run0Rows.map Grid.ofRows
private theorem box12266_12_gram38_run0_eq : (box12266_12_gram37_left.bind (run row12266Orientation.signs 29 0x7432724074a6429692437042a732743270324231324021304296a376a39493647263423132404310421074a692a6a7964296a964743140314310)) = box12266_12_gram38_run0 := by decide +kernel

private theorem box12266_12_gram38_run : box12266_12_gram37_left.bind (run row12266Orientation.signs 29 0x7432724074a6429692437042a732743270324231324021304296a376a39493647263423132404310421074a692a6a7964296a964743140314310) = box12266_12_gram38_run0 :=
  box12266_12_gram38_run0_eq

def box12266_12_gram38 : Tree 12 := .close 29 0x7432724074a6429692437042a732743270324231324021304296a376a39493647263423132404310421074a692a6a7964296a964743140314310
private theorem box12266_12_gram38_checked : box12266_12_gram38.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram37_left = true :=
  Tree.checkToFrom_close_eq box12266_12_gram38_run (by decide +kernel)

private def box12266_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram37_right.bind (run row12266Orientation.signs 2 0x63406043))).map Grid.toRows)
private def box12266_12_gram39_run0 : Option (Grid 12) := box12266_12_gram39_run0Rows.map Grid.ofRows
private theorem box12266_12_gram39_run0_eq : (box12266_12_gram37_right.bind (run row12266Orientation.signs 2 0x63406043)) = box12266_12_gram39_run0 := by decide +kernel

private theorem box12266_12_gram39_run : box12266_12_gram37_right.bind (run row12266Orientation.signs 2 0x63406043) = box12266_12_gram39_run0 :=
  box12266_12_gram39_run0_eq

def box12266_12_gram39 : Tree 12 := .close 2 0x63406043
private theorem box12266_12_gram39_checked : box12266_12_gram39.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram37_right = true :=
  Tree.checkToFrom_close_eq box12266_12_gram39_run (by decide +kernel)

def box12266_12_gram37 : Tree 12 := .split 5 0x40314310403143104031 4 6 (-140339654262072) box12266_12_gram38 box12266_12_gram39
private theorem box12266_12_gram37_checked : box12266_12_gram37.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram33_right = true :=
  Tree.checkToFrom_split_eq box12266_12_gram37_run box12266_12_gram37_left_eq box12266_12_gram37_right_eq box12266_12_gram38_checked box12266_12_gram39_checked

def box12266_12_gram33 : Tree 12 := .split 0 0x0 3 4 (94839057151026) box12266_12_gram34 box12266_12_gram37
private theorem box12266_12_gram33_checked : box12266_12_gram33.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram31_right = true :=
  Tree.checkToFrom_split_eq box12266_12_gram33_run box12266_12_gram33_left_eq box12266_12_gram33_right_eq box12266_12_gram34_checked box12266_12_gram37_checked

def box12266_12_gram31 : Tree 12 := .split 2 0x74a6a964 3 6 (70861200318567) box12266_12_gram32 box12266_12_gram33
private theorem box12266_12_gram31_checked : box12266_12_gram31.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram19_right = true :=
  Tree.checkToFrom_split_eq box12266_12_gram31_run box12266_12_gram31_left_eq box12266_12_gram31_right_eq box12266_12_gram32_checked box12266_12_gram33_checked

def box12266_12_gram19 : Tree 12 := .split 1 0x4031 4 6 (-163089952817595) box12266_12_gram20 box12266_12_gram31
private theorem box12266_12_gram19_checked : box12266_12_gram19.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box12266_12_gram19_run box12266_12_gram19_left_eq box12266_12_gram19_right_eq box12266_12_gram20_checked box12266_12_gram31_checked

def box12266_12_gram3 : Tree 12 := .split 0 0x0 3 4 (72088758595503) box12266_12_gram4 box12266_12_gram19
private theorem box12266_12_gram3_checked : box12266_12_gram3.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box12266_12_gram3_run box12266_12_gram3_left_eq box12266_12_gram3_right_eq box12266_12_gram4_checked box12266_12_gram19_checked

private def box12266_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram2_right.bind (run row12266Orientation.signs 2 0x93766083))).map Grid.toRows)
private def box12266_12_gram40_run0 : Option (Grid 12) := box12266_12_gram40_run0Rows.map Grid.ofRows
private theorem box12266_12_gram40_run0_eq : (box12266_12_gram2_right.bind (run row12266Orientation.signs 2 0x93766083)) = box12266_12_gram40_run0 := by decide +kernel

private theorem box12266_12_gram40_run : box12266_12_gram2_right.bind (run row12266Orientation.signs 2 0x93766083) = box12266_12_gram40_run0 :=
  box12266_12_gram40_run0_eq

private def box12266_12_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram40_run0 0 0 3 4 (72088758595503) false).map Grid.toRows)
private def box12266_12_gram40_left : Option (Grid 12) := box12266_12_gram40_leftRows.map Grid.ofRows
private theorem box12266_12_gram40_left_eq : splitChild? row12266Orientation.signs box12266_12_gram40_run0 0 0 3 4 (72088758595503) false = box12266_12_gram40_left := by decide +kernel

private def box12266_12_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram40_run0 0 0 3 4 (72088758595503) true).map Grid.toRows)
private def box12266_12_gram40_right : Option (Grid 12) := box12266_12_gram40_rightRows.map Grid.ofRows
private theorem box12266_12_gram40_right_eq : splitChild? row12266Orientation.signs box12266_12_gram40_run0 0 0 3 4 (72088758595503) true = box12266_12_gram40_right := by decide +kernel

private def box12266_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram40_left.bind (run row12266Orientation.signs 1 0x7431))).map Grid.toRows)
private def box12266_12_gram41_run0 : Option (Grid 12) := box12266_12_gram41_run0Rows.map Grid.ofRows
private theorem box12266_12_gram41_run0_eq : (box12266_12_gram40_left.bind (run row12266Orientation.signs 1 0x7431)) = box12266_12_gram41_run0 := by decide +kernel

private theorem box12266_12_gram41_run : box12266_12_gram40_left.bind (run row12266Orientation.signs 1 0x7431) = box12266_12_gram41_run0 :=
  box12266_12_gram41_run0_eq

private def box12266_12_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram41_run0 0 0 4 6 (-163089952817595) false).map Grid.toRows)
private def box12266_12_gram41_left : Option (Grid 12) := box12266_12_gram41_leftRows.map Grid.ofRows
private theorem box12266_12_gram41_left_eq : splitChild? row12266Orientation.signs box12266_12_gram41_run0 0 0 4 6 (-163089952817595) false = box12266_12_gram41_left := by decide +kernel

private def box12266_12_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram41_run0 0 0 4 6 (-163089952817595) true).map Grid.toRows)
private def box12266_12_gram41_right : Option (Grid 12) := box12266_12_gram41_rightRows.map Grid.ofRows
private theorem box12266_12_gram41_right_eq : splitChild? row12266Orientation.signs box12266_12_gram41_run0 0 0 4 6 (-163089952817595) true = box12266_12_gram41_right := by decide +kernel

private def box12266_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram41_left.bind (run row12266Orientation.signs 4 0xa796a3966394a964))).map Grid.toRows)
private def box12266_12_gram42_run0 : Option (Grid 12) := box12266_12_gram42_run0Rows.map Grid.ofRows
private theorem box12266_12_gram42_run0_eq : (box12266_12_gram41_left.bind (run row12266Orientation.signs 4 0xa796a3966394a964)) = box12266_12_gram42_run0 := by decide +kernel

private theorem box12266_12_gram42_run : box12266_12_gram41_left.bind (run row12266Orientation.signs 4 0xa796a3966394a964) = box12266_12_gram42_run0 :=
  box12266_12_gram42_run0_eq

private def box12266_12_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram42_run0 0 0 3 6 (153634289669746) false).map Grid.toRows)
private def box12266_12_gram42_left : Option (Grid 12) := box12266_12_gram42_leftRows.map Grid.ofRows
private theorem box12266_12_gram42_left_eq : splitChild? row12266Orientation.signs box12266_12_gram42_run0 0 0 3 6 (153634289669746) false = box12266_12_gram42_left := by decide +kernel

private def box12266_12_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram42_run0 0 0 3 6 (153634289669746) true).map Grid.toRows)
private def box12266_12_gram42_right : Option (Grid 12) := box12266_12_gram42_rightRows.map Grid.ofRows
private theorem box12266_12_gram42_right_eq : splitChild? row12266Orientation.signs box12266_12_gram42_run0 0 0 3 6 (153634289669746) true = box12266_12_gram42_right := by decide +kernel

private def box12266_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram42_left.bind (run row12266Orientation.signs 17 0x312032a993a6a37692a3a793a963a94393a6a396a376a943a796a396a94393a6a376))).map Grid.toRows)
private def box12266_12_gram43_run0 : Option (Grid 12) := box12266_12_gram43_run0Rows.map Grid.ofRows
private theorem box12266_12_gram43_run0_eq : (box12266_12_gram42_left.bind (run row12266Orientation.signs 17 0x312032a993a6a37692a3a793a963a94393a6a396a376a943a796a396a94393a6a376)) = box12266_12_gram43_run0 := by decide +kernel

private theorem box12266_12_gram43_run : box12266_12_gram42_left.bind (run row12266Orientation.signs 17 0x312032a993a6a37692a3a793a963a94393a6a396a376a943a796a396a94393a6a376) = box12266_12_gram43_run0 :=
  box12266_12_gram43_run0_eq

def box12266_12_gram43 : Tree 12 := .close 17 0x312032a993a6a37692a3a793a963a94393a6a396a376a943a796a396a94393a6a376
private theorem box12266_12_gram43_checked : box12266_12_gram43.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram42_left = true :=
  Tree.checkToFrom_close_eq box12266_12_gram43_run (by decide +kernel)

private def box12266_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram42_right.bind (run row12266Orientation.signs 7 0xa396a376a793a94393a6a396a376))).map Grid.toRows)
private def box12266_12_gram44_run0 : Option (Grid 12) := box12266_12_gram44_run0Rows.map Grid.ofRows
private theorem box12266_12_gram44_run0_eq : (box12266_12_gram42_right.bind (run row12266Orientation.signs 7 0xa396a376a793a94393a6a396a376)) = box12266_12_gram44_run0 := by decide +kernel

private theorem box12266_12_gram44_run : box12266_12_gram42_right.bind (run row12266Orientation.signs 7 0xa396a376a793a94393a6a396a376) = box12266_12_gram44_run0 :=
  box12266_12_gram44_run0_eq

def box12266_12_gram44 : Tree 12 := .close 7 0xa396a376a793a94393a6a396a376
private theorem box12266_12_gram44_checked : box12266_12_gram44.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram42_right = true :=
  Tree.checkToFrom_close_eq box12266_12_gram44_run (by decide +kernel)

def box12266_12_gram42 : Tree 12 := .split 4 0xa796a3966394a964 3 6 (153634289669746) box12266_12_gram43 box12266_12_gram44
private theorem box12266_12_gram42_checked : box12266_12_gram42.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram41_left = true :=
  Tree.checkToFrom_split_eq box12266_12_gram42_run box12266_12_gram42_left_eq box12266_12_gram42_right_eq box12266_12_gram43_checked box12266_12_gram44_checked

private def box12266_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram41_right.bind (run row12266Orientation.signs 2 0x74a6a964))).map Grid.toRows)
private def box12266_12_gram45_run0 : Option (Grid 12) := box12266_12_gram45_run0Rows.map Grid.ofRows
private theorem box12266_12_gram45_run0_eq : (box12266_12_gram41_right.bind (run row12266Orientation.signs 2 0x74a6a964)) = box12266_12_gram45_run0 := by decide +kernel

private theorem box12266_12_gram45_run : box12266_12_gram41_right.bind (run row12266Orientation.signs 2 0x74a6a964) = box12266_12_gram45_run0 :=
  box12266_12_gram45_run0_eq

private def box12266_12_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram45_run0 0 0 3 6 (159407277986785) false).map Grid.toRows)
private def box12266_12_gram45_left : Option (Grid 12) := box12266_12_gram45_leftRows.map Grid.ofRows
private theorem box12266_12_gram45_left_eq : splitChild? row12266Orientation.signs box12266_12_gram45_run0 0 0 3 6 (159407277986785) false = box12266_12_gram45_left := by decide +kernel

private def box12266_12_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram45_run0 0 0 3 6 (159407277986785) true).map Grid.toRows)
private def box12266_12_gram45_right : Option (Grid 12) := box12266_12_gram45_rightRows.map Grid.ofRows
private theorem box12266_12_gram45_right_eq : splitChild? row12266Orientation.signs box12266_12_gram45_run0 0 0 3 6 (159407277986785) true = box12266_12_gram45_right := by decide +kernel

private def box12266_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram45_left.bind (run row12266Orientation.signs 3 0x93a6a394a376))).map Grid.toRows)
private def box12266_12_gram46_run0 : Option (Grid 12) := box12266_12_gram46_run0Rows.map Grid.ofRows
private theorem box12266_12_gram46_run0_eq : (box12266_12_gram45_left.bind (run row12266Orientation.signs 3 0x93a6a394a376)) = box12266_12_gram46_run0 := by decide +kernel

private theorem box12266_12_gram46_run : box12266_12_gram45_left.bind (run row12266Orientation.signs 3 0x93a6a394a376) = box12266_12_gram46_run0 :=
  box12266_12_gram46_run0_eq

private def box12266_12_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram46_run0 0 0 4 6 (-140339654262072) false).map Grid.toRows)
private def box12266_12_gram46_left : Option (Grid 12) := box12266_12_gram46_leftRows.map Grid.ofRows
private theorem box12266_12_gram46_left_eq : splitChild? row12266Orientation.signs box12266_12_gram46_run0 0 0 4 6 (-140339654262072) false = box12266_12_gram46_left := by decide +kernel

private def box12266_12_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram46_run0 0 0 4 6 (-140339654262072) true).map Grid.toRows)
private def box12266_12_gram46_right : Option (Grid 12) := box12266_12_gram46_rightRows.map Grid.ofRows
private theorem box12266_12_gram46_right_eq : splitChild? row12266Orientation.signs box12266_12_gram46_run0 0 0 4 6 (-140339654262072) true = box12266_12_gram46_right := by decide +kernel

private def box12266_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram46_left.bind (run row12266Orientation.signs 8 0xa96464a3a94393a6a376a794a394a964))).map Grid.toRows)
private def box12266_12_gram47_run0 : Option (Grid 12) := box12266_12_gram47_run0Rows.map Grid.ofRows
private theorem box12266_12_gram47_run0_eq : (box12266_12_gram46_left.bind (run row12266Orientation.signs 8 0xa96464a3a94393a6a376a794a394a964)) = box12266_12_gram47_run0 := by decide +kernel

private theorem box12266_12_gram47_run : box12266_12_gram46_left.bind (run row12266Orientation.signs 8 0xa96464a3a94393a6a376a794a394a964) = box12266_12_gram47_run0 :=
  box12266_12_gram47_run0_eq

def box12266_12_gram47 : Tree 12 := .close 8 0xa96464a3a94393a6a376a794a394a964
private theorem box12266_12_gram47_checked : box12266_12_gram47.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram46_left = true :=
  Tree.checkToFrom_close_eq box12266_12_gram47_run (by decide +kernel)

private def box12266_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram46_right.bind (run row12266Orientation.signs 4 0xa376a794a394a964))).map Grid.toRows)
private def box12266_12_gram48_run0 : Option (Grid 12) := box12266_12_gram48_run0Rows.map Grid.ofRows
private theorem box12266_12_gram48_run0_eq : (box12266_12_gram46_right.bind (run row12266Orientation.signs 4 0xa376a794a394a964)) = box12266_12_gram48_run0 := by decide +kernel

private theorem box12266_12_gram48_run : box12266_12_gram46_right.bind (run row12266Orientation.signs 4 0xa376a794a394a964) = box12266_12_gram48_run0 :=
  box12266_12_gram48_run0_eq

def box12266_12_gram48 : Tree 12 := .close 4 0xa376a794a394a964
private theorem box12266_12_gram48_checked : box12266_12_gram48.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram46_right = true :=
  Tree.checkToFrom_close_eq box12266_12_gram48_run (by decide +kernel)

def box12266_12_gram46 : Tree 12 := .split 3 0x93a6a394a376 4 6 (-140339654262072) box12266_12_gram47 box12266_12_gram48
private theorem box12266_12_gram46_checked : box12266_12_gram46.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram45_left = true :=
  Tree.checkToFrom_split_eq box12266_12_gram46_run box12266_12_gram46_left_eq box12266_12_gram46_right_eq box12266_12_gram47_checked box12266_12_gram48_checked

private def box12266_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram45_right.bind (run row12266Orientation.signs 27 0x2041423140312130321032a7439774a693a64296a3769276a394a7327261726032606130213093a6a3763276a3947083608387637063))).map Grid.toRows)
private def box12266_12_gram49_run0 : Option (Grid 12) := box12266_12_gram49_run0Rows.map Grid.ofRows
private theorem box12266_12_gram49_run0_eq : (box12266_12_gram45_right.bind (run row12266Orientation.signs 27 0x2041423140312130321032a7439774a693a64296a3769276a394a7327261726032606130213093a6a3763276a3947083608387637063)) = box12266_12_gram49_run0 := by decide +kernel

private theorem box12266_12_gram49_run : box12266_12_gram45_right.bind (run row12266Orientation.signs 27 0x2041423140312130321032a7439774a693a64296a3769276a394a7327261726032606130213093a6a3763276a3947083608387637063) = box12266_12_gram49_run0 :=
  box12266_12_gram49_run0_eq

def box12266_12_gram49 : Tree 12 := .close 27 0x2041423140312130321032a7439774a693a64296a3769276a394a7327261726032606130213093a6a3763276a3947083608387637063
private theorem box12266_12_gram49_checked : box12266_12_gram49.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram45_right = true :=
  Tree.checkToFrom_close_eq box12266_12_gram49_run (by decide +kernel)

def box12266_12_gram45 : Tree 12 := .split 2 0x74a6a964 3 6 (159407277986785) box12266_12_gram46 box12266_12_gram49
private theorem box12266_12_gram45_checked : box12266_12_gram45.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram41_right = true :=
  Tree.checkToFrom_split_eq box12266_12_gram45_run box12266_12_gram45_left_eq box12266_12_gram45_right_eq box12266_12_gram46_checked box12266_12_gram49_checked

def box12266_12_gram41 : Tree 12 := .split 1 0x7431 4 6 (-163089952817595) box12266_12_gram42 box12266_12_gram45
private theorem box12266_12_gram41_checked : box12266_12_gram41.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram40_left = true :=
  Tree.checkToFrom_split_eq box12266_12_gram41_run box12266_12_gram41_left_eq box12266_12_gram41_right_eq box12266_12_gram42_checked box12266_12_gram45_checked

private def box12266_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram40_right.bind (run row12266Orientation.signs 1 0x4031))).map Grid.toRows)
private def box12266_12_gram50_run0 : Option (Grid 12) := box12266_12_gram50_run0Rows.map Grid.ofRows
private theorem box12266_12_gram50_run0_eq : (box12266_12_gram40_right.bind (run row12266Orientation.signs 1 0x4031)) = box12266_12_gram50_run0 := by decide +kernel

private theorem box12266_12_gram50_run : box12266_12_gram40_right.bind (run row12266Orientation.signs 1 0x4031) = box12266_12_gram50_run0 :=
  box12266_12_gram50_run0_eq

private def box12266_12_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram50_run0 0 0 4 6 (-163089952817595) false).map Grid.toRows)
private def box12266_12_gram50_left : Option (Grid 12) := box12266_12_gram50_leftRows.map Grid.ofRows
private theorem box12266_12_gram50_left_eq : splitChild? row12266Orientation.signs box12266_12_gram50_run0 0 0 4 6 (-163089952817595) false = box12266_12_gram50_left := by decide +kernel

private def box12266_12_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram50_run0 0 0 4 6 (-163089952817595) true).map Grid.toRows)
private def box12266_12_gram50_right : Option (Grid 12) := box12266_12_gram50_rightRows.map Grid.ofRows
private theorem box12266_12_gram50_right_eq : splitChild? row12266Orientation.signs box12266_12_gram50_run0 0 0 4 6 (-163089952817595) true = box12266_12_gram50_right := by decide +kernel

private def box12266_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram50_left.bind (run row12266Orientation.signs 9 0x9031914393a6a37674a6a796a3966394a964))).map Grid.toRows)
private def box12266_12_gram51_run0 : Option (Grid 12) := box12266_12_gram51_run0Rows.map Grid.ofRows
private theorem box12266_12_gram51_run0_eq : (box12266_12_gram50_left.bind (run row12266Orientation.signs 9 0x9031914393a6a37674a6a796a3966394a964)) = box12266_12_gram51_run0 := by decide +kernel

private theorem box12266_12_gram51_run : box12266_12_gram50_left.bind (run row12266Orientation.signs 9 0x9031914393a6a37674a6a796a3966394a964) = box12266_12_gram51_run0 :=
  box12266_12_gram51_run0_eq

private def box12266_12_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram51_run0 0 0 3 6 (149396099610575) false).map Grid.toRows)
private def box12266_12_gram51_left : Option (Grid 12) := box12266_12_gram51_leftRows.map Grid.ofRows
private theorem box12266_12_gram51_left_eq : splitChild? row12266Orientation.signs box12266_12_gram51_run0 0 0 3 6 (149396099610575) false = box12266_12_gram51_left := by decide +kernel

private def box12266_12_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram51_run0 0 0 3 6 (149396099610575) true).map Grid.toRows)
private def box12266_12_gram51_right : Option (Grid 12) := box12266_12_gram51_rightRows.map Grid.ofRows
private theorem box12266_12_gram51_right_eq : splitChild? row12266Orientation.signs box12266_12_gram51_run0 0 0 3 6 (149396099610575) true = box12266_12_gram51_right := by decide +kernel

private def box12266_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram51_left.bind (run row12266Orientation.signs 32 0xa293a94393a243a2a34232a0a09793a6a296a376a076709492a342a36073a7634263904343a29062a342a0427042a932a7326032324074a693a6a37692a372634263a342a732743232404296427692a372633240429692a393a6a376427672637063))).map Grid.toRows)
private def box12266_12_gram52_run0 : Option (Grid 12) := box12266_12_gram52_run0Rows.map Grid.ofRows
private theorem box12266_12_gram52_run0_eq : (box12266_12_gram51_left.bind (run row12266Orientation.signs 32 0xa293a94393a243a2a34232a0a09793a6a296a376a076709492a342a36073a7634263904343a29062a342a0427042a932a7326032324074a693a6a37692a372634263a342a732743232404296427692a372633240429692a393a6a376427672637063)) = box12266_12_gram52_run0 := by decide +kernel

private def box12266_12_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram52_run0.bind (run row12266Orientation.signs 17 0xa293a94393a243a2a34232a0a09793a6a296a376a076709492a342a36073a7634263))).map Grid.toRows)
private def box12266_12_gram52_run32 : Option (Grid 12) := box12266_12_gram52_run32Rows.map Grid.ofRows
private theorem box12266_12_gram52_run32_eq : (box12266_12_gram52_run0.bind (run row12266Orientation.signs 17 0xa293a94393a243a2a34232a0a09793a6a296a376a076709492a342a36073a7634263)) = box12266_12_gram52_run32 := by decide +kernel

private theorem box12266_12_gram52_run : box12266_12_gram51_left.bind (run row12266Orientation.signs 49 0xa293a94393a243a2a34232a0a09793a6a296a376a076709492a342a36073a7634263904343a29062a342a0427042a932a7326032324074a693a6a37692a372634263a342a732743232404296427692a372633240429692a393a6a376427672637063) = box12266_12_gram52_run32 :=
  run_from_eq row12266Orientation.signs 32 17 0xa293a94393a243a2a34232a0a09793a6a296a376a076709492a342a36073a7634263904343a29062a342a0427042a932a7326032324074a693a6a37692a372634263a342a732743232404296427692a372633240429692a393a6a376427672637063 box12266_12_gram52_run0_eq (box12266_12_gram52_run32_eq)

def box12266_12_gram52 : Tree 12 := .close 49 0xa293a94393a243a2a34232a0a09793a6a296a376a076709492a342a36073a7634263904343a29062a342a0427042a932a7326032324074a693a6a37692a372634263a342a732743232404296427692a372633240429692a393a6a376427672637063
private theorem box12266_12_gram52_checked : box12266_12_gram52.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram51_left = true :=
  Tree.checkToFrom_close_eq box12266_12_gram52_run (by decide +kernel)

private def box12266_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram51_right.bind (run row12266Orientation.signs 11 0x432032a993a64296a376a96492a3a793649393a6a396))).map Grid.toRows)
private def box12266_12_gram53_run0 : Option (Grid 12) := box12266_12_gram53_run0Rows.map Grid.ofRows
private theorem box12266_12_gram53_run0_eq : (box12266_12_gram51_right.bind (run row12266Orientation.signs 11 0x432032a993a64296a376a96492a3a793649393a6a396)) = box12266_12_gram53_run0 := by decide +kernel

private theorem box12266_12_gram53_run : box12266_12_gram51_right.bind (run row12266Orientation.signs 11 0x432032a993a64296a376a96492a3a793649393a6a396) = box12266_12_gram53_run0 :=
  box12266_12_gram53_run0_eq

def box12266_12_gram53 : Tree 12 := .close 11 0x432032a993a64296a376a96492a3a793649393a6a396
private theorem box12266_12_gram53_checked : box12266_12_gram53.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram51_right = true :=
  Tree.checkToFrom_close_eq box12266_12_gram53_run (by decide +kernel)

def box12266_12_gram51 : Tree 12 := .split 9 0x9031914393a6a37674a6a796a3966394a964 3 6 (149396099610575) box12266_12_gram52 box12266_12_gram53
private theorem box12266_12_gram51_checked : box12266_12_gram51.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram50_left = true :=
  Tree.checkToFrom_split_eq box12266_12_gram51_run box12266_12_gram51_left_eq box12266_12_gram51_right_eq box12266_12_gram52_checked box12266_12_gram53_checked

private def box12266_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram50_right.bind (run row12266Orientation.signs 2 0x9143a964))).map Grid.toRows)
private def box12266_12_gram54_run0 : Option (Grid 12) := box12266_12_gram54_run0Rows.map Grid.ofRows
private theorem box12266_12_gram54_run0_eq : (box12266_12_gram50_right.bind (run row12266Orientation.signs 2 0x9143a964)) = box12266_12_gram54_run0 := by decide +kernel

private theorem box12266_12_gram54_run : box12266_12_gram50_right.bind (run row12266Orientation.signs 2 0x9143a964) = box12266_12_gram54_run0 :=
  box12266_12_gram54_run0_eq

private def box12266_12_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram54_run0 0 0 3 6 (159407277986785) false).map Grid.toRows)
private def box12266_12_gram54_left : Option (Grid 12) := box12266_12_gram54_leftRows.map Grid.ofRows
private theorem box12266_12_gram54_left_eq : splitChild? row12266Orientation.signs box12266_12_gram54_run0 0 0 3 6 (159407277986785) false = box12266_12_gram54_left := by decide +kernel

private def box12266_12_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram54_run0 0 0 3 6 (159407277986785) true).map Grid.toRows)
private def box12266_12_gram54_right : Option (Grid 12) := box12266_12_gram54_rightRows.map Grid.ofRows
private theorem box12266_12_gram54_right_eq : splitChild? row12266Orientation.signs box12266_12_gram54_run0 0 0 3 6 (159407277986785) true = box12266_12_gram54_right := by decide +kernel

private def box12266_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram54_left.bind (run row12266Orientation.signs 4 0x9041a37672637063))).map Grid.toRows)
private def box12266_12_gram55_run0 : Option (Grid 12) := box12266_12_gram55_run0Rows.map Grid.ofRows
private theorem box12266_12_gram55_run0_eq : (box12266_12_gram54_left.bind (run row12266Orientation.signs 4 0x9041a37672637063)) = box12266_12_gram55_run0 := by decide +kernel

private theorem box12266_12_gram55_run : box12266_12_gram54_left.bind (run row12266Orientation.signs 4 0x9041a37672637063) = box12266_12_gram55_run0 :=
  box12266_12_gram55_run0_eq

private def box12266_12_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram55_run0 0 0 3 4 (94839057151026) false).map Grid.toRows)
private def box12266_12_gram55_left : Option (Grid 12) := box12266_12_gram55_leftRows.map Grid.ofRows
private theorem box12266_12_gram55_left_eq : splitChild? row12266Orientation.signs box12266_12_gram55_run0 0 0 3 4 (94839057151026) false = box12266_12_gram55_left := by decide +kernel

private def box12266_12_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram55_run0 0 0 3 4 (94839057151026) true).map Grid.toRows)
private def box12266_12_gram55_right : Option (Grid 12) := box12266_12_gram55_rightRows.map Grid.ofRows
private theorem box12266_12_gram55_right_eq : splitChild? row12266Orientation.signs box12266_12_gram55_run0 0 0 3 4 (94839057151026) true = box12266_12_gram55_right := by decide +kernel

private def box12266_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram55_left.bind (run row12266Orientation.signs 3 0x421074314031))).map Grid.toRows)
private def box12266_12_gram56_run0 : Option (Grid 12) := box12266_12_gram56_run0Rows.map Grid.ofRows
private theorem box12266_12_gram56_run0_eq : (box12266_12_gram55_left.bind (run row12266Orientation.signs 3 0x421074314031)) = box12266_12_gram56_run0 := by decide +kernel

private theorem box12266_12_gram56_run : box12266_12_gram55_left.bind (run row12266Orientation.signs 3 0x421074314031) = box12266_12_gram56_run0 :=
  box12266_12_gram56_run0_eq

private def box12266_12_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram56_run0 0 0 4 6 (-140339654262072) false).map Grid.toRows)
private def box12266_12_gram56_left : Option (Grid 12) := box12266_12_gram56_leftRows.map Grid.ofRows
private theorem box12266_12_gram56_left_eq : splitChild? row12266Orientation.signs box12266_12_gram56_run0 0 0 4 6 (-140339654262072) false = box12266_12_gram56_left := by decide +kernel

private def box12266_12_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram56_run0 0 0 4 6 (-140339654262072) true).map Grid.toRows)
private def box12266_12_gram56_right : Option (Grid 12) := box12266_12_gram56_rightRows.map Grid.ofRows
private theorem box12266_12_gram56_right_eq : splitChild? row12266Orientation.signs box12266_12_gram56_run0 0 0 4 6 (-140339654262072) true = box12266_12_gram56_right := by decide +kernel

private def box12266_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram56_left.bind (run row12266Orientation.signs 17 0x70427032423132702170724032402140429670939043704374a693a692a6a796a964))).map Grid.toRows)
private def box12266_12_gram57_run0 : Option (Grid 12) := box12266_12_gram57_run0Rows.map Grid.ofRows
private theorem box12266_12_gram57_run0_eq : (box12266_12_gram56_left.bind (run row12266Orientation.signs 17 0x70427032423132702170724032402140429670939043704374a693a692a6a796a964)) = box12266_12_gram57_run0 := by decide +kernel

private theorem box12266_12_gram57_run : box12266_12_gram56_left.bind (run row12266Orientation.signs 17 0x70427032423132702170724032402140429670939043704374a693a692a6a796a964) = box12266_12_gram57_run0 :=
  box12266_12_gram57_run0_eq

def box12266_12_gram57 : Tree 12 := .close 17 0x70427032423132702170724032402140429670939043704374a693a692a6a796a964
private theorem box12266_12_gram57_checked : box12266_12_gram57.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram56_left = true :=
  Tree.checkToFrom_close_eq box12266_12_gram57_run (by decide +kernel)

private def box12266_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram56_right.bind (run row12266Orientation.signs 24 0xa076a073a04270426042a7326032423121703240742042969276a3947093726390437043324074a693a64296a394a964))).map Grid.toRows)
private def box12266_12_gram58_run0 : Option (Grid 12) := box12266_12_gram58_run0Rows.map Grid.ofRows
private theorem box12266_12_gram58_run0_eq : (box12266_12_gram56_right.bind (run row12266Orientation.signs 24 0xa076a073a04270426042a7326032423121703240742042969276a3947093726390437043324074a693a64296a394a964)) = box12266_12_gram58_run0 := by decide +kernel

private theorem box12266_12_gram58_run : box12266_12_gram56_right.bind (run row12266Orientation.signs 24 0xa076a073a04270426042a7326032423121703240742042969276a3947093726390437043324074a693a64296a394a964) = box12266_12_gram58_run0 :=
  box12266_12_gram58_run0_eq

def box12266_12_gram58 : Tree 12 := .close 24 0xa076a073a04270426042a7326032423121703240742042969276a3947093726390437043324074a693a64296a394a964
private theorem box12266_12_gram58_checked : box12266_12_gram58.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram56_right = true :=
  Tree.checkToFrom_close_eq box12266_12_gram58_run (by decide +kernel)

def box12266_12_gram56 : Tree 12 := .split 3 0x421074314031 4 6 (-140339654262072) box12266_12_gram57 box12266_12_gram58
private theorem box12266_12_gram56_checked : box12266_12_gram56.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram55_left = true :=
  Tree.checkToFrom_split_eq box12266_12_gram56_run box12266_12_gram56_left_eq box12266_12_gram56_right_eq box12266_12_gram57_checked box12266_12_gram58_checked

private def box12266_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram55_right.bind (run row12266Orientation.signs 27 0x7432427172403240742074a6429672639243a7324231324021304296927672633240429692714031a39491434310421093a6a3944031))).map Grid.toRows)
private def box12266_12_gram59_run0 : Option (Grid 12) := box12266_12_gram59_run0Rows.map Grid.ofRows
private theorem box12266_12_gram59_run0_eq : (box12266_12_gram55_right.bind (run row12266Orientation.signs 27 0x7432427172403240742074a6429672639243a7324231324021304296927672633240429692714031a39491434310421093a6a3944031)) = box12266_12_gram59_run0 := by decide +kernel

private theorem box12266_12_gram59_run : box12266_12_gram55_right.bind (run row12266Orientation.signs 27 0x7432427172403240742074a6429672639243a7324231324021304296927672633240429692714031a39491434310421093a6a3944031) = box12266_12_gram59_run0 :=
  box12266_12_gram59_run0_eq

def box12266_12_gram59 : Tree 12 := .close 27 0x7432427172403240742074a6429672639243a7324231324021304296927672633240429692714031a39491434310421093a6a3944031
private theorem box12266_12_gram59_checked : box12266_12_gram59.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram55_right = true :=
  Tree.checkToFrom_close_eq box12266_12_gram59_run (by decide +kernel)

def box12266_12_gram55 : Tree 12 := .split 4 0x9041a37672637063 3 4 (94839057151026) box12266_12_gram56 box12266_12_gram59
private theorem box12266_12_gram55_checked : box12266_12_gram55.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram54_left = true :=
  Tree.checkToFrom_split_eq box12266_12_gram55_run box12266_12_gram55_left_eq box12266_12_gram55_right_eq box12266_12_gram56_checked box12266_12_gram59_checked

private def box12266_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_gram54_right.bind (run row12266Orientation.signs 12 0x432042969271726172606130213032767083608387637063))).map Grid.toRows)
private def box12266_12_gram60_run0 : Option (Grid 12) := box12266_12_gram60_run0Rows.map Grid.ofRows
private theorem box12266_12_gram60_run0_eq : (box12266_12_gram54_right.bind (run row12266Orientation.signs 12 0x432042969271726172606130213032767083608387637063)) = box12266_12_gram60_run0 := by decide +kernel

private theorem box12266_12_gram60_run : box12266_12_gram54_right.bind (run row12266Orientation.signs 12 0x432042969271726172606130213032767083608387637063) = box12266_12_gram60_run0 :=
  box12266_12_gram60_run0_eq

def box12266_12_gram60 : Tree 12 := .close 12 0x432042969271726172606130213032767083608387637063
private theorem box12266_12_gram60_checked : box12266_12_gram60.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram54_right = true :=
  Tree.checkToFrom_close_eq box12266_12_gram60_run (by decide +kernel)

def box12266_12_gram54 : Tree 12 := .split 2 0x9143a964 3 6 (159407277986785) box12266_12_gram55 box12266_12_gram60
private theorem box12266_12_gram54_checked : box12266_12_gram54.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram50_right = true :=
  Tree.checkToFrom_split_eq box12266_12_gram54_run box12266_12_gram54_left_eq box12266_12_gram54_right_eq box12266_12_gram55_checked box12266_12_gram60_checked

def box12266_12_gram50 : Tree 12 := .split 1 0x4031 4 6 (-163089952817595) box12266_12_gram51 box12266_12_gram54
private theorem box12266_12_gram50_checked : box12266_12_gram50.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram40_right = true :=
  Tree.checkToFrom_split_eq box12266_12_gram50_run box12266_12_gram50_left_eq box12266_12_gram50_right_eq box12266_12_gram51_checked box12266_12_gram54_checked

def box12266_12_gram40 : Tree 12 := .split 2 0x93766083 3 4 (72088758595503) box12266_12_gram41 box12266_12_gram50
private theorem box12266_12_gram40_checked : box12266_12_gram40.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box12266_12_gram40_run box12266_12_gram40_left_eq box12266_12_gram40_right_eq box12266_12_gram41_checked box12266_12_gram50_checked

def box12266_12_gram2 : Tree 12 := .split 0 0x0 3 6 (115134239152676) box12266_12_gram3 box12266_12_gram40
theorem box12266_12_gram2_checked : box12266_12_gram2.checkToFrom row12266Orientation.signs (fun _ => false) box12266_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box12266_12_gram2_run box12266_12_gram2_left_eq box12266_12_gram2_right_eq box12266_12_gram3_checked box12266_12_gram40_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
