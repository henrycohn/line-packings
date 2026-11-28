module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Box13.Bounds

/-! # Gram checks for row 11133 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11133_13_gram1_run : box11133_13_gram0_left.bind (run row11133Orientation.signs 0 0x0) = box11133_13_gram0_left :=
  run_from_zero row11133Orientation.signs 0 box11133_13_gram0_left

private def box11133_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_13_gram0_left 0 0 3 4 (105097415515507) false).map Grid.toRows)
private def box11133_13_gram1_left : Option (Grid 12) := box11133_13_gram1_leftRows.map Grid.ofRows
private theorem box11133_13_gram1_left_eq : splitChild? row11133Orientation.signs box11133_13_gram0_left 0 0 3 4 (105097415515507) false = box11133_13_gram1_left := by decide +kernel

private def box11133_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_13_gram0_left 0 0 3 4 (105097415515507) true).map Grid.toRows)
private def box11133_13_gram1_right : Option (Grid 12) := box11133_13_gram1_rightRows.map Grid.ofRows
private theorem box11133_13_gram1_right_eq : splitChild? row11133Orientation.signs box11133_13_gram0_left 0 0 3 4 (105097415515507) true = box11133_13_gram1_right := by decide +kernel

private def box11133_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram1_left.bind (run row11133Orientation.signs 1 0x3210))).map Grid.toRows)
private def box11133_13_gram2_run0 : Option (Grid 12) := box11133_13_gram2_run0Rows.map Grid.ofRows
private theorem box11133_13_gram2_run0_eq : (box11133_13_gram1_left.bind (run row11133Orientation.signs 1 0x3210)) = box11133_13_gram2_run0 := by decide +kernel

private theorem box11133_13_gram2_run : box11133_13_gram1_left.bind (run row11133Orientation.signs 1 0x3210) = box11133_13_gram2_run0 :=
  box11133_13_gram2_run0_eq

private def box11133_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_13_gram2_run0 0 0 3 6 (70060896160053) false).map Grid.toRows)
private def box11133_13_gram2_left : Option (Grid 12) := box11133_13_gram2_leftRows.map Grid.ofRows
private theorem box11133_13_gram2_left_eq : splitChild? row11133Orientation.signs box11133_13_gram2_run0 0 0 3 6 (70060896160053) false = box11133_13_gram2_left := by decide +kernel

private def box11133_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_13_gram2_run0 0 0 3 6 (70060896160053) true).map Grid.toRows)
private def box11133_13_gram2_right : Option (Grid 12) := box11133_13_gram2_rightRows.map Grid.ofRows
private theorem box11133_13_gram2_right_eq : splitChild? row11133Orientation.signs box11133_13_gram2_run0 0 0 3 6 (70060896160053) true = box11133_13_gram2_right := by decide +kernel

private theorem box11133_13_gram3_run : box11133_13_gram2_left.bind (run row11133Orientation.signs 0 0x0) = box11133_13_gram2_left :=
  run_from_zero row11133Orientation.signs 0 box11133_13_gram2_left

private def box11133_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_13_gram2_left 0 0 3 4 (66389853808917) false).map Grid.toRows)
private def box11133_13_gram3_left : Option (Grid 12) := box11133_13_gram3_leftRows.map Grid.ofRows
private theorem box11133_13_gram3_left_eq : splitChild? row11133Orientation.signs box11133_13_gram2_left 0 0 3 4 (66389853808917) false = box11133_13_gram3_left := by decide +kernel

private def box11133_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_13_gram2_left 0 0 3 4 (66389853808917) true).map Grid.toRows)
private def box11133_13_gram3_right : Option (Grid 12) := box11133_13_gram3_rightRows.map Grid.ofRows
private theorem box11133_13_gram3_right_eq : splitChild? row11133Orientation.signs box11133_13_gram2_left 0 0 3 4 (66389853808917) true = box11133_13_gram3_right := by decide +kernel

private theorem box11133_13_gram4_run : box11133_13_gram3_left.bind (run row11133Orientation.signs 0 0x0) = box11133_13_gram3_left :=
  run_from_zero row11133Orientation.signs 0 box11133_13_gram3_left

private def box11133_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_13_gram3_left 0 0 3 6 (48871594131190) false).map Grid.toRows)
private def box11133_13_gram4_left : Option (Grid 12) := box11133_13_gram4_leftRows.map Grid.ofRows
private theorem box11133_13_gram4_left_eq : splitChild? row11133Orientation.signs box11133_13_gram3_left 0 0 3 6 (48871594131190) false = box11133_13_gram4_left := by decide +kernel

private def box11133_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_13_gram3_left 0 0 3 6 (48871594131190) true).map Grid.toRows)
private def box11133_13_gram4_right : Option (Grid 12) := box11133_13_gram4_rightRows.map Grid.ofRows
private theorem box11133_13_gram4_right_eq : splitChild? row11133Orientation.signs box11133_13_gram3_left 0 0 3 6 (48871594131190) true = box11133_13_gram4_right := by decide +kernel

private def box11133_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram4_left.bind (run row11133Orientation.signs 1 0x6031))).map Grid.toRows)
private def box11133_13_gram5_run0 : Option (Grid 12) := box11133_13_gram5_run0Rows.map Grid.ofRows
private theorem box11133_13_gram5_run0_eq : (box11133_13_gram4_left.bind (run row11133Orientation.signs 1 0x6031)) = box11133_13_gram5_run0 := by decide +kernel

private theorem box11133_13_gram5_run : box11133_13_gram4_left.bind (run row11133Orientation.signs 1 0x6031) = box11133_13_gram5_run0 :=
  box11133_13_gram5_run0_eq

private def box11133_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_13_gram5_run0 0 0 3 4 (47036072955622) false).map Grid.toRows)
private def box11133_13_gram5_left : Option (Grid 12) := box11133_13_gram5_leftRows.map Grid.ofRows
private theorem box11133_13_gram5_left_eq : splitChild? row11133Orientation.signs box11133_13_gram5_run0 0 0 3 4 (47036072955622) false = box11133_13_gram5_left := by decide +kernel

private def box11133_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_13_gram5_run0 0 0 3 4 (47036072955622) true).map Grid.toRows)
private def box11133_13_gram5_right : Option (Grid 12) := box11133_13_gram5_rightRows.map Grid.ofRows
private theorem box11133_13_gram5_right_eq : splitChild? row11133Orientation.signs box11133_13_gram5_run0 0 0 3 4 (47036072955622) true = box11133_13_gram5_right := by decide +kernel

private def box11133_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram5_left.bind (run row11133Orientation.signs 12 0x632032b4b38484934263934160313260b398936461436043))).map Grid.toRows)
private def box11133_13_gram6_run0 : Option (Grid 12) := box11133_13_gram6_run0Rows.map Grid.ofRows
private theorem box11133_13_gram6_run0_eq : (box11133_13_gram5_left.bind (run row11133Orientation.signs 12 0x632032b4b38484934263934160313260b398936461436043)) = box11133_13_gram6_run0 := by decide +kernel

private theorem box11133_13_gram6_run : box11133_13_gram5_left.bind (run row11133Orientation.signs 12 0x632032b4b38484934263934160313260b398936461436043) = box11133_13_gram6_run0 :=
  box11133_13_gram6_run0_eq

def box11133_13_gram6 : Tree 12 := .close 12 0x632032b4b38484934263934160313260b398936461436043
private theorem box11133_13_gram6_checked : box11133_13_gram6.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_gram5_left = true :=
  Tree.checkToFrom_close_eq box11133_13_gram6_run (by decide +kernel)

private def box11133_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram5_right.bind (run row11133Orientation.signs 14 0xb4323240b398b2a5a27372634263b943b3423240b3989364a3424031))).map Grid.toRows)
private def box11133_13_gram7_run0 : Option (Grid 12) := box11133_13_gram7_run0Rows.map Grid.ofRows
private theorem box11133_13_gram7_run0_eq : (box11133_13_gram5_right.bind (run row11133Orientation.signs 14 0xb4323240b398b2a5a27372634263b943b3423240b3989364a3424031)) = box11133_13_gram7_run0 := by decide +kernel

private theorem box11133_13_gram7_run : box11133_13_gram5_right.bind (run row11133Orientation.signs 14 0xb4323240b398b2a5a27372634263b943b3423240b3989364a3424031) = box11133_13_gram7_run0 :=
  box11133_13_gram7_run0_eq

def box11133_13_gram7 : Tree 12 := .close 14 0xb4323240b398b2a5a27372634263b943b3423240b3989364a3424031
private theorem box11133_13_gram7_checked : box11133_13_gram7.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_gram5_right = true :=
  Tree.checkToFrom_close_eq box11133_13_gram7_run (by decide +kernel)

def box11133_13_gram5 : Tree 12 := .split 1 0x6031 3 4 (47036072955622) box11133_13_gram6 box11133_13_gram7
private theorem box11133_13_gram5_checked : box11133_13_gram5.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box11133_13_gram5_run box11133_13_gram5_left_eq box11133_13_gram5_right_eq box11133_13_gram6_checked box11133_13_gram7_checked

private theorem box11133_13_gram8_run : box11133_13_gram4_right.bind (run row11133Orientation.signs 0 0x0) = box11133_13_gram4_right :=
  run_from_zero row11133Orientation.signs 0 box11133_13_gram4_right

private def box11133_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_13_gram4_right 0 0 3 4 (47036072955622) false).map Grid.toRows)
private def box11133_13_gram8_left : Option (Grid 12) := box11133_13_gram8_leftRows.map Grid.ofRows
private theorem box11133_13_gram8_left_eq : splitChild? row11133Orientation.signs box11133_13_gram4_right 0 0 3 4 (47036072955622) false = box11133_13_gram8_left := by decide +kernel

private def box11133_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_13_gram4_right 0 0 3 4 (47036072955622) true).map Grid.toRows)
private def box11133_13_gram8_right : Option (Grid 12) := box11133_13_gram8_rightRows.map Grid.ofRows
private theorem box11133_13_gram8_right_eq : splitChild? row11133Orientation.signs box11133_13_gram4_right 0 0 3 4 (47036072955622) true = box11133_13_gram8_right := by decide +kernel

private def box11133_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram8_left.bind (run row11133Orientation.signs 2 0x61434031))).map Grid.toRows)
private def box11133_13_gram9_run0 : Option (Grid 12) := box11133_13_gram9_run0Rows.map Grid.ofRows
private theorem box11133_13_gram9_run0_eq : (box11133_13_gram8_left.bind (run row11133Orientation.signs 2 0x61434031)) = box11133_13_gram9_run0 := by decide +kernel

private theorem box11133_13_gram9_run : box11133_13_gram8_left.bind (run row11133Orientation.signs 2 0x61434031) = box11133_13_gram9_run0 :=
  box11133_13_gram9_run0_eq

private def box11133_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_13_gram9_run0 0 0 3 6 (59466245145621) false).map Grid.toRows)
private def box11133_13_gram9_left : Option (Grid 12) := box11133_13_gram9_leftRows.map Grid.ofRows
private theorem box11133_13_gram9_left_eq : splitChild? row11133Orientation.signs box11133_13_gram9_run0 0 0 3 6 (59466245145621) false = box11133_13_gram9_left := by decide +kernel

private def box11133_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_13_gram9_run0 0 0 3 6 (59466245145621) true).map Grid.toRows)
private def box11133_13_gram9_right : Option (Grid 12) := box11133_13_gram9_rightRows.map Grid.ofRows
private theorem box11133_13_gram9_right_eq : splitChild? row11133Orientation.signs box11133_13_gram9_run0 0 0 3 6 (59466245145621) true = box11133_13_gram9_right := by decide +kernel

private def box11133_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram9_left.bind (run row11133Orientation.signs 7 0x632032b4b38484936031b3989364))).map Grid.toRows)
private def box11133_13_gram10_run0 : Option (Grid 12) := box11133_13_gram10_run0Rows.map Grid.ofRows
private theorem box11133_13_gram10_run0_eq : (box11133_13_gram9_left.bind (run row11133Orientation.signs 7 0x632032b4b38484936031b3989364)) = box11133_13_gram10_run0 := by decide +kernel

private theorem box11133_13_gram10_run : box11133_13_gram9_left.bind (run row11133Orientation.signs 7 0x632032b4b38484936031b3989364) = box11133_13_gram10_run0 :=
  box11133_13_gram10_run0_eq

def box11133_13_gram10 : Tree 12 := .close 7 0x632032b4b38484936031b3989364
private theorem box11133_13_gram10_checked : box11133_13_gram10.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_gram9_left = true :=
  Tree.checkToFrom_close_eq box11133_13_gram10_run (by decide +kernel)

private def box11133_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram9_right.bind (run row11133Orientation.signs 17 0x326442b3b3423261213032b4b384b398b943b342b398849342633260936460436031))).map Grid.toRows)
private def box11133_13_gram11_run0 : Option (Grid 12) := box11133_13_gram11_run0Rows.map Grid.ofRows
private theorem box11133_13_gram11_run0_eq : (box11133_13_gram9_right.bind (run row11133Orientation.signs 17 0x326442b3b3423261213032b4b384b398b943b342b398849342633260936460436031)) = box11133_13_gram11_run0 := by decide +kernel

private theorem box11133_13_gram11_run : box11133_13_gram9_right.bind (run row11133Orientation.signs 17 0x326442b3b3423261213032b4b384b398b943b342b398849342633260936460436031) = box11133_13_gram11_run0 :=
  box11133_13_gram11_run0_eq

def box11133_13_gram11 : Tree 12 := .close 17 0x326442b3b3423261213032b4b384b398b943b342b398849342633260936460436031
private theorem box11133_13_gram11_checked : box11133_13_gram11.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_gram9_right = true :=
  Tree.checkToFrom_close_eq box11133_13_gram11_run (by decide +kernel)

def box11133_13_gram9 : Tree 12 := .split 2 0x61434031 3 6 (59466245145621) box11133_13_gram10 box11133_13_gram11
private theorem box11133_13_gram9_checked : box11133_13_gram9.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_gram8_left = true :=
  Tree.checkToFrom_split_eq box11133_13_gram9_run box11133_13_gram9_left_eq box11133_13_gram9_right_eq box11133_13_gram10_checked box11133_13_gram11_checked

private def box11133_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram8_right.bind (run row11133Orientation.signs 17 0xb084b0428490b2a5b0438043b342b0428490a2b5b24390433240b398936490414031))).map Grid.toRows)
private def box11133_13_gram12_run0 : Option (Grid 12) := box11133_13_gram12_run0Rows.map Grid.ofRows
private theorem box11133_13_gram12_run0_eq : (box11133_13_gram8_right.bind (run row11133Orientation.signs 17 0xb084b0428490b2a5b0438043b342b0428490a2b5b24390433240b398936490414031)) = box11133_13_gram12_run0 := by decide +kernel

private theorem box11133_13_gram12_run : box11133_13_gram8_right.bind (run row11133Orientation.signs 17 0xb084b0428490b2a5b0438043b342b0428490a2b5b24390433240b398936490414031) = box11133_13_gram12_run0 :=
  box11133_13_gram12_run0_eq

def box11133_13_gram12 : Tree 12 := .close 17 0xb084b0428490b2a5b0438043b342b0428490a2b5b24390433240b398936490414031
private theorem box11133_13_gram12_checked : box11133_13_gram12.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box11133_13_gram12_run (by decide +kernel)

def box11133_13_gram8 : Tree 12 := .split 0 0x0 3 4 (47036072955622) box11133_13_gram9 box11133_13_gram12
private theorem box11133_13_gram8_checked : box11133_13_gram8.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box11133_13_gram8_run box11133_13_gram8_left_eq box11133_13_gram8_right_eq box11133_13_gram9_checked box11133_13_gram12_checked

def box11133_13_gram4 : Tree 12 := .split 0 0x0 3 6 (48871594131190) box11133_13_gram5 box11133_13_gram8
private theorem box11133_13_gram4_checked : box11133_13_gram4.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_gram3_left = true :=
  Tree.checkToFrom_split_eq box11133_13_gram4_run box11133_13_gram4_left_eq box11133_13_gram4_right_eq box11133_13_gram5_checked box11133_13_gram8_checked

private def box11133_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram3_right.bind (run row11133Orientation.signs 3 0x3240a3424031))).map Grid.toRows)
private def box11133_13_gram13_run0 : Option (Grid 12) := box11133_13_gram13_run0Rows.map Grid.ofRows
private theorem box11133_13_gram13_run0_eq : (box11133_13_gram3_right.bind (run row11133Orientation.signs 3 0x3240a3424031)) = box11133_13_gram13_run0 := by decide +kernel

private theorem box11133_13_gram13_run : box11133_13_gram3_right.bind (run row11133Orientation.signs 3 0x3240a3424031) = box11133_13_gram13_run0 :=
  box11133_13_gram13_run0_eq

private def box11133_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_13_gram13_run0 0 0 3 6 (48871594131190) false).map Grid.toRows)
private def box11133_13_gram13_left : Option (Grid 12) := box11133_13_gram13_leftRows.map Grid.ofRows
private theorem box11133_13_gram13_left_eq : splitChild? row11133Orientation.signs box11133_13_gram13_run0 0 0 3 6 (48871594131190) false = box11133_13_gram13_left := by decide +kernel

private def box11133_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_13_gram13_run0 0 0 3 6 (48871594131190) true).map Grid.toRows)
private def box11133_13_gram13_right : Option (Grid 12) := box11133_13_gram13_rightRows.map Grid.ofRows
private theorem box11133_13_gram13_right_eq : splitChild? row11133Orientation.signs box11133_13_gram13_run0 0 0 3 6 (48871594131190) true = box11133_13_gram13_right := by decide +kernel

private def box11133_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram13_left.bind (run row11133Orientation.signs 6 0xa673b043b342b2a5a2737263))).map Grid.toRows)
private def box11133_13_gram14_run0 : Option (Grid 12) := box11133_13_gram14_run0Rows.map Grid.ofRows
private theorem box11133_13_gram14_run0_eq : (box11133_13_gram13_left.bind (run row11133Orientation.signs 6 0xa673b043b342b2a5a2737263)) = box11133_13_gram14_run0 := by decide +kernel

private theorem box11133_13_gram14_run : box11133_13_gram13_left.bind (run row11133Orientation.signs 6 0xa673b043b342b2a5a2737263) = box11133_13_gram14_run0 :=
  box11133_13_gram14_run0_eq

private def box11133_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_13_gram14_run0 0 0 3 4 (85743634662212) false).map Grid.toRows)
private def box11133_13_gram14_left : Option (Grid 12) := box11133_13_gram14_leftRows.map Grid.ofRows
private theorem box11133_13_gram14_left_eq : splitChild? row11133Orientation.signs box11133_13_gram14_run0 0 0 3 4 (85743634662212) false = box11133_13_gram14_left := by decide +kernel

private def box11133_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_13_gram14_run0 0 0 3 4 (85743634662212) true).map Grid.toRows)
private def box11133_13_gram14_right : Option (Grid 12) := box11133_13_gram14_rightRows.map Grid.ofRows
private theorem box11133_13_gram14_right_eq : splitChild? row11133Orientation.signs box11133_13_gram14_run0 0 0 3 4 (85743634662212) true = box11133_13_gram14_right := by decide +kernel

private def box11133_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram14_left.bind (run row11133Orientation.signs 32 0xa653a643a3b26532b240324053bab398a3765376b2a5a27372634263b943b043b342a342b042a6326532324053bab398a3765376b2a59364a27372634263a63240313240))).map Grid.toRows)
private def box11133_13_gram15_run0 : Option (Grid 12) := box11133_13_gram15_run0Rows.map Grid.ofRows
private theorem box11133_13_gram15_run0_eq : (box11133_13_gram14_left.bind (run row11133Orientation.signs 32 0xa653a643a3b26532b240324053bab398a3765376b2a5a27372634263b943b043b342a342b042a6326532324053bab398a3765376b2a59364a27372634263a63240313240)) = box11133_13_gram15_run0 := by decide +kernel

private def box11133_13_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram15_run0.bind (run row11133Orientation.signs 2 0xa653a643))).map Grid.toRows)
private def box11133_13_gram15_run32 : Option (Grid 12) := box11133_13_gram15_run32Rows.map Grid.ofRows
private theorem box11133_13_gram15_run32_eq : (box11133_13_gram15_run0.bind (run row11133Orientation.signs 2 0xa653a643)) = box11133_13_gram15_run32 := by decide +kernel

private theorem box11133_13_gram15_run : box11133_13_gram14_left.bind (run row11133Orientation.signs 34 0xa653a643a3b26532b240324053bab398a3765376b2a5a27372634263b943b043b342a342b042a6326532324053bab398a3765376b2a59364a27372634263a63240313240) = box11133_13_gram15_run32 :=
  run_from_eq row11133Orientation.signs 32 2 0xa653a643a3b26532b240324053bab398a3765376b2a5a27372634263b943b043b342a342b042a6326532324053bab398a3765376b2a59364a27372634263a63240313240 box11133_13_gram15_run0_eq (box11133_13_gram15_run32_eq)

def box11133_13_gram15 : Tree 12 := .close 34 0xa653a643a3b26532b240324053bab398a3765376b2a5a27372634263b943b043b342a342b042a6326532324053bab398a3765376b2a59364a27372634263a63240313240
private theorem box11133_13_gram15_checked : box11133_13_gram15.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_gram14_left = true :=
  Tree.checkToFrom_close_eq box11133_13_gram15_run (by decide +kernel)

private def box11133_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram14_right.bind (run row11133Orientation.signs 23 0x80b48490b04380439062b342b042603284903240b2a5a2634263924390433240b3989364a6736043a34290414031))).map Grid.toRows)
private def box11133_13_gram16_run0 : Option (Grid 12) := box11133_13_gram16_run0Rows.map Grid.ofRows
private theorem box11133_13_gram16_run0_eq : (box11133_13_gram14_right.bind (run row11133Orientation.signs 23 0x80b48490b04380439062b342b042603284903240b2a5a2634263924390433240b3989364a6736043a34290414031)) = box11133_13_gram16_run0 := by decide +kernel

private theorem box11133_13_gram16_run : box11133_13_gram14_right.bind (run row11133Orientation.signs 23 0x80b48490b04380439062b342b042603284903240b2a5a2634263924390433240b3989364a6736043a34290414031) = box11133_13_gram16_run0 :=
  box11133_13_gram16_run0_eq

def box11133_13_gram16 : Tree 12 := .close 23 0x80b48490b04380439062b342b042603284903240b2a5a2634263924390433240b3989364a6736043a34290414031
private theorem box11133_13_gram16_checked : box11133_13_gram16.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box11133_13_gram16_run (by decide +kernel)

def box11133_13_gram14 : Tree 12 := .split 6 0xa673b043b342b2a5a2737263 3 4 (85743634662212) box11133_13_gram15 box11133_13_gram16
private theorem box11133_13_gram14_checked : box11133_13_gram14.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_gram13_left = true :=
  Tree.checkToFrom_split_eq box11133_13_gram14_run box11133_13_gram14_left_eq box11133_13_gram14_right_eq box11133_13_gram15_checked box11133_13_gram16_checked

private theorem box11133_13_gram17_run : box11133_13_gram13_right.bind (run row11133Orientation.signs 0 0x0) = box11133_13_gram13_right :=
  run_from_zero row11133Orientation.signs 0 box11133_13_gram13_right

private def box11133_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_13_gram13_right 0 0 3 4 (85743634662212) false).map Grid.toRows)
private def box11133_13_gram17_left : Option (Grid 12) := box11133_13_gram17_leftRows.map Grid.ofRows
private theorem box11133_13_gram17_left_eq : splitChild? row11133Orientation.signs box11133_13_gram13_right 0 0 3 4 (85743634662212) false = box11133_13_gram17_left := by decide +kernel

private def box11133_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_13_gram13_right 0 0 3 4 (85743634662212) true).map Grid.toRows)
private def box11133_13_gram17_right : Option (Grid 12) := box11133_13_gram17_rightRows.map Grid.ofRows
private theorem box11133_13_gram17_right_eq : splitChild? row11133Orientation.signs box11133_13_gram13_right 0 0 3 4 (85743634662212) true = box11133_13_gram17_right := by decide +kernel

private def box11133_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram17_left.bind (run row11133Orientation.signs 30 0x8043849080438490804384908043849080438490926442639062324092644263924390436032324074309364906442637063b0436043b34240313240))).map Grid.toRows)
private def box11133_13_gram18_run0 : Option (Grid 12) := box11133_13_gram18_run0Rows.map Grid.ofRows
private theorem box11133_13_gram18_run0_eq : (box11133_13_gram17_left.bind (run row11133Orientation.signs 30 0x8043849080438490804384908043849080438490926442639062324092644263924390436032324074309364906442637063b0436043b34240313240)) = box11133_13_gram18_run0 := by decide +kernel

private theorem box11133_13_gram18_run : box11133_13_gram17_left.bind (run row11133Orientation.signs 30 0x8043849080438490804384908043849080438490926442639062324092644263924390436032324074309364906442637063b0436043b34240313240) = box11133_13_gram18_run0 :=
  box11133_13_gram18_run0_eq

private def box11133_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_13_gram18_run0 0 0 3 6 (59466245145621) false).map Grid.toRows)
private def box11133_13_gram18_left : Option (Grid 12) := box11133_13_gram18_leftRows.map Grid.ofRows
private theorem box11133_13_gram18_left_eq : splitChild? row11133Orientation.signs box11133_13_gram18_run0 0 0 3 6 (59466245145621) false = box11133_13_gram18_left := by decide +kernel

private def box11133_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_13_gram18_run0 0 0 3 6 (59466245145621) true).map Grid.toRows)
private def box11133_13_gram18_right : Option (Grid 12) := box11133_13_gram18_rightRows.map Grid.ofRows
private theorem box11133_13_gram18_right_eq : splitChild? row11133Orientation.signs box11133_13_gram18_run0 0 0 3 6 (59466245145621) true = box11133_13_gram18_right := by decide +kernel

private def box11133_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram18_left.bind (run row11133Orientation.signs 17 0xb084b483b0438043b342b0428490b398b2a5a2749364746372638043906260328490))).map Grid.toRows)
private def box11133_13_gram19_run0 : Option (Grid 12) := box11133_13_gram19_run0Rows.map Grid.ofRows
private theorem box11133_13_gram19_run0_eq : (box11133_13_gram18_left.bind (run row11133Orientation.signs 17 0xb084b483b0438043b342b0428490b398b2a5a2749364746372638043906260328490)) = box11133_13_gram19_run0 := by decide +kernel

private theorem box11133_13_gram19_run : box11133_13_gram18_left.bind (run row11133Orientation.signs 17 0xb084b483b0438043b342b0428490b398b2a5a2749364746372638043906260328490) = box11133_13_gram19_run0 :=
  box11133_13_gram19_run0_eq

def box11133_13_gram19 : Tree 12 := .close 17 0xb084b483b0438043b342b0428490b398b2a5a2749364746372638043906260328490
private theorem box11133_13_gram19_checked : box11133_13_gram19.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_gram18_left = true :=
  Tree.checkToFrom_close_eq box11133_13_gram19_run (by decide +kernel)

private def box11133_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram18_right.bind (run row11133Orientation.signs 17 0x40b8b098b9a7b983b043b742b342b0428490b2a597647463a26372634263a6439062))).map Grid.toRows)
private def box11133_13_gram20_run0 : Option (Grid 12) := box11133_13_gram20_run0Rows.map Grid.ofRows
private theorem box11133_13_gram20_run0_eq : (box11133_13_gram18_right.bind (run row11133Orientation.signs 17 0x40b8b098b9a7b983b043b742b342b0428490b2a597647463a26372634263a6439062)) = box11133_13_gram20_run0 := by decide +kernel

private theorem box11133_13_gram20_run : box11133_13_gram18_right.bind (run row11133Orientation.signs 17 0x40b8b098b9a7b983b043b742b342b0428490b2a597647463a26372634263a6439062) = box11133_13_gram20_run0 :=
  box11133_13_gram20_run0_eq

def box11133_13_gram20 : Tree 12 := .close 17 0x40b8b098b9a7b983b043b742b342b0428490b2a597647463a26372634263a6439062
private theorem box11133_13_gram20_checked : box11133_13_gram20.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_gram18_right = true :=
  Tree.checkToFrom_close_eq box11133_13_gram20_run (by decide +kernel)

def box11133_13_gram18 : Tree 12 := .split 30 0x8043849080438490804384908043849080438490926442639062324092644263924390436032324074309364906442637063b0436043b34240313240 3 6 (59466245145621) box11133_13_gram19 box11133_13_gram20
private theorem box11133_13_gram18_checked : box11133_13_gram18.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_gram17_left = true :=
  Tree.checkToFrom_split_eq box11133_13_gram18_run box11133_13_gram18_left_eq box11133_13_gram18_right_eq box11133_13_gram19_checked box11133_13_gram20_checked

private def box11133_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram17_right.bind (run row11133Orientation.signs 32 0xa2b3b2a3b253536253bab398b9a7a9649362b742b342a6326532324053a7b2a59264a2637263426374a2a34232407430726342637063a6439243604393625362603240313240))).map Grid.toRows)
private def box11133_13_gram21_run0 : Option (Grid 12) := box11133_13_gram21_run0Rows.map Grid.ofRows
private theorem box11133_13_gram21_run0_eq : (box11133_13_gram17_right.bind (run row11133Orientation.signs 32 0xa2b3b2a3b253536253bab398b9a7a9649362b742b342a6326532324053a7b2a59264a2637263426374a2a34232407430726342637063a6439243604393625362603240313240)) = box11133_13_gram21_run0 := by decide +kernel

private def box11133_13_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram21_run0.bind (run row11133Orientation.signs 3 0xa2b3b2a3b253))).map Grid.toRows)
private def box11133_13_gram21_run32 : Option (Grid 12) := box11133_13_gram21_run32Rows.map Grid.ofRows
private theorem box11133_13_gram21_run32_eq : (box11133_13_gram21_run0.bind (run row11133Orientation.signs 3 0xa2b3b2a3b253)) = box11133_13_gram21_run32 := by decide +kernel

private theorem box11133_13_gram21_run : box11133_13_gram17_right.bind (run row11133Orientation.signs 35 0xa2b3b2a3b253536253bab398b9a7a9649362b742b342a6326532324053a7b2a59264a2637263426374a2a34232407430726342637063a6439243604393625362603240313240) = box11133_13_gram21_run32 :=
  run_from_eq row11133Orientation.signs 32 3 0xa2b3b2a3b253536253bab398b9a7a9649362b742b342a6326532324053a7b2a59264a2637263426374a2a34232407430726342637063a6439243604393625362603240313240 box11133_13_gram21_run0_eq (box11133_13_gram21_run32_eq)

def box11133_13_gram21 : Tree 12 := .close 35 0xa2b3b2a3b253536253bab398b9a7a9649362b742b342a6326532324053a7b2a59264a2637263426374a2a34232407430726342637063a6439243604393625362603240313240
private theorem box11133_13_gram21_checked : box11133_13_gram21.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_gram17_right = true :=
  Tree.checkToFrom_close_eq box11133_13_gram21_run (by decide +kernel)

def box11133_13_gram17 : Tree 12 := .split 0 0x0 3 4 (85743634662212) box11133_13_gram18 box11133_13_gram21
private theorem box11133_13_gram17_checked : box11133_13_gram17.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_gram13_right = true :=
  Tree.checkToFrom_split_eq box11133_13_gram17_run box11133_13_gram17_left_eq box11133_13_gram17_right_eq box11133_13_gram18_checked box11133_13_gram21_checked

def box11133_13_gram13 : Tree 12 := .split 3 0x3240a3424031 3 6 (48871594131190) box11133_13_gram14 box11133_13_gram17
private theorem box11133_13_gram13_checked : box11133_13_gram13.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box11133_13_gram13_run box11133_13_gram13_left_eq box11133_13_gram13_right_eq box11133_13_gram14_checked box11133_13_gram17_checked

def box11133_13_gram3 : Tree 12 := .split 0 0x0 3 4 (66389853808917) box11133_13_gram4 box11133_13_gram13
private theorem box11133_13_gram3_checked : box11133_13_gram3.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box11133_13_gram3_run box11133_13_gram3_left_eq box11133_13_gram3_right_eq box11133_13_gram4_checked box11133_13_gram13_checked

private theorem box11133_13_gram22_run : box11133_13_gram2_right.bind (run row11133Orientation.signs 0 0x0) = box11133_13_gram2_right :=
  run_from_zero row11133Orientation.signs 0 box11133_13_gram2_right

private def box11133_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_13_gram2_right 0 0 3 4 (66389853808917) false).map Grid.toRows)
private def box11133_13_gram22_left : Option (Grid 12) := box11133_13_gram22_leftRows.map Grid.ofRows
private theorem box11133_13_gram22_left_eq : splitChild? row11133Orientation.signs box11133_13_gram2_right 0 0 3 4 (66389853808917) false = box11133_13_gram22_left := by decide +kernel

private def box11133_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_13_gram2_right 0 0 3 4 (66389853808917) true).map Grid.toRows)
private def box11133_13_gram22_right : Option (Grid 12) := box11133_13_gram22_rightRows.map Grid.ofRows
private theorem box11133_13_gram22_right_eq : splitChild? row11133Orientation.signs box11133_13_gram2_right 0 0 3 4 (66389853808917) true = box11133_13_gram22_right := by decide +kernel

private theorem box11133_13_gram23_run : box11133_13_gram22_left.bind (run row11133Orientation.signs 0 0x0) = box11133_13_gram22_left :=
  run_from_zero row11133Orientation.signs 0 box11133_13_gram22_left

private def box11133_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_13_gram22_left 0 0 3 6 (91250198188915) false).map Grid.toRows)
private def box11133_13_gram23_left : Option (Grid 12) := box11133_13_gram23_leftRows.map Grid.ofRows
private theorem box11133_13_gram23_left_eq : splitChild? row11133Orientation.signs box11133_13_gram22_left 0 0 3 6 (91250198188915) false = box11133_13_gram23_left := by decide +kernel

private def box11133_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_13_gram22_left 0 0 3 6 (91250198188915) true).map Grid.toRows)
private def box11133_13_gram23_right : Option (Grid 12) := box11133_13_gram23_rightRows.map Grid.ofRows
private theorem box11133_13_gram23_right_eq : splitChild? row11133Orientation.signs box11133_13_gram22_left 0 0 3 6 (91250198188915) true = box11133_13_gram23_right := by decide +kernel

private theorem box11133_13_gram24_run : box11133_13_gram23_left.bind (run row11133Orientation.signs 0 0x0) = box11133_13_gram23_left :=
  run_from_zero row11133Orientation.signs 0 box11133_13_gram23_left

private def box11133_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_13_gram23_left 0 0 3 4 (47036072955622) false).map Grid.toRows)
private def box11133_13_gram24_left : Option (Grid 12) := box11133_13_gram24_leftRows.map Grid.ofRows
private theorem box11133_13_gram24_left_eq : splitChild? row11133Orientation.signs box11133_13_gram23_left 0 0 3 4 (47036072955622) false = box11133_13_gram24_left := by decide +kernel

private def box11133_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_13_gram23_left 0 0 3 4 (47036072955622) true).map Grid.toRows)
private def box11133_13_gram24_right : Option (Grid 12) := box11133_13_gram24_rightRows.map Grid.ofRows
private theorem box11133_13_gram24_right_eq : splitChild? row11133Orientation.signs box11133_13_gram23_left 0 0 3 4 (47036072955622) true = box11133_13_gram24_right := by decide +kernel

private theorem box11133_13_gram25_run : box11133_13_gram24_left.bind (run row11133Orientation.signs 0 0x0) = box11133_13_gram24_left :=
  run_from_zero row11133Orientation.signs 0 box11133_13_gram24_left

private def box11133_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_13_gram24_left 0 0 3 6 (80655547174484) false).map Grid.toRows)
private def box11133_13_gram25_left : Option (Grid 12) := box11133_13_gram25_leftRows.map Grid.ofRows
private theorem box11133_13_gram25_left_eq : splitChild? row11133Orientation.signs box11133_13_gram24_left 0 0 3 6 (80655547174484) false = box11133_13_gram25_left := by decide +kernel

private def box11133_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_13_gram24_left 0 0 3 6 (80655547174484) true).map Grid.toRows)
private def box11133_13_gram25_right : Option (Grid 12) := box11133_13_gram25_rightRows.map Grid.ofRows
private theorem box11133_13_gram25_right_eq : splitChild? row11133Orientation.signs box11133_13_gram24_left 0 0 3 6 (80655547174484) true = box11133_13_gram25_right := by decide +kernel

private def box11133_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram25_left.bind (run row11133Orientation.signs 1 0x6031))).map Grid.toRows)
private def box11133_13_gram26_run0 : Option (Grid 12) := box11133_13_gram26_run0Rows.map Grid.ofRows
private theorem box11133_13_gram26_run0_eq : (box11133_13_gram25_left.bind (run row11133Orientation.signs 1 0x6031)) = box11133_13_gram26_run0 := by decide +kernel

private theorem box11133_13_gram26_run : box11133_13_gram25_left.bind (run row11133Orientation.signs 1 0x6031) = box11133_13_gram26_run0 :=
  box11133_13_gram26_run0_eq

private def box11133_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_13_gram26_run0 0 0 3 4 (37359182528975) false).map Grid.toRows)
private def box11133_13_gram26_left : Option (Grid 12) := box11133_13_gram26_leftRows.map Grid.ofRows
private theorem box11133_13_gram26_left_eq : splitChild? row11133Orientation.signs box11133_13_gram26_run0 0 0 3 4 (37359182528975) false = box11133_13_gram26_left := by decide +kernel

private def box11133_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_13_gram26_run0 0 0 3 4 (37359182528975) true).map Grid.toRows)
private def box11133_13_gram26_right : Option (Grid 12) := box11133_13_gram26_rightRows.map Grid.ofRows
private theorem box11133_13_gram26_right_eq : splitChild? row11133Orientation.signs box11133_13_gram26_run0 0 0 3 4 (37359182528975) true = box11133_13_gram26_right := by decide +kernel

private def box11133_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram26_left.bind (run row11133Orientation.signs 9 0x312032b4b384849342633260936460434031))).map Grid.toRows)
private def box11133_13_gram27_run0 : Option (Grid 12) := box11133_13_gram27_run0Rows.map Grid.ofRows
private theorem box11133_13_gram27_run0_eq : (box11133_13_gram26_left.bind (run row11133Orientation.signs 9 0x312032b4b384849342633260936460434031)) = box11133_13_gram27_run0 := by decide +kernel

private theorem box11133_13_gram27_run : box11133_13_gram26_left.bind (run row11133Orientation.signs 9 0x312032b4b384849342633260936460434031) = box11133_13_gram27_run0 :=
  box11133_13_gram27_run0_eq

def box11133_13_gram27 : Tree 12 := .close 9 0x312032b4b384849342633260936460434031
private theorem box11133_13_gram27_checked : box11133_13_gram27.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_gram26_left = true :=
  Tree.checkToFrom_close_eq box11133_13_gram27_run (by decide +kernel)

private def box11133_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram26_right.bind (run row11133Orientation.signs 6 0xb3848493b342324093644031))).map Grid.toRows)
private def box11133_13_gram28_run0 : Option (Grid 12) := box11133_13_gram28_run0Rows.map Grid.ofRows
private theorem box11133_13_gram28_run0_eq : (box11133_13_gram26_right.bind (run row11133Orientation.signs 6 0xb3848493b342324093644031)) = box11133_13_gram28_run0 := by decide +kernel

private theorem box11133_13_gram28_run : box11133_13_gram26_right.bind (run row11133Orientation.signs 6 0xb3848493b342324093644031) = box11133_13_gram28_run0 :=
  box11133_13_gram28_run0_eq

def box11133_13_gram28 : Tree 12 := .close 6 0xb3848493b342324093644031
private theorem box11133_13_gram28_checked : box11133_13_gram28.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_gram26_right = true :=
  Tree.checkToFrom_close_eq box11133_13_gram28_run (by decide +kernel)

def box11133_13_gram26 : Tree 12 := .split 1 0x6031 3 4 (37359182528975) box11133_13_gram27 box11133_13_gram28
private theorem box11133_13_gram26_checked : box11133_13_gram26.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_gram25_left = true :=
  Tree.checkToFrom_split_eq box11133_13_gram26_run box11133_13_gram26_left_eq box11133_13_gram26_right_eq box11133_13_gram27_checked box11133_13_gram28_checked

private theorem box11133_13_gram29_run : box11133_13_gram25_right.bind (run row11133Orientation.signs 0 0x0) = box11133_13_gram25_right :=
  run_from_zero row11133Orientation.signs 0 box11133_13_gram25_right

private def box11133_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_13_gram25_right 0 0 3 4 (37359182528975) false).map Grid.toRows)
private def box11133_13_gram29_left : Option (Grid 12) := box11133_13_gram29_leftRows.map Grid.ofRows
private theorem box11133_13_gram29_left_eq : splitChild? row11133Orientation.signs box11133_13_gram25_right 0 0 3 4 (37359182528975) false = box11133_13_gram29_left := by decide +kernel

private def box11133_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_13_gram25_right 0 0 3 4 (37359182528975) true).map Grid.toRows)
private def box11133_13_gram29_right : Option (Grid 12) := box11133_13_gram29_rightRows.map Grid.ofRows
private theorem box11133_13_gram29_right_eq : splitChild? row11133Orientation.signs box11133_13_gram25_right 0 0 3 4 (37359182528975) true = box11133_13_gram29_right := by decide +kernel

private def box11133_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram29_left.bind (run row11133Orientation.signs 9 0xb4323261213032b4b3848493324093644031))).map Grid.toRows)
private def box11133_13_gram30_run0 : Option (Grid 12) := box11133_13_gram30_run0Rows.map Grid.ofRows
private theorem box11133_13_gram30_run0_eq : (box11133_13_gram29_left.bind (run row11133Orientation.signs 9 0xb4323261213032b4b3848493324093644031)) = box11133_13_gram30_run0 := by decide +kernel

private theorem box11133_13_gram30_run : box11133_13_gram29_left.bind (run row11133Orientation.signs 9 0xb4323261213032b4b3848493324093644031) = box11133_13_gram30_run0 :=
  box11133_13_gram30_run0_eq

def box11133_13_gram30 : Tree 12 := .close 9 0xb4323261213032b4b3848493324093644031
private theorem box11133_13_gram30_checked : box11133_13_gram30.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_gram29_left = true :=
  Tree.checkToFrom_close_eq box11133_13_gram30_run (by decide +kernel)

private def box11133_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram29_right.bind (run row11133Orientation.signs 10 0x30b4b384b0848493b043b34232409364b0424031))).map Grid.toRows)
private def box11133_13_gram31_run0 : Option (Grid 12) := box11133_13_gram31_run0Rows.map Grid.ofRows
private theorem box11133_13_gram31_run0_eq : (box11133_13_gram29_right.bind (run row11133Orientation.signs 10 0x30b4b384b0848493b043b34232409364b0424031)) = box11133_13_gram31_run0 := by decide +kernel

private theorem box11133_13_gram31_run : box11133_13_gram29_right.bind (run row11133Orientation.signs 10 0x30b4b384b0848493b043b34232409364b0424031) = box11133_13_gram31_run0 :=
  box11133_13_gram31_run0_eq

def box11133_13_gram31 : Tree 12 := .close 10 0x30b4b384b0848493b043b34232409364b0424031
private theorem box11133_13_gram31_checked : box11133_13_gram31.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_gram29_right = true :=
  Tree.checkToFrom_close_eq box11133_13_gram31_run (by decide +kernel)

def box11133_13_gram29 : Tree 12 := .split 0 0x0 3 4 (37359182528975) box11133_13_gram30 box11133_13_gram31
private theorem box11133_13_gram29_checked : box11133_13_gram29.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_gram25_right = true :=
  Tree.checkToFrom_split_eq box11133_13_gram29_run box11133_13_gram29_left_eq box11133_13_gram29_right_eq box11133_13_gram30_checked box11133_13_gram31_checked

def box11133_13_gram25 : Tree 12 := .split 0 0x0 3 6 (80655547174484) box11133_13_gram26 box11133_13_gram29
private theorem box11133_13_gram25_checked : box11133_13_gram25.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_gram24_left = true :=
  Tree.checkToFrom_split_eq box11133_13_gram25_run box11133_13_gram25_left_eq box11133_13_gram25_right_eq box11133_13_gram26_checked box11133_13_gram29_checked

private def box11133_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram24_right.bind (run row11133Orientation.signs 32 0xb398b964b643b632b398b9a7b2a5b643b243b742b342b398b9a7a2b5b2a5b742a2b5b2a5b243b398b9a7b6a7b742a2b5b2a574637263743232407430a2b5726342637063b24360313240b2a59364a643a24360434031))).map Grid.toRows)
private def box11133_13_gram32_run0 : Option (Grid 12) := box11133_13_gram32_run0Rows.map Grid.ofRows
private theorem box11133_13_gram32_run0_eq : (box11133_13_gram24_right.bind (run row11133Orientation.signs 32 0xb398b964b643b632b398b9a7b2a5b643b243b742b342b398b9a7a2b5b2a5b742a2b5b2a5b243b398b9a7b6a7b742a2b5b2a574637263743232407430a2b5726342637063b24360313240b2a59364a643a24360434031)) = box11133_13_gram32_run0 := by decide +kernel

private def box11133_13_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram32_run0.bind (run row11133Orientation.signs 11 0xb398b964b643b632b398b9a7b2a5b643b243b742b342))).map Grid.toRows)
private def box11133_13_gram32_run32 : Option (Grid 12) := box11133_13_gram32_run32Rows.map Grid.ofRows
private theorem box11133_13_gram32_run32_eq : (box11133_13_gram32_run0.bind (run row11133Orientation.signs 11 0xb398b964b643b632b398b9a7b2a5b643b243b742b342)) = box11133_13_gram32_run32 := by decide +kernel

private theorem box11133_13_gram32_run : box11133_13_gram24_right.bind (run row11133Orientation.signs 43 0xb398b964b643b632b398b9a7b2a5b643b243b742b342b398b9a7a2b5b2a5b742a2b5b2a5b243b398b9a7b6a7b742a2b5b2a574637263743232407430a2b5726342637063b24360313240b2a59364a643a24360434031) = box11133_13_gram32_run32 :=
  run_from_eq row11133Orientation.signs 32 11 0xb398b964b643b632b398b9a7b2a5b643b243b742b342b398b9a7a2b5b2a5b742a2b5b2a5b243b398b9a7b6a7b742a2b5b2a574637263743232407430a2b5726342637063b24360313240b2a59364a643a24360434031 box11133_13_gram32_run0_eq (box11133_13_gram32_run32_eq)

def box11133_13_gram32 : Tree 12 := .close 43 0xb398b964b643b632b398b9a7b2a5b643b243b742b342b398b9a7a2b5b2a5b742a2b5b2a5b243b398b9a7b6a7b742a2b5b2a574637263743232407430a2b5726342637063b24360313240b2a59364a643a24360434031
private theorem box11133_13_gram32_checked : box11133_13_gram32.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_gram24_right = true :=
  Tree.checkToFrom_close_eq box11133_13_gram32_run (by decide +kernel)

def box11133_13_gram24 : Tree 12 := .split 0 0x0 3 4 (47036072955622) box11133_13_gram25 box11133_13_gram32
private theorem box11133_13_gram24_checked : box11133_13_gram24.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_gram23_left = true :=
  Tree.checkToFrom_split_eq box11133_13_gram24_run box11133_13_gram24_left_eq box11133_13_gram24_right_eq box11133_13_gram25_checked box11133_13_gram32_checked

private def box11133_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram23_right.bind (run row11133Orientation.signs 1 0xa643))).map Grid.toRows)
private def box11133_13_gram33_run0 : Option (Grid 12) := box11133_13_gram33_run0Rows.map Grid.ofRows
private theorem box11133_13_gram33_run0_eq : (box11133_13_gram23_right.bind (run row11133Orientation.signs 1 0xa643)) = box11133_13_gram33_run0 := by decide +kernel

private theorem box11133_13_gram33_run : box11133_13_gram23_right.bind (run row11133Orientation.signs 1 0xa643) = box11133_13_gram33_run0 :=
  box11133_13_gram33_run0_eq

private def box11133_13_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_13_gram33_run0 0 0 3 4 (47036072955622) false).map Grid.toRows)
private def box11133_13_gram33_left : Option (Grid 12) := box11133_13_gram33_leftRows.map Grid.ofRows
private theorem box11133_13_gram33_left_eq : splitChild? row11133Orientation.signs box11133_13_gram33_run0 0 0 3 4 (47036072955622) false = box11133_13_gram33_left := by decide +kernel

private def box11133_13_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_13_gram33_run0 0 0 3 4 (47036072955622) true).map Grid.toRows)
private def box11133_13_gram33_right : Option (Grid 12) := box11133_13_gram33_rightRows.map Grid.ofRows
private theorem box11133_13_gram33_right_eq : splitChild? row11133Orientation.signs box11133_13_gram33_run0 0 0 3 4 (47036072955622) true = box11133_13_gram33_right := by decide +kernel

private def box11133_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram33_left.bind (run row11133Orientation.signs 3 0x2140a0424031))).map Grid.toRows)
private def box11133_13_gram34_run0 : Option (Grid 12) := box11133_13_gram34_run0Rows.map Grid.ofRows
private theorem box11133_13_gram34_run0_eq : (box11133_13_gram33_left.bind (run row11133Orientation.signs 3 0x2140a0424031)) = box11133_13_gram34_run0 := by decide +kernel

private theorem box11133_13_gram34_run : box11133_13_gram33_left.bind (run row11133Orientation.signs 3 0x2140a0424031) = box11133_13_gram34_run0 :=
  box11133_13_gram34_run0_eq

private def box11133_13_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_13_gram34_run0 0 0 3 6 (101844849203346) false).map Grid.toRows)
private def box11133_13_gram34_left : Option (Grid 12) := box11133_13_gram34_leftRows.map Grid.ofRows
private theorem box11133_13_gram34_left_eq : splitChild? row11133Orientation.signs box11133_13_gram34_run0 0 0 3 6 (101844849203346) false = box11133_13_gram34_left := by decide +kernel

private def box11133_13_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_13_gram34_run0 0 0 3 6 (101844849203346) true).map Grid.toRows)
private def box11133_13_gram34_right : Option (Grid 12) := box11133_13_gram34_rightRows.map Grid.ofRows
private theorem box11133_13_gram34_right_eq : splitChild? row11133Orientation.signs box11133_13_gram34_run0 0 0 3 6 (101844849203346) true = box11133_13_gram34_right := by decide +kernel

private def box11133_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram34_left.bind (run row11133Orientation.signs 1 0x9364))).map Grid.toRows)
private def box11133_13_gram35_run0 : Option (Grid 12) := box11133_13_gram35_run0Rows.map Grid.ofRows
private theorem box11133_13_gram35_run0_eq : (box11133_13_gram34_left.bind (run row11133Orientation.signs 1 0x9364)) = box11133_13_gram35_run0 := by decide +kernel

private theorem box11133_13_gram35_run : box11133_13_gram34_left.bind (run row11133Orientation.signs 1 0x9364) = box11133_13_gram35_run0 :=
  box11133_13_gram35_run0_eq

private def box11133_13_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_13_gram35_run0 0 0 3 4 (37359182528975) false).map Grid.toRows)
private def box11133_13_gram35_left : Option (Grid 12) := box11133_13_gram35_leftRows.map Grid.ofRows
private theorem box11133_13_gram35_left_eq : splitChild? row11133Orientation.signs box11133_13_gram35_run0 0 0 3 4 (37359182528975) false = box11133_13_gram35_left := by decide +kernel

private def box11133_13_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_13_gram35_run0 0 0 3 4 (37359182528975) true).map Grid.toRows)
private def box11133_13_gram35_right : Option (Grid 12) := box11133_13_gram35_rightRows.map Grid.ofRows
private theorem box11133_13_gram35_right_eq : splitChild? row11133Orientation.signs box11133_13_gram35_run0 0 0 3 4 (37359182528975) true = box11133_13_gram35_right := by decide +kernel

private def box11133_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram35_left.bind (run row11133Orientation.signs 32 0xb621b65021303210b2a5b06532b4b1834263b1635063b643b243a243b043b34265326032326121305320321053ba32b4b38481432170b398b6a7a39784937263b943b34272613240a376a674976493647463706361436043b04250424031))).map Grid.toRows)
private def box11133_13_gram36_run0 : Option (Grid 12) := box11133_13_gram36_run0Rows.map Grid.ofRows
private theorem box11133_13_gram36_run0_eq : (box11133_13_gram35_left.bind (run row11133Orientation.signs 32 0xb621b65021303210b2a5b06532b4b1834263b1635063b643b243a243b043b34265326032326121305320321053ba32b4b38481432170b398b6a7a39784937263b943b34272613240a376a674976493647463706361436043b04250424031)) = box11133_13_gram36_run0 := by decide +kernel

private def box11133_13_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram36_run0.bind (run row11133Orientation.signs 15 0xb621b65021303210b2a5b06532b4b1834263b1635063b643b243a243b043))).map Grid.toRows)
private def box11133_13_gram36_run32 : Option (Grid 12) := box11133_13_gram36_run32Rows.map Grid.ofRows
private theorem box11133_13_gram36_run32_eq : (box11133_13_gram36_run0.bind (run row11133Orientation.signs 15 0xb621b65021303210b2a5b06532b4b1834263b1635063b643b243a243b043)) = box11133_13_gram36_run32 := by decide +kernel

private theorem box11133_13_gram36_run : box11133_13_gram35_left.bind (run row11133Orientation.signs 47 0xb621b65021303210b2a5b06532b4b1834263b1635063b643b243a243b043b34265326032326121305320321053ba32b4b38481432170b398b6a7a39784937263b943b34272613240a376a674976493647463706361436043b04250424031) = box11133_13_gram36_run32 :=
  run_from_eq row11133Orientation.signs 32 15 0xb621b65021303210b2a5b06532b4b1834263b1635063b643b243a243b043b34265326032326121305320321053ba32b4b38481432170b398b6a7a39784937263b943b34272613240a376a674976493647463706361436043b04250424031 box11133_13_gram36_run0_eq (box11133_13_gram36_run32_eq)

def box11133_13_gram36 : Tree 12 := .close 47 0xb621b65021303210b2a5b06532b4b1834263b1635063b643b243a243b043b34265326032326121305320321053ba32b4b38481432170b398b6a7a39784937263b943b34272613240a376a674976493647463706361436043b04250424031
private theorem box11133_13_gram36_checked : box11133_13_gram36.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_gram35_left = true :=
  Tree.checkToFrom_close_eq box11133_13_gram36_run (by decide +kernel)

private def box11133_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram35_right.bind (run row11133Orientation.signs 24 0xb052b24050baa097b084a9648493b0439043804390625062b3423240b2a5a6749364849374637063a2436043b0424031))).map Grid.toRows)
private def box11133_13_gram37_run0 : Option (Grid 12) := box11133_13_gram37_run0Rows.map Grid.ofRows
private theorem box11133_13_gram37_run0_eq : (box11133_13_gram35_right.bind (run row11133Orientation.signs 24 0xb052b24050baa097b084a9648493b0439043804390625062b3423240b2a5a6749364849374637063a2436043b0424031)) = box11133_13_gram37_run0 := by decide +kernel

private theorem box11133_13_gram37_run : box11133_13_gram35_right.bind (run row11133Orientation.signs 24 0xb052b24050baa097b084a9648493b0439043804390625062b3423240b2a5a6749364849374637063a2436043b0424031) = box11133_13_gram37_run0 :=
  box11133_13_gram37_run0_eq

def box11133_13_gram37 : Tree 12 := .close 24 0xb052b24050baa097b084a9648493b0439043804390625062b3423240b2a5a6749364849374637063a2436043b0424031
private theorem box11133_13_gram37_checked : box11133_13_gram37.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_gram35_right = true :=
  Tree.checkToFrom_close_eq box11133_13_gram37_run (by decide +kernel)

def box11133_13_gram35 : Tree 12 := .split 1 0x9364 3 4 (37359182528975) box11133_13_gram36 box11133_13_gram37
private theorem box11133_13_gram35_checked : box11133_13_gram35.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_gram34_left = true :=
  Tree.checkToFrom_split_eq box11133_13_gram35_run box11133_13_gram35_left_eq box11133_13_gram35_right_eq box11133_13_gram36_checked box11133_13_gram37_checked

private def box11133_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram34_right.bind (run row11133Orientation.signs 8 0x21707263321021707263321070636043))).map Grid.toRows)
private def box11133_13_gram38_run0 : Option (Grid 12) := box11133_13_gram38_run0Rows.map Grid.ofRows
private theorem box11133_13_gram38_run0_eq : (box11133_13_gram34_right.bind (run row11133Orientation.signs 8 0x21707263321021707263321070636043)) = box11133_13_gram38_run0 := by decide +kernel

private theorem box11133_13_gram38_run : box11133_13_gram34_right.bind (run row11133Orientation.signs 8 0x21707263321021707263321070636043) = box11133_13_gram38_run0 :=
  box11133_13_gram38_run0_eq

private def box11133_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_13_gram38_run0 0 0 3 4 (37359182528975) false).map Grid.toRows)
private def box11133_13_gram38_left : Option (Grid 12) := box11133_13_gram38_leftRows.map Grid.ofRows
private theorem box11133_13_gram38_left_eq : splitChild? row11133Orientation.signs box11133_13_gram38_run0 0 0 3 4 (37359182528975) false = box11133_13_gram38_left := by decide +kernel

private def box11133_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_13_gram38_run0 0 0 3 4 (37359182528975) true).map Grid.toRows)
private def box11133_13_gram38_right : Option (Grid 12) := box11133_13_gram38_rightRows.map Grid.ofRows
private theorem box11133_13_gram38_right_eq : splitChild? row11133Orientation.signs box11133_13_gram38_run0 0 0 3 4 (37359182528975) true = box11133_13_gram38_right := by decide +kernel

private def box11133_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram38_left.bind (run row11133Orientation.signs 32 0xb2a5b2433210b398a2b5b2a5b943b2432130a2b532b4b384b243b398b943b3423210b398b943b34221703210b3987263b943b342726132612170321061948493726391437261217032409364726370636143604340313210))).map Grid.toRows)
private def box11133_13_gram39_run0 : Option (Grid 12) := box11133_13_gram39_run0Rows.map Grid.ofRows
private theorem box11133_13_gram39_run0_eq : (box11133_13_gram38_left.bind (run row11133Orientation.signs 32 0xb2a5b2433210b398a2b5b2a5b943b2432130a2b532b4b384b243b398b943b3423210b398b943b34221703210b3987263b943b342726132612170321061948493726391437261217032409364726370636143604340313210)) = box11133_13_gram39_run0 := by decide +kernel

private def box11133_13_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram39_run0.bind (run row11133Orientation.signs 12 0xb2a5b2433210b398a2b5b2a5b943b2432130a2b532b4b384))).map Grid.toRows)
private def box11133_13_gram39_run32 : Option (Grid 12) := box11133_13_gram39_run32Rows.map Grid.ofRows
private theorem box11133_13_gram39_run32_eq : (box11133_13_gram39_run0.bind (run row11133Orientation.signs 12 0xb2a5b2433210b398a2b5b2a5b943b2432130a2b532b4b384)) = box11133_13_gram39_run32 := by decide +kernel

private theorem box11133_13_gram39_run : box11133_13_gram38_left.bind (run row11133Orientation.signs 44 0xb2a5b2433210b398a2b5b2a5b943b2432130a2b532b4b384b243b398b943b3423210b398b943b34221703210b3987263b943b342726132612170321061948493726391437261217032409364726370636143604340313210) = box11133_13_gram39_run32 :=
  run_from_eq row11133Orientation.signs 32 12 0xb2a5b2433210b398a2b5b2a5b943b2432130a2b532b4b384b243b398b943b3423210b398b943b34221703210b3987263b943b342726132612170321061948493726391437261217032409364726370636143604340313210 box11133_13_gram39_run0_eq (box11133_13_gram39_run32_eq)

def box11133_13_gram39 : Tree 12 := .close 44 0xb2a5b2433210b398a2b5b2a5b943b2432130a2b532b4b384b243b398b943b3423210b398b943b34221703210b3987263b943b342726132612170321061948493726391437261217032409364726370636143604340313210
private theorem box11133_13_gram39_checked : box11133_13_gram39.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_gram38_left = true :=
  Tree.checkToFrom_close_eq box11133_13_gram39_run (by decide +kernel)

private def box11133_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram38_right.bind (run row11133Orientation.signs 32 0x543254ba53bab398b9a7b48354a2b742b342b398a2b5b2a5a964849372634263a253b943b243a2435362b34265323240532065a753a7a397a376a6749764936432647463a6434031))).map Grid.toRows)
private def box11133_13_gram40_run0 : Option (Grid 12) := box11133_13_gram40_run0Rows.map Grid.ofRows
private theorem box11133_13_gram40_run0_eq : (box11133_13_gram38_right.bind (run row11133Orientation.signs 32 0x543254ba53bab398b9a7b48354a2b742b342b398a2b5b2a5a964849372634263a253b943b243a2435362b34265323240532065a753a7a397a376a6749764936432647463a6434031)) = box11133_13_gram40_run0 := by decide +kernel

private def box11133_13_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram40_run0.bind (run row11133Orientation.signs 4 0x543254ba53bab398))).map Grid.toRows)
private def box11133_13_gram40_run32 : Option (Grid 12) := box11133_13_gram40_run32Rows.map Grid.ofRows
private theorem box11133_13_gram40_run32_eq : (box11133_13_gram40_run0.bind (run row11133Orientation.signs 4 0x543254ba53bab398)) = box11133_13_gram40_run32 := by decide +kernel

private theorem box11133_13_gram40_run : box11133_13_gram38_right.bind (run row11133Orientation.signs 36 0x543254ba53bab398b9a7b48354a2b742b342b398a2b5b2a5a964849372634263a253b943b243a2435362b34265323240532065a753a7a397a376a6749764936432647463a6434031) = box11133_13_gram40_run32 :=
  run_from_eq row11133Orientation.signs 32 4 0x543254ba53bab398b9a7b48354a2b742b342b398a2b5b2a5a964849372634263a253b943b243a2435362b34265323240532065a753a7a397a376a6749764936432647463a6434031 box11133_13_gram40_run0_eq (box11133_13_gram40_run32_eq)

def box11133_13_gram40 : Tree 12 := .close 36 0x543254ba53bab398b9a7b48354a2b742b342b398a2b5b2a5a964849372634263a253b943b243a2435362b34265323240532065a753a7a397a376a6749764936432647463a6434031
private theorem box11133_13_gram40_checked : box11133_13_gram40.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_gram38_right = true :=
  Tree.checkToFrom_close_eq box11133_13_gram40_run (by decide +kernel)

def box11133_13_gram38 : Tree 12 := .split 8 0x21707263321021707263321070636043 3 4 (37359182528975) box11133_13_gram39 box11133_13_gram40
private theorem box11133_13_gram38_checked : box11133_13_gram38.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_gram34_right = true :=
  Tree.checkToFrom_split_eq box11133_13_gram38_run box11133_13_gram38_left_eq box11133_13_gram38_right_eq box11133_13_gram39_checked box11133_13_gram40_checked

def box11133_13_gram34 : Tree 12 := .split 3 0x2140a0424031 3 6 (101844849203346) box11133_13_gram35 box11133_13_gram38
private theorem box11133_13_gram34_checked : box11133_13_gram34.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_gram33_left = true :=
  Tree.checkToFrom_split_eq box11133_13_gram34_run box11133_13_gram34_left_eq box11133_13_gram34_right_eq box11133_13_gram35_checked box11133_13_gram38_checked

private def box11133_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram33_right.bind (run row11133Orientation.signs 32 0x42a774b67496a2b5b2a5a2b4b694b652b980b480b24097bab098a2b5b26565b4b694b9648043b04284b08490b980b480b240b098b9a7b6a7b2a5b694b6438043b742a642b342b04284b08490b980b9407430b9a7a2b5b2a580439062b742b042604274328490a2b5b2a59264726342637063b243b0439062b342b042604260323240a2b5b2a5a26492644263b2439243324093643264a6434031))).map Grid.toRows)
private def box11133_13_gram41_run0 : Option (Grid 12) := box11133_13_gram41_run0Rows.map Grid.ofRows
private theorem box11133_13_gram41_run0_eq : (box11133_13_gram33_right.bind (run row11133Orientation.signs 32 0x42a774b67496a2b5b2a5a2b4b694b652b980b480b24097bab098a2b5b26565b4b694b9648043b04284b08490b980b480b240b098b9a7b6a7b2a5b694b6438043b742a642b342b04284b08490b980b9407430b9a7a2b5b2a580439062b742b042604274328490a2b5b2a59264726342637063b243b0439062b342b042604260323240a2b5b2a5a26492644263b2439243324093643264a6434031)) = box11133_13_gram41_run0 := by decide +kernel

private def box11133_13_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram41_run0.bind (run row11133Orientation.signs 32 0x42a774b67496a2b5b2a5a2b4b694b652b980b480b24097bab098a2b5b26565b4b694b9648043b04284b08490b980b480b240b098b9a7b6a7b2a5b694b6438043b742a642b342b04284b08490b980b9407430b9a7a2b5b2a58043))).map Grid.toRows)
private def box11133_13_gram41_run32 : Option (Grid 12) := box11133_13_gram41_run32Rows.map Grid.ofRows
private theorem box11133_13_gram41_run32_eq : (box11133_13_gram41_run0.bind (run row11133Orientation.signs 32 0x42a774b67496a2b5b2a5a2b4b694b652b980b480b24097bab098a2b5b26565b4b694b9648043b04284b08490b980b480b240b098b9a7b6a7b2a5b694b6438043b742a642b342b04284b08490b980b9407430b9a7a2b5b2a58043)) = box11133_13_gram41_run32 := by decide +kernel

private def box11133_13_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram41_run32.bind (run row11133Orientation.signs 13 0x42a774b67496a2b5b2a5a2b4b694b652b980b480b24097bab098))).map Grid.toRows)
private def box11133_13_gram41_run64 : Option (Grid 12) := box11133_13_gram41_run64Rows.map Grid.ofRows
private theorem box11133_13_gram41_run64_eq : (box11133_13_gram41_run32.bind (run row11133Orientation.signs 13 0x42a774b67496a2b5b2a5a2b4b694b652b980b480b24097bab098)) = box11133_13_gram41_run64 := by decide +kernel

private theorem box11133_13_gram41_run : box11133_13_gram33_right.bind (run row11133Orientation.signs 77 0x42a774b67496a2b5b2a5a2b4b694b652b980b480b24097bab098a2b5b26565b4b694b9648043b04284b08490b980b480b240b098b9a7b6a7b2a5b694b6438043b742a642b342b04284b08490b980b9407430b9a7a2b5b2a580439062b742b042604274328490a2b5b2a59264726342637063b243b0439062b342b042604260323240a2b5b2a5a26492644263b2439243324093643264a6434031) = box11133_13_gram41_run64 :=
  run_from_eq row11133Orientation.signs 32 45 0x42a774b67496a2b5b2a5a2b4b694b652b980b480b24097bab098a2b5b26565b4b694b9648043b04284b08490b980b480b240b098b9a7b6a7b2a5b694b6438043b742a642b342b04284b08490b980b9407430b9a7a2b5b2a580439062b742b042604274328490a2b5b2a59264726342637063b243b0439062b342b042604260323240a2b5b2a5a26492644263b2439243324093643264a6434031 box11133_13_gram41_run0_eq (run_from_eq row11133Orientation.signs 32 13 0x42a774b67496a2b5b2a5a2b4b694b652b980b480b24097bab098a2b5b26565b4b694b9648043b04284b08490b980b480b240b098b9a7b6a7b2a5b694b6438043b742a642b342b04284b08490b980b9407430b9a7a2b5b2a58043 box11133_13_gram41_run32_eq (box11133_13_gram41_run64_eq))

def box11133_13_gram41 : Tree 12 := .close 77 0x42a774b67496a2b5b2a5a2b4b694b652b980b480b24097bab098a2b5b26565b4b694b9648043b04284b08490b980b480b240b098b9a7b6a7b2a5b694b6438043b742a642b342b04284b08490b980b9407430b9a7a2b5b2a580439062b742b042604274328490a2b5b2a59264726342637063b243b0439062b342b042604260323240a2b5b2a5a26492644263b2439243324093643264a6434031
private theorem box11133_13_gram41_checked : box11133_13_gram41.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_gram33_right = true :=
  Tree.checkToFrom_close_eq box11133_13_gram41_run (by decide +kernel)

def box11133_13_gram33 : Tree 12 := .split 1 0xa643 3 4 (47036072955622) box11133_13_gram34 box11133_13_gram41
private theorem box11133_13_gram33_checked : box11133_13_gram33.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_gram23_right = true :=
  Tree.checkToFrom_split_eq box11133_13_gram33_run box11133_13_gram33_left_eq box11133_13_gram33_right_eq box11133_13_gram34_checked box11133_13_gram41_checked

def box11133_13_gram23 : Tree 12 := .split 0 0x0 3 6 (91250198188915) box11133_13_gram24 box11133_13_gram33
private theorem box11133_13_gram23_checked : box11133_13_gram23.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_gram22_left = true :=
  Tree.checkToFrom_split_eq box11133_13_gram23_run box11133_13_gram23_left_eq box11133_13_gram23_right_eq box11133_13_gram24_checked box11133_13_gram33_checked

private def box11133_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram22_right.bind (run row11133Orientation.signs 4 0x9243324093644031))).map Grid.toRows)
private def box11133_13_gram42_run0 : Option (Grid 12) := box11133_13_gram42_run0Rows.map Grid.ofRows
private theorem box11133_13_gram42_run0_eq : (box11133_13_gram22_right.bind (run row11133Orientation.signs 4 0x9243324093644031)) = box11133_13_gram42_run0 := by decide +kernel

private theorem box11133_13_gram42_run : box11133_13_gram22_right.bind (run row11133Orientation.signs 4 0x9243324093644031) = box11133_13_gram42_run0 :=
  box11133_13_gram42_run0_eq

private def box11133_13_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_13_gram42_run0 0 0 3 6 (91250198188915) false).map Grid.toRows)
private def box11133_13_gram42_left : Option (Grid 12) := box11133_13_gram42_leftRows.map Grid.ofRows
private theorem box11133_13_gram42_left_eq : splitChild? row11133Orientation.signs box11133_13_gram42_run0 0 0 3 6 (91250198188915) false = box11133_13_gram42_left := by decide +kernel

private def box11133_13_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_13_gram42_run0 0 0 3 6 (91250198188915) true).map Grid.toRows)
private def box11133_13_gram42_right : Option (Grid 12) := box11133_13_gram42_rightRows.map Grid.ofRows
private theorem box11133_13_gram42_right_eq : splitChild? row11133Orientation.signs box11133_13_gram42_run0 0 0 3 6 (91250198188915) true = box11133_13_gram42_right := by decide +kernel

private def box11133_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram42_left.bind (run row11133Orientation.signs 12 0x849092644263904390626032324092648463726342636031))).map Grid.toRows)
private def box11133_13_gram43_run0 : Option (Grid 12) := box11133_13_gram43_run0Rows.map Grid.ofRows
private theorem box11133_13_gram43_run0_eq : (box11133_13_gram42_left.bind (run row11133Orientation.signs 12 0x849092644263904390626032324092648463726342636031)) = box11133_13_gram43_run0 := by decide +kernel

private theorem box11133_13_gram43_run : box11133_13_gram42_left.bind (run row11133Orientation.signs 12 0x849092644263904390626032324092648463726342636031) = box11133_13_gram43_run0 :=
  box11133_13_gram43_run0_eq

private def box11133_13_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_13_gram43_run0 0 0 3 4 (85743634662212) false).map Grid.toRows)
private def box11133_13_gram43_left : Option (Grid 12) := box11133_13_gram43_leftRows.map Grid.ofRows
private theorem box11133_13_gram43_left_eq : splitChild? row11133Orientation.signs box11133_13_gram43_run0 0 0 3 4 (85743634662212) false = box11133_13_gram43_left := by decide +kernel

private def box11133_13_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_13_gram43_run0 0 0 3 4 (85743634662212) true).map Grid.toRows)
private def box11133_13_gram43_right : Option (Grid 12) := box11133_13_gram43_rightRows.map Grid.ofRows
private theorem box11133_13_gram43_right_eq : splitChild? row11133Orientation.signs box11133_13_gram43_run0 0 0 3 4 (85743634662212) true = box11133_13_gram43_right := by decide +kernel

private def box11133_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram43_left.bind (run row11133Orientation.signs 32 0x80b4b084b0438043b04284b08490b398b9a7b2a5a243b043804393629062b742b342b04260426032849032407430b2a592647463726342637063a2438043604390627432603240313240))).map Grid.toRows)
private def box11133_13_gram44_run0 : Option (Grid 12) := box11133_13_gram44_run0Rows.map Grid.ofRows
private theorem box11133_13_gram44_run0_eq : (box11133_13_gram43_left.bind (run row11133Orientation.signs 32 0x80b4b084b0438043b04284b08490b398b9a7b2a5a243b043804393629062b742b342b04260426032849032407430b2a592647463726342637063a2438043604390627432603240313240)) = box11133_13_gram44_run0 := by decide +kernel

private def box11133_13_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram44_run0.bind (run row11133Orientation.signs 5 0x80b4b084b0438043b042))).map Grid.toRows)
private def box11133_13_gram44_run32 : Option (Grid 12) := box11133_13_gram44_run32Rows.map Grid.ofRows
private theorem box11133_13_gram44_run32_eq : (box11133_13_gram44_run0.bind (run row11133Orientation.signs 5 0x80b4b084b0438043b042)) = box11133_13_gram44_run32 := by decide +kernel

private theorem box11133_13_gram44_run : box11133_13_gram43_left.bind (run row11133Orientation.signs 37 0x80b4b084b0438043b04284b08490b398b9a7b2a5a243b043804393629062b742b342b04260426032849032407430b2a592647463726342637063a2438043604390627432603240313240) = box11133_13_gram44_run32 :=
  run_from_eq row11133Orientation.signs 32 5 0x80b4b084b0438043b04284b08490b398b9a7b2a5a243b043804393629062b742b342b04260426032849032407430b2a592647463726342637063a2438043604390627432603240313240 box11133_13_gram44_run0_eq (box11133_13_gram44_run32_eq)

def box11133_13_gram44 : Tree 12 := .close 37 0x80b4b084b0438043b04284b08490b398b9a7b2a5a243b043804393629062b742b342b04260426032849032407430b2a592647463726342637063a2438043604390627432603240313240
private theorem box11133_13_gram44_checked : box11133_13_gram44.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_gram43_left = true :=
  Tree.checkToFrom_close_eq box11133_13_gram44_run (by decide +kernel)

private def box11133_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram43_right.bind (run row11133Orientation.signs 2 0x43203264))).map Grid.toRows)
private def box11133_13_gram45_run0 : Option (Grid 12) := box11133_13_gram45_run0Rows.map Grid.ofRows
private theorem box11133_13_gram45_run0_eq : (box11133_13_gram43_right.bind (run row11133Orientation.signs 2 0x43203264)) = box11133_13_gram45_run0 := by decide +kernel

private theorem box11133_13_gram45_run : box11133_13_gram43_right.bind (run row11133Orientation.signs 2 0x43203264) = box11133_13_gram45_run0 :=
  box11133_13_gram45_run0_eq

def box11133_13_gram45 : Tree 12 := .close 2 0x43203264
private theorem box11133_13_gram45_checked : box11133_13_gram45.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_gram43_right = true :=
  Tree.checkToFrom_close_eq box11133_13_gram45_run (by decide +kernel)

def box11133_13_gram43 : Tree 12 := .split 12 0x849092644263904390626032324092648463726342636031 3 4 (85743634662212) box11133_13_gram44 box11133_13_gram45
private theorem box11133_13_gram43_checked : box11133_13_gram43.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_gram42_left = true :=
  Tree.checkToFrom_split_eq box11133_13_gram43_run box11133_13_gram43_left_eq box11133_13_gram43_right_eq box11133_13_gram44_checked box11133_13_gram45_checked

private def box11133_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram42_right.bind (run row11133Orientation.signs 2 0x43203264))).map Grid.toRows)
private def box11133_13_gram46_run0 : Option (Grid 12) := box11133_13_gram46_run0Rows.map Grid.ofRows
private theorem box11133_13_gram46_run0_eq : (box11133_13_gram42_right.bind (run row11133Orientation.signs 2 0x43203264)) = box11133_13_gram46_run0 := by decide +kernel

private theorem box11133_13_gram46_run : box11133_13_gram42_right.bind (run row11133Orientation.signs 2 0x43203264) = box11133_13_gram46_run0 :=
  box11133_13_gram46_run0_eq

def box11133_13_gram46 : Tree 12 := .close 2 0x43203264
private theorem box11133_13_gram46_checked : box11133_13_gram46.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_gram42_right = true :=
  Tree.checkToFrom_close_eq box11133_13_gram46_run (by decide +kernel)

def box11133_13_gram42 : Tree 12 := .split 4 0x9243324093644031 3 6 (91250198188915) box11133_13_gram43 box11133_13_gram46
private theorem box11133_13_gram42_checked : box11133_13_gram42.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_gram22_right = true :=
  Tree.checkToFrom_split_eq box11133_13_gram42_run box11133_13_gram42_left_eq box11133_13_gram42_right_eq box11133_13_gram43_checked box11133_13_gram46_checked

def box11133_13_gram22 : Tree 12 := .split 0 0x0 3 4 (66389853808917) box11133_13_gram23 box11133_13_gram42
private theorem box11133_13_gram22_checked : box11133_13_gram22.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box11133_13_gram22_run box11133_13_gram22_left_eq box11133_13_gram22_right_eq box11133_13_gram23_checked box11133_13_gram42_checked

def box11133_13_gram2 : Tree 12 := .split 1 0x3210 3 6 (70060896160053) box11133_13_gram3 box11133_13_gram22
private theorem box11133_13_gram2_checked : box11133_13_gram2.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box11133_13_gram2_run box11133_13_gram2_left_eq box11133_13_gram2_right_eq box11133_13_gram3_checked box11133_13_gram22_checked

private def box11133_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram1_right.bind (run row11133Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11133_13_gram47_run0 : Option (Grid 12) := box11133_13_gram47_run0Rows.map Grid.ofRows
private theorem box11133_13_gram47_run0_eq : (box11133_13_gram1_right.bind (run row11133Orientation.signs 1 0x3041)) = box11133_13_gram47_run0 := by decide +kernel

private theorem box11133_13_gram47_run : box11133_13_gram1_right.bind (run row11133Orientation.signs 1 0x3041) = box11133_13_gram47_run0 :=
  box11133_13_gram47_run0_eq

def box11133_13_gram47 : Tree 12 := .close 1 0x3041
private theorem box11133_13_gram47_checked : box11133_13_gram47.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box11133_13_gram47_run (by decide +kernel)

def box11133_13_gram1 : Tree 12 := .split 0 0x0 3 4 (105097415515507) box11133_13_gram2 box11133_13_gram47
theorem box11133_13_gram1_checked : box11133_13_gram1.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box11133_13_gram1_run box11133_13_gram1_left_eq box11133_13_gram1_right_eq box11133_13_gram2_checked box11133_13_gram47_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
