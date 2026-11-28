module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Box14.Bounds

/-! # Gram checks for row 11133 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11133_14_gram3_run : box11133_14_gram2_left.bind (run row11133Orientation.signs 0 0x0) = box11133_14_gram2_left :=
  run_from_zero row11133Orientation.signs 0 box11133_14_gram2_left

private def box11133_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram2_left 0 0 3 4 (67173165541299) false).map Grid.toRows)
private def box11133_14_gram3_left : Option (Grid 12) := box11133_14_gram3_leftRows.map Grid.ofRows
private theorem box11133_14_gram3_left_eq : splitChild? row11133Orientation.signs box11133_14_gram2_left 0 0 3 4 (67173165541299) false = box11133_14_gram3_left := by decide +kernel

private def box11133_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram2_left 0 0 3 4 (67173165541299) true).map Grid.toRows)
private def box11133_14_gram3_right : Option (Grid 12) := box11133_14_gram3_rightRows.map Grid.ofRows
private theorem box11133_14_gram3_right_eq : splitChild? row11133Orientation.signs box11133_14_gram2_left 0 0 3 4 (67173165541299) true = box11133_14_gram3_right := by decide +kernel

private theorem box11133_14_gram4_run : box11133_14_gram3_left.bind (run row11133Orientation.signs 0 0x0) = box11133_14_gram3_left :=
  run_from_zero row11133Orientation.signs 0 box11133_14_gram3_left

private def box11133_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram3_left 0 0 3 6 (49619645932893) false).map Grid.toRows)
private def box11133_14_gram4_left : Option (Grid 12) := box11133_14_gram4_leftRows.map Grid.ofRows
private theorem box11133_14_gram4_left_eq : splitChild? row11133Orientation.signs box11133_14_gram3_left 0 0 3 6 (49619645932893) false = box11133_14_gram4_left := by decide +kernel

private def box11133_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram3_left 0 0 3 6 (49619645932893) true).map Grid.toRows)
private def box11133_14_gram4_right : Option (Grid 12) := box11133_14_gram4_rightRows.map Grid.ofRows
private theorem box11133_14_gram4_right_eq : splitChild? row11133Orientation.signs box11133_14_gram3_left 0 0 3 6 (49619645932893) true = box11133_14_gram4_right := by decide +kernel

private def box11133_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram4_left.bind (run row11133Orientation.signs 6 0x5376b2a5a297726332606031))).map Grid.toRows)
private def box11133_14_gram5_run0 : Option (Grid 12) := box11133_14_gram5_run0Rows.map Grid.ofRows
private theorem box11133_14_gram5_run0_eq : (box11133_14_gram4_left.bind (run row11133Orientation.signs 6 0x5376b2a5a297726332606031)) = box11133_14_gram5_run0 := by decide +kernel

private theorem box11133_14_gram5_run : box11133_14_gram4_left.bind (run row11133Orientation.signs 6 0x5376b2a5a297726332606031) = box11133_14_gram5_run0 :=
  box11133_14_gram5_run0_eq

private def box11133_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram5_run0 0 0 3 4 (47975763900004) false).map Grid.toRows)
private def box11133_14_gram5_left : Option (Grid 12) := box11133_14_gram5_leftRows.map Grid.ofRows
private theorem box11133_14_gram5_left_eq : splitChild? row11133Orientation.signs box11133_14_gram5_run0 0 0 3 4 (47975763900004) false = box11133_14_gram5_left := by decide +kernel

private def box11133_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram5_run0 0 0 3 4 (47975763900004) true).map Grid.toRows)
private def box11133_14_gram5_right : Option (Grid 12) := box11133_14_gram5_rightRows.map Grid.ofRows
private theorem box11133_14_gram5_right_eq : splitChild? row11133Orientation.signs box11133_14_gram5_run0 0 0 3 4 (47975763900004) true = box11133_14_gram5_right := by decide +kernel

private def box11133_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram5_left.bind (run row11133Orientation.signs 15 0x938484b3b3423261213032b4b384849342633260b3989364604393414031))).map Grid.toRows)
private def box11133_14_gram6_run0 : Option (Grid 12) := box11133_14_gram6_run0Rows.map Grid.ofRows
private theorem box11133_14_gram6_run0_eq : (box11133_14_gram5_left.bind (run row11133Orientation.signs 15 0x938484b3b3423261213032b4b384849342633260b3989364604393414031)) = box11133_14_gram6_run0 := by decide +kernel

private theorem box11133_14_gram6_run : box11133_14_gram5_left.bind (run row11133Orientation.signs 15 0x938484b3b3423261213032b4b384849342633260b3989364604393414031) = box11133_14_gram6_run0 :=
  box11133_14_gram6_run0_eq

def box11133_14_gram6 : Tree 12 := .close 15 0x938484b3b3423261213032b4b384849342633260b3989364604393414031
private theorem box11133_14_gram6_checked : box11133_14_gram6.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box11133_14_gram6_run (by decide +kernel)

private def box11133_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram5_right.bind (run row11133Orientation.signs 25 0xb653b643b342b6326532324053bab3985376b2a5a27372634263b943b643b243b3426532324053bab39893646543a3424031))).map Grid.toRows)
private def box11133_14_gram7_run0 : Option (Grid 12) := box11133_14_gram7_run0Rows.map Grid.ofRows
private theorem box11133_14_gram7_run0_eq : (box11133_14_gram5_right.bind (run row11133Orientation.signs 25 0xb653b643b342b6326532324053bab3985376b2a5a27372634263b943b643b243b3426532324053bab39893646543a3424031)) = box11133_14_gram7_run0 := by decide +kernel

private theorem box11133_14_gram7_run : box11133_14_gram5_right.bind (run row11133Orientation.signs 25 0xb653b643b342b6326532324053bab3985376b2a5a27372634263b943b643b243b3426532324053bab39893646543a3424031) = box11133_14_gram7_run0 :=
  box11133_14_gram7_run0_eq

def box11133_14_gram7 : Tree 12 := .close 25 0xb653b643b342b6326532324053bab3985376b2a5a27372634263b943b643b243b3426532324053bab39893646543a3424031
private theorem box11133_14_gram7_checked : box11133_14_gram7.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram5_right = true :=
  Tree.checkToFrom_close_eq box11133_14_gram7_run (by decide +kernel)

def box11133_14_gram5 : Tree 12 := .split 6 0x5376b2a5a297726332606031 3 4 (47975763900004) box11133_14_gram6 box11133_14_gram7
private theorem box11133_14_gram5_checked : box11133_14_gram5.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box11133_14_gram5_run box11133_14_gram5_left_eq box11133_14_gram5_right_eq box11133_14_gram6_checked box11133_14_gram7_checked

private def box11133_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram4_right.bind (run row11133Orientation.signs 1 0x9364))).map Grid.toRows)
private def box11133_14_gram8_run0 : Option (Grid 12) := box11133_14_gram8_run0Rows.map Grid.ofRows
private theorem box11133_14_gram8_run0_eq : (box11133_14_gram4_right.bind (run row11133Orientation.signs 1 0x9364)) = box11133_14_gram8_run0 := by decide +kernel

private theorem box11133_14_gram8_run : box11133_14_gram4_right.bind (run row11133Orientation.signs 1 0x9364) = box11133_14_gram8_run0 :=
  box11133_14_gram8_run0_eq

private def box11133_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram8_run0 0 0 3 4 (47975763900004) false).map Grid.toRows)
private def box11133_14_gram8_left : Option (Grid 12) := box11133_14_gram8_leftRows.map Grid.ofRows
private theorem box11133_14_gram8_left_eq : splitChild? row11133Orientation.signs box11133_14_gram8_run0 0 0 3 4 (47975763900004) false = box11133_14_gram8_left := by decide +kernel

private def box11133_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram8_run0 0 0 3 4 (47975763900004) true).map Grid.toRows)
private def box11133_14_gram8_right : Option (Grid 12) := box11133_14_gram8_rightRows.map Grid.ofRows
private theorem box11133_14_gram8_right_eq : splitChild? row11133Orientation.signs box11133_14_gram8_run0 0 0 3 4 (47975763900004) true = box11133_14_gram8_right := by decide +kernel

private def box11133_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram8_left.bind (run row11133Orientation.signs 5 0xb398b2a59364a2436143))).map Grid.toRows)
private def box11133_14_gram9_run0 : Option (Grid 12) := box11133_14_gram9_run0Rows.map Grid.ofRows
private theorem box11133_14_gram9_run0_eq : (box11133_14_gram8_left.bind (run row11133Orientation.signs 5 0xb398b2a59364a2436143)) = box11133_14_gram9_run0 := by decide +kernel

private theorem box11133_14_gram9_run : box11133_14_gram8_left.bind (run row11133Orientation.signs 5 0xb398b2a59364a2436143) = box11133_14_gram9_run0 :=
  box11133_14_gram9_run0_eq

private def box11133_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram9_run0 0 0 3 6 (60040287769984) false).map Grid.toRows)
private def box11133_14_gram9_left : Option (Grid 12) := box11133_14_gram9_leftRows.map Grid.ofRows
private theorem box11133_14_gram9_left_eq : splitChild? row11133Orientation.signs box11133_14_gram9_run0 0 0 3 6 (60040287769984) false = box11133_14_gram9_left := by decide +kernel

private def box11133_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram9_run0 0 0 3 6 (60040287769984) true).map Grid.toRows)
private def box11133_14_gram9_right : Option (Grid 12) := box11133_14_gram9_rightRows.map Grid.ofRows
private theorem box11133_14_gram9_right_eq : splitChild? row11133Orientation.signs box11133_14_gram9_run0 0 0 3 6 (60040287769984) true = box11133_14_gram9_right := by decide +kernel

private def box11133_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram9_left.bind (run row11133Orientation.signs 12 0x632032b4b3848493426360313260b3989364614360436031))).map Grid.toRows)
private def box11133_14_gram10_run0 : Option (Grid 12) := box11133_14_gram10_run0Rows.map Grid.ofRows
private theorem box11133_14_gram10_run0_eq : (box11133_14_gram9_left.bind (run row11133Orientation.signs 12 0x632032b4b3848493426360313260b3989364614360436031)) = box11133_14_gram10_run0 := by decide +kernel

private theorem box11133_14_gram10_run : box11133_14_gram9_left.bind (run row11133Orientation.signs 12 0x632032b4b3848493426360313260b3989364614360436031) = box11133_14_gram10_run0 :=
  box11133_14_gram10_run0_eq

def box11133_14_gram10 : Tree 12 := .close 12 0x632032b4b3848493426360313260b3989364614360436031
private theorem box11133_14_gram10_checked : box11133_14_gram10.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram9_left = true :=
  Tree.checkToFrom_close_eq box11133_14_gram10_run (by decide +kernel)

private def box11133_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram9_right.bind (run row11133Orientation.signs 6 0x903184933260936460436031))).map Grid.toRows)
private def box11133_14_gram11_run0 : Option (Grid 12) := box11133_14_gram11_run0Rows.map Grid.ofRows
private theorem box11133_14_gram11_run0_eq : (box11133_14_gram9_right.bind (run row11133Orientation.signs 6 0x903184933260936460436031)) = box11133_14_gram11_run0 := by decide +kernel

private theorem box11133_14_gram11_run : box11133_14_gram9_right.bind (run row11133Orientation.signs 6 0x903184933260936460436031) = box11133_14_gram11_run0 :=
  box11133_14_gram11_run0_eq

private def box11133_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram11_run0 0 0 3 4 (38377063079357) false).map Grid.toRows)
private def box11133_14_gram11_left : Option (Grid 12) := box11133_14_gram11_leftRows.map Grid.ofRows
private theorem box11133_14_gram11_left_eq : splitChild? row11133Orientation.signs box11133_14_gram11_run0 0 0 3 4 (38377063079357) false = box11133_14_gram11_left := by decide +kernel

private def box11133_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram11_run0 0 0 3 4 (38377063079357) true).map Grid.toRows)
private def box11133_14_gram11_right : Option (Grid 12) := box11133_14_gram11_rightRows.map Grid.ofRows
private theorem box11133_14_gram11_right_eq : splitChild? row11133Orientation.signs box11133_14_gram11_run0 0 0 3 4 (38377063079357) true = box11133_14_gram11_right := by decide +kernel

private def box11133_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram11_left.bind (run row11133Orientation.signs 5 0x632032b4b38484934263))).map Grid.toRows)
private def box11133_14_gram12_run0 : Option (Grid 12) := box11133_14_gram12_run0Rows.map Grid.ofRows
private theorem box11133_14_gram12_run0_eq : (box11133_14_gram11_left.bind (run row11133Orientation.signs 5 0x632032b4b38484934263)) = box11133_14_gram12_run0 := by decide +kernel

private theorem box11133_14_gram12_run : box11133_14_gram11_left.bind (run row11133Orientation.signs 5 0x632032b4b38484934263) = box11133_14_gram12_run0 :=
  box11133_14_gram12_run0_eq

def box11133_14_gram12 : Tree 12 := .close 5 0x632032b4b38484934263
private theorem box11133_14_gram12_checked : box11133_14_gram12.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram11_left = true :=
  Tree.checkToFrom_close_eq box11133_14_gram12_run (by decide +kernel)

private def box11133_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram11_right.bind (run row11133Orientation.signs 12 0xb483b34284903240b398b2a593644263a243904380434031))).map Grid.toRows)
private def box11133_14_gram13_run0 : Option (Grid 12) := box11133_14_gram13_run0Rows.map Grid.ofRows
private theorem box11133_14_gram13_run0_eq : (box11133_14_gram11_right.bind (run row11133Orientation.signs 12 0xb483b34284903240b398b2a593644263a243904380434031)) = box11133_14_gram13_run0 := by decide +kernel

private theorem box11133_14_gram13_run : box11133_14_gram11_right.bind (run row11133Orientation.signs 12 0xb483b34284903240b398b2a593644263a243904380434031) = box11133_14_gram13_run0 :=
  box11133_14_gram13_run0_eq

def box11133_14_gram13 : Tree 12 := .close 12 0xb483b34284903240b398b2a593644263a243904380434031
private theorem box11133_14_gram13_checked : box11133_14_gram13.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram11_right = true :=
  Tree.checkToFrom_close_eq box11133_14_gram13_run (by decide +kernel)

def box11133_14_gram11 : Tree 12 := .split 6 0x903184933260936460436031 3 4 (38377063079357) box11133_14_gram12 box11133_14_gram13
private theorem box11133_14_gram11_checked : box11133_14_gram11.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram9_right = true :=
  Tree.checkToFrom_split_eq box11133_14_gram11_run box11133_14_gram11_left_eq box11133_14_gram11_right_eq box11133_14_gram12_checked box11133_14_gram13_checked

def box11133_14_gram9 : Tree 12 := .split 5 0xb398b2a59364a2436143 3 6 (60040287769984) box11133_14_gram10 box11133_14_gram11
private theorem box11133_14_gram9_checked : box11133_14_gram9.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram8_left = true :=
  Tree.checkToFrom_split_eq box11133_14_gram9_run box11133_14_gram9_left_eq box11133_14_gram9_right_eq box11133_14_gram10_checked box11133_14_gram11_checked

private def box11133_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram8_right.bind (run row11133Orientation.signs 21 0x439884b0b0438043b0428490b243b04390438043b34284903240b398b2a593648493a243904390414031))).map Grid.toRows)
private def box11133_14_gram14_run0 : Option (Grid 12) := box11133_14_gram14_run0Rows.map Grid.ofRows
private theorem box11133_14_gram14_run0_eq : (box11133_14_gram8_right.bind (run row11133Orientation.signs 21 0x439884b0b0438043b0428490b243b04390438043b34284903240b398b2a593648493a243904390414031)) = box11133_14_gram14_run0 := by decide +kernel

private theorem box11133_14_gram14_run : box11133_14_gram8_right.bind (run row11133Orientation.signs 21 0x439884b0b0438043b0428490b243b04390438043b34284903240b398b2a593648493a243904390414031) = box11133_14_gram14_run0 :=
  box11133_14_gram14_run0_eq

def box11133_14_gram14 : Tree 12 := .close 21 0x439884b0b0438043b0428490b243b04390438043b34284903240b398b2a593648493a243904390414031
private theorem box11133_14_gram14_checked : box11133_14_gram14.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram8_right = true :=
  Tree.checkToFrom_close_eq box11133_14_gram14_run (by decide +kernel)

def box11133_14_gram8 : Tree 12 := .split 1 0x9364 3 4 (47975763900004) box11133_14_gram9 box11133_14_gram14
private theorem box11133_14_gram8_checked : box11133_14_gram8.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box11133_14_gram8_run box11133_14_gram8_left_eq box11133_14_gram8_right_eq box11133_14_gram9_checked box11133_14_gram14_checked

def box11133_14_gram4 : Tree 12 := .split 0 0x0 3 6 (49619645932893) box11133_14_gram5 box11133_14_gram8
private theorem box11133_14_gram4_checked : box11133_14_gram4.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram3_left = true :=
  Tree.checkToFrom_split_eq box11133_14_gram4_run box11133_14_gram4_left_eq box11133_14_gram4_right_eq box11133_14_gram5_checked box11133_14_gram8_checked

private def box11133_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram3_right.bind (run row11133Orientation.signs 3 0x3240a3424031))).map Grid.toRows)
private def box11133_14_gram15_run0 : Option (Grid 12) := box11133_14_gram15_run0Rows.map Grid.ofRows
private theorem box11133_14_gram15_run0_eq : (box11133_14_gram3_right.bind (run row11133Orientation.signs 3 0x3240a3424031)) = box11133_14_gram15_run0 := by decide +kernel

private theorem box11133_14_gram15_run : box11133_14_gram3_right.bind (run row11133Orientation.signs 3 0x3240a3424031) = box11133_14_gram15_run0 :=
  box11133_14_gram15_run0_eq

private def box11133_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram15_run0 0 0 3 6 (49619645932893) false).map Grid.toRows)
private def box11133_14_gram15_left : Option (Grid 12) := box11133_14_gram15_leftRows.map Grid.ofRows
private theorem box11133_14_gram15_left_eq : splitChild? row11133Orientation.signs box11133_14_gram15_run0 0 0 3 6 (49619645932893) false = box11133_14_gram15_left := by decide +kernel

private def box11133_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram15_run0 0 0 3 6 (49619645932893) true).map Grid.toRows)
private def box11133_14_gram15_right : Option (Grid 12) := box11133_14_gram15_rightRows.map Grid.ofRows
private theorem box11133_14_gram15_right_eq : splitChild? row11133Orientation.signs box11133_14_gram15_run0 0 0 3 6 (49619645932893) true = box11133_14_gram15_right := by decide +kernel

private def box11133_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram15_left.bind (run row11133Orientation.signs 6 0xa37674a2a632a673a2737263))).map Grid.toRows)
private def box11133_14_gram16_run0 : Option (Grid 12) := box11133_14_gram16_run0Rows.map Grid.ofRows
private theorem box11133_14_gram16_run0_eq : (box11133_14_gram15_left.bind (run row11133Orientation.signs 6 0xa37674a2a632a673a2737263)) = box11133_14_gram16_run0 := by decide +kernel

private theorem box11133_14_gram16_run : box11133_14_gram15_left.bind (run row11133Orientation.signs 6 0xa37674a2a632a673a2737263) = box11133_14_gram16_run0 :=
  box11133_14_gram16_run0_eq

private def box11133_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram16_run0 0 0 3 4 (86370567182594) false).map Grid.toRows)
private def box11133_14_gram16_left : Option (Grid 12) := box11133_14_gram16_leftRows.map Grid.ofRows
private theorem box11133_14_gram16_left_eq : splitChild? row11133Orientation.signs box11133_14_gram16_run0 0 0 3 4 (86370567182594) false = box11133_14_gram16_left := by decide +kernel

private def box11133_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram16_run0 0 0 3 4 (86370567182594) true).map Grid.toRows)
private def box11133_14_gram16_right : Option (Grid 12) := box11133_14_gram16_rightRows.map Grid.ofRows
private theorem box11133_14_gram16_right_eq : splitChild? row11133Orientation.signs box11133_14_gram16_run0 0 0 3 4 (86370567182594) true = box11133_14_gram16_right := by decide +kernel

private def box11133_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram16_left.bind (run row11133Orientation.signs 18 0xb084b483b0438043b0428490b398b2a5a2734263b0439043b3423240b2a5936490414031))).map Grid.toRows)
private def box11133_14_gram17_run0 : Option (Grid 12) := box11133_14_gram17_run0Rows.map Grid.ofRows
private theorem box11133_14_gram17_run0_eq : (box11133_14_gram16_left.bind (run row11133Orientation.signs 18 0xb084b483b0438043b0428490b398b2a5a2734263b0439043b3423240b2a5936490414031)) = box11133_14_gram17_run0 := by decide +kernel

private theorem box11133_14_gram17_run : box11133_14_gram16_left.bind (run row11133Orientation.signs 18 0xb084b483b0438043b0428490b398b2a5a2734263b0439043b3423240b2a5936490414031) = box11133_14_gram17_run0 :=
  box11133_14_gram17_run0_eq

def box11133_14_gram17 : Tree 12 := .close 18 0xb084b483b0438043b0428490b398b2a5a2734263b0439043b3423240b2a5936490414031
private theorem box11133_14_gram17_checked : box11133_14_gram17.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram16_left = true :=
  Tree.checkToFrom_close_eq box11133_14_gram17_run (by decide +kernel)

private def box11133_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram16_right.bind (run row11133Orientation.signs 32 0x312032bab398b9a7a376a2b5b2a5a9649764b754b2a3a6735463a253a3b274a2a342a6326532324053bab398b9a7a3765376a276b2a5a9649764b754a673a26372634263214374a2b342a6326532324053bab39854a75476a3765376a276b2a59364a67374637263a342a63240313240))).map Grid.toRows)
private def box11133_14_gram18_run0 : Option (Grid 12) := box11133_14_gram18_run0Rows.map Grid.ofRows
private theorem box11133_14_gram18_run0_eq : (box11133_14_gram16_right.bind (run row11133Orientation.signs 32 0x312032bab398b9a7a376a2b5b2a5a9649764b754b2a3a6735463a253a3b274a2a342a6326532324053bab398b9a7a3765376a276b2a5a9649764b754a673a26372634263214374a2b342a6326532324053bab39854a75476a3765376a276b2a59364a67374637263a342a63240313240)) = box11133_14_gram18_run0 := by decide +kernel

private def box11133_14_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram18_run0.bind (run row11133Orientation.signs 24 0x312032bab398b9a7a376a2b5b2a5a9649764b754b2a3a6735463a253a3b274a2a342a6326532324053bab398b9a7a376))).map Grid.toRows)
private def box11133_14_gram18_run32 : Option (Grid 12) := box11133_14_gram18_run32Rows.map Grid.ofRows
private theorem box11133_14_gram18_run32_eq : (box11133_14_gram18_run0.bind (run row11133Orientation.signs 24 0x312032bab398b9a7a376a2b5b2a5a9649764b754b2a3a6735463a253a3b274a2a342a6326532324053bab398b9a7a376)) = box11133_14_gram18_run32 := by decide +kernel

private theorem box11133_14_gram18_run : box11133_14_gram16_right.bind (run row11133Orientation.signs 56 0x312032bab398b9a7a376a2b5b2a5a9649764b754b2a3a6735463a253a3b274a2a342a6326532324053bab398b9a7a3765376a276b2a5a9649764b754a673a26372634263214374a2b342a6326532324053bab39854a75476a3765376a276b2a59364a67374637263a342a63240313240) = box11133_14_gram18_run32 :=
  run_from_eq row11133Orientation.signs 32 24 0x312032bab398b9a7a376a2b5b2a5a9649764b754b2a3a6735463a253a3b274a2a342a6326532324053bab398b9a7a3765376a276b2a5a9649764b754a673a26372634263214374a2b342a6326532324053bab39854a75476a3765376a276b2a59364a67374637263a342a63240313240 box11133_14_gram18_run0_eq (box11133_14_gram18_run32_eq)

def box11133_14_gram18 : Tree 12 := .close 56 0x312032bab398b9a7a376a2b5b2a5a9649764b754b2a3a6735463a253a3b274a2a342a6326532324053bab398b9a7a3765376a276b2a5a9649764b754a673a26372634263214374a2b342a6326532324053bab39854a75476a3765376a276b2a59364a67374637263a342a63240313240
private theorem box11133_14_gram18_checked : box11133_14_gram18.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram16_right = true :=
  Tree.checkToFrom_close_eq box11133_14_gram18_run (by decide +kernel)

def box11133_14_gram16 : Tree 12 := .split 6 0xa37674a2a632a673a2737263 3 4 (86370567182594) box11133_14_gram17 box11133_14_gram18
private theorem box11133_14_gram16_checked : box11133_14_gram16.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram15_left = true :=
  Tree.checkToFrom_split_eq box11133_14_gram16_run box11133_14_gram16_left_eq box11133_14_gram16_right_eq box11133_14_gram17_checked box11133_14_gram18_checked

private def box11133_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram15_right.bind (run row11133Orientation.signs 3 0xb2a59364a263))).map Grid.toRows)
private def box11133_14_gram19_run0 : Option (Grid 12) := box11133_14_gram19_run0Rows.map Grid.ofRows
private theorem box11133_14_gram19_run0_eq : (box11133_14_gram15_right.bind (run row11133Orientation.signs 3 0xb2a59364a263)) = box11133_14_gram19_run0 := by decide +kernel

private theorem box11133_14_gram19_run : box11133_14_gram15_right.bind (run row11133Orientation.signs 3 0xb2a59364a263) = box11133_14_gram19_run0 :=
  box11133_14_gram19_run0_eq

private def box11133_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram19_run0 0 0 3 4 (86370567182594) false).map Grid.toRows)
private def box11133_14_gram19_left : Option (Grid 12) := box11133_14_gram19_leftRows.map Grid.ofRows
private theorem box11133_14_gram19_left_eq : splitChild? row11133Orientation.signs box11133_14_gram19_run0 0 0 3 4 (86370567182594) false = box11133_14_gram19_left := by decide +kernel

private def box11133_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram19_run0 0 0 3 4 (86370567182594) true).map Grid.toRows)
private def box11133_14_gram19_right : Option (Grid 12) := box11133_14_gram19_rightRows.map Grid.ofRows
private theorem box11133_14_gram19_right_eq : splitChild? row11133Orientation.signs box11133_14_gram19_run0 0 0 3 4 (86370567182594) true = box11133_14_gram19_right := by decide +kernel

private def box11133_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram19_left.bind (run row11133Orientation.signs 23 0x8043a342849092644263804374a29062324092648493726342639243324093646143b0436043b342603240313240))).map Grid.toRows)
private def box11133_14_gram20_run0 : Option (Grid 12) := box11133_14_gram20_run0Rows.map Grid.ofRows
private theorem box11133_14_gram20_run0_eq : (box11133_14_gram19_left.bind (run row11133Orientation.signs 23 0x8043a342849092644263804374a29062324092648493726342639243324093646143b0436043b342603240313240)) = box11133_14_gram20_run0 := by decide +kernel

private theorem box11133_14_gram20_run : box11133_14_gram19_left.bind (run row11133Orientation.signs 23 0x8043a342849092644263804374a29062324092648493726342639243324093646143b0436043b342603240313240) = box11133_14_gram20_run0 :=
  box11133_14_gram20_run0_eq

private def box11133_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram20_run0 0 0 3 6 (60040287769984) false).map Grid.toRows)
private def box11133_14_gram20_left : Option (Grid 12) := box11133_14_gram20_leftRows.map Grid.ofRows
private theorem box11133_14_gram20_left_eq : splitChild? row11133Orientation.signs box11133_14_gram20_run0 0 0 3 6 (60040287769984) false = box11133_14_gram20_left := by decide +kernel

private def box11133_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram20_run0 0 0 3 6 (60040287769984) true).map Grid.toRows)
private def box11133_14_gram20_right : Option (Grid 12) := box11133_14_gram20_rightRows.map Grid.ofRows
private theorem box11133_14_gram20_right_eq : splitChild? row11133Orientation.signs box11133_14_gram20_run0 0 0 3 6 (60040287769984) true = box11133_14_gram20_right := by decide +kernel

private def box11133_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram20_left.bind (run row11133Orientation.signs 26 0x40b8b098b9a7a964b983b04390438043b742b342b042a6328490b398b2a5a674a274976493647463726342638043906260328490))).map Grid.toRows)
private def box11133_14_gram21_run0 : Option (Grid 12) := box11133_14_gram21_run0Rows.map Grid.ofRows
private theorem box11133_14_gram21_run0_eq : (box11133_14_gram20_left.bind (run row11133Orientation.signs 26 0x40b8b098b9a7a964b983b04390438043b742b342b042a6328490b398b2a5a674a274976493647463726342638043906260328490)) = box11133_14_gram21_run0 := by decide +kernel

private theorem box11133_14_gram21_run : box11133_14_gram20_left.bind (run row11133Orientation.signs 26 0x40b8b098b9a7a964b983b04390438043b742b342b042a6328490b398b2a5a674a274976493647463726342638043906260328490) = box11133_14_gram21_run0 :=
  box11133_14_gram21_run0_eq

def box11133_14_gram21 : Tree 12 := .close 26 0x40b8b098b9a7a964b983b04390438043b742b342b042a6328490b398b2a5a674a274976493647463726342638043906260328490
private theorem box11133_14_gram21_checked : box11133_14_gram21.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram20_left = true :=
  Tree.checkToFrom_close_eq box11133_14_gram21_run (by decide +kernel)

private def box11133_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram20_right.bind (run row11133Orientation.signs 31 0x84b0849040b8b098b9a7a964b983b043904380439062b742b342b042a63260318490b2a5976492647463a26372634263a643614380436043906260318490))).map Grid.toRows)
private def box11133_14_gram22_run0 : Option (Grid 12) := box11133_14_gram22_run0Rows.map Grid.ofRows
private theorem box11133_14_gram22_run0_eq : (box11133_14_gram20_right.bind (run row11133Orientation.signs 31 0x84b0849040b8b098b9a7a964b983b043904380439062b742b342b042a63260318490b2a5976492647463a26372634263a643614380436043906260318490)) = box11133_14_gram22_run0 := by decide +kernel

private theorem box11133_14_gram22_run : box11133_14_gram20_right.bind (run row11133Orientation.signs 31 0x84b0849040b8b098b9a7a964b983b043904380439062b742b342b042a63260318490b2a5976492647463a26372634263a643614380436043906260318490) = box11133_14_gram22_run0 :=
  box11133_14_gram22_run0_eq

def box11133_14_gram22 : Tree 12 := .close 31 0x84b0849040b8b098b9a7a964b983b043904380439062b742b342b042a63260318490b2a5976492647463a26372634263a643614380436043906260318490
private theorem box11133_14_gram22_checked : box11133_14_gram22.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram20_right = true :=
  Tree.checkToFrom_close_eq box11133_14_gram22_run (by decide +kernel)

def box11133_14_gram20 : Tree 12 := .split 23 0x8043a342849092644263804374a29062324092648493726342639243324093646143b0436043b342603240313240 3 6 (60040287769984) box11133_14_gram21 box11133_14_gram22
private theorem box11133_14_gram20_checked : box11133_14_gram20.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram19_left = true :=
  Tree.checkToFrom_split_eq box11133_14_gram20_run box11133_14_gram20_left_eq box11133_14_gram20_right_eq box11133_14_gram21_checked box11133_14_gram22_checked

private def box11133_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram19_right.bind (run row11133Orientation.signs 32 0xb2a4a2b3b2a3b4834263b2535362b3426532849053bab398b9a7a9648043936253629062b7426042a63265328490324053a7b2a59264a26372634263904374a253629062a342603132407430726342637063a643924361436043603240313240))).map Grid.toRows)
private def box11133_14_gram23_run0 : Option (Grid 12) := box11133_14_gram23_run0Rows.map Grid.ofRows
private theorem box11133_14_gram23_run0_eq : (box11133_14_gram19_right.bind (run row11133Orientation.signs 32 0xb2a4a2b3b2a3b4834263b2535362b3426532849053bab398b9a7a9648043936253629062b7426042a63265328490324053a7b2a59264a26372634263904374a253629062a342603132407430726342637063a643924361436043603240313240)) = box11133_14_gram23_run0 := by decide +kernel

private def box11133_14_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram23_run0.bind (run row11133Orientation.signs 16 0xb2a4a2b3b2a3b4834263b2535362b3426532849053bab398b9a7a96480439362))).map Grid.toRows)
private def box11133_14_gram23_run32 : Option (Grid 12) := box11133_14_gram23_run32Rows.map Grid.ofRows
private theorem box11133_14_gram23_run32_eq : (box11133_14_gram23_run0.bind (run row11133Orientation.signs 16 0xb2a4a2b3b2a3b4834263b2535362b3426532849053bab398b9a7a96480439362)) = box11133_14_gram23_run32 := by decide +kernel

private theorem box11133_14_gram23_run : box11133_14_gram19_right.bind (run row11133Orientation.signs 48 0xb2a4a2b3b2a3b4834263b2535362b3426532849053bab398b9a7a9648043936253629062b7426042a63265328490324053a7b2a59264a26372634263904374a253629062a342603132407430726342637063a643924361436043603240313240) = box11133_14_gram23_run32 :=
  run_from_eq row11133Orientation.signs 32 16 0xb2a4a2b3b2a3b4834263b2535362b3426532849053bab398b9a7a9648043936253629062b7426042a63265328490324053a7b2a59264a26372634263904374a253629062a342603132407430726342637063a643924361436043603240313240 box11133_14_gram23_run0_eq (box11133_14_gram23_run32_eq)

def box11133_14_gram23 : Tree 12 := .close 48 0xb2a4a2b3b2a3b4834263b2535362b3426532849053bab398b9a7a9648043936253629062b7426042a63265328490324053a7b2a59264a26372634263904374a253629062a342603132407430726342637063a643924361436043603240313240
private theorem box11133_14_gram23_checked : box11133_14_gram23.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram19_right = true :=
  Tree.checkToFrom_close_eq box11133_14_gram23_run (by decide +kernel)

def box11133_14_gram19 : Tree 12 := .split 3 0xb2a59364a263 3 4 (86370567182594) box11133_14_gram20 box11133_14_gram23
private theorem box11133_14_gram19_checked : box11133_14_gram19.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram15_right = true :=
  Tree.checkToFrom_split_eq box11133_14_gram19_run box11133_14_gram19_left_eq box11133_14_gram19_right_eq box11133_14_gram20_checked box11133_14_gram23_checked

def box11133_14_gram15 : Tree 12 := .split 3 0x3240a3424031 3 6 (49619645932893) box11133_14_gram16 box11133_14_gram19
private theorem box11133_14_gram15_checked : box11133_14_gram15.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box11133_14_gram15_run box11133_14_gram15_left_eq box11133_14_gram15_right_eq box11133_14_gram16_checked box11133_14_gram19_checked

def box11133_14_gram3 : Tree 12 := .split 0 0x0 3 4 (67173165541299) box11133_14_gram4 box11133_14_gram15
theorem box11133_14_gram3_checked : box11133_14_gram3.checkToFrom row11133Orientation.signs (fun _ => false) box11133_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box11133_14_gram3_run box11133_14_gram3_left_eq box11133_14_gram3_right_eq box11133_14_gram4_checked box11133_14_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
