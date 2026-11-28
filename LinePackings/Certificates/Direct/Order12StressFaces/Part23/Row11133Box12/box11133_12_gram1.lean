module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Box12.Bounds

/-! # Gram checks for row 11133 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11133_12_gram1_run : box11133_12_gram0_left.bind (run row11133Orientation.signs 0 0x0) = box11133_12_gram0_left :=
  run_from_zero row11133Orientation.signs 0 box11133_12_gram0_left

private def box11133_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_12_gram0_left 0 0 3 4 (104622441789191) false).map Grid.toRows)
private def box11133_12_gram1_left : Option (Grid 12) := box11133_12_gram1_leftRows.map Grid.ofRows
private theorem box11133_12_gram1_left_eq : splitChild? row11133Orientation.signs box11133_12_gram0_left 0 0 3 4 (104622441789191) false = box11133_12_gram1_left := by decide +kernel

private def box11133_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_12_gram0_left 0 0 3 4 (104622441789191) true).map Grid.toRows)
private def box11133_12_gram1_right : Option (Grid 12) := box11133_12_gram1_rightRows.map Grid.ofRows
private theorem box11133_12_gram1_right_eq : splitChild? row11133Orientation.signs box11133_12_gram0_left 0 0 3 4 (104622441789191) true = box11133_12_gram1_right := by decide +kernel

private def box11133_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_12_gram1_left.bind (run row11133Orientation.signs 1 0x3210))).map Grid.toRows)
private def box11133_12_gram2_run0 : Option (Grid 12) := box11133_12_gram2_run0Rows.map Grid.ofRows
private theorem box11133_12_gram2_run0_eq : (box11133_12_gram1_left.bind (run row11133Orientation.signs 1 0x3210)) = box11133_12_gram2_run0 := by decide +kernel

private theorem box11133_12_gram2_run : box11133_12_gram1_left.bind (run row11133Orientation.signs 1 0x3210) = box11133_12_gram2_run0 :=
  box11133_12_gram2_run0_eq

private def box11133_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_12_gram2_run0 0 0 3 6 (69658973181235) false).map Grid.toRows)
private def box11133_12_gram2_left : Option (Grid 12) := box11133_12_gram2_leftRows.map Grid.ofRows
private theorem box11133_12_gram2_left_eq : splitChild? row11133Orientation.signs box11133_12_gram2_run0 0 0 3 6 (69658973181235) false = box11133_12_gram2_left := by decide +kernel

private def box11133_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_12_gram2_run0 0 0 3 6 (69658973181235) true).map Grid.toRows)
private def box11133_12_gram2_right : Option (Grid 12) := box11133_12_gram2_rightRows.map Grid.ofRows
private theorem box11133_12_gram2_right_eq : splitChild? row11133Orientation.signs box11133_12_gram2_run0 0 0 3 6 (69658973181235) true = box11133_12_gram2_right := by decide +kernel

private theorem box11133_12_gram3_run : box11133_12_gram2_left.bind (run row11133Orientation.signs 0 0x0) = box11133_12_gram2_left :=
  run_from_zero row11133Orientation.signs 0 box11133_12_gram2_left

private def box11133_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_12_gram2_left 0 0 3 4 (65605301636824) false).map Grid.toRows)
private def box11133_12_gram3_left : Option (Grid 12) := box11133_12_gram3_leftRows.map Grid.ofRows
private theorem box11133_12_gram3_left_eq : splitChild? row11133Orientation.signs box11133_12_gram2_left 0 0 3 4 (65605301636824) false = box11133_12_gram3_left := by decide +kernel

private def box11133_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_12_gram2_left 0 0 3 4 (65605301636824) true).map Grid.toRows)
private def box11133_12_gram3_right : Option (Grid 12) := box11133_12_gram3_rightRows.map Grid.ofRows
private theorem box11133_12_gram3_right_eq : splitChild? row11133Orientation.signs box11133_12_gram2_left 0 0 3 4 (65605301636824) true = box11133_12_gram3_right := by decide +kernel

private theorem box11133_12_gram4_run : box11133_12_gram3_left.bind (run row11133Orientation.signs 0 0x0) = box11133_12_gram3_left :=
  run_from_zero row11133Orientation.signs 0 box11133_12_gram3_left

private def box11133_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_12_gram3_left 0 0 3 6 (48123567332846) false).map Grid.toRows)
private def box11133_12_gram4_left : Option (Grid 12) := box11133_12_gram4_leftRows.map Grid.ofRows
private theorem box11133_12_gram4_left_eq : splitChild? row11133Orientation.signs box11133_12_gram3_left 0 0 3 6 (48123567332846) false = box11133_12_gram4_left := by decide +kernel

private def box11133_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_12_gram3_left 0 0 3 6 (48123567332846) true).map Grid.toRows)
private def box11133_12_gram4_right : Option (Grid 12) := box11133_12_gram4_rightRows.map Grid.ofRows
private theorem box11133_12_gram4_right_eq : splitChild? row11133Orientation.signs box11133_12_gram3_left 0 0 3 6 (48123567332846) true = box11133_12_gram4_right := by decide +kernel

private def box11133_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_12_gram4_left.bind (run row11133Orientation.signs 9 0xb2a53260a297726360323260603232606031))).map Grid.toRows)
private def box11133_12_gram5_run0 : Option (Grid 12) := box11133_12_gram5_run0Rows.map Grid.ofRows
private theorem box11133_12_gram5_run0_eq : (box11133_12_gram4_left.bind (run row11133Orientation.signs 9 0xb2a53260a297726360323260603232606031)) = box11133_12_gram5_run0 := by decide +kernel

private theorem box11133_12_gram5_run : box11133_12_gram4_left.bind (run row11133Orientation.signs 9 0xb2a53260a297726360323260603232606031) = box11133_12_gram5_run0 :=
  box11133_12_gram5_run0_eq

private def box11133_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_12_gram5_run0 0 0 3 4 (46096731560641) false).map Grid.toRows)
private def box11133_12_gram5_left : Option (Grid 12) := box11133_12_gram5_leftRows.map Grid.ofRows
private theorem box11133_12_gram5_left_eq : splitChild? row11133Orientation.signs box11133_12_gram5_run0 0 0 3 4 (46096731560641) false = box11133_12_gram5_left := by decide +kernel

private def box11133_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_12_gram5_run0 0 0 3 4 (46096731560641) true).map Grid.toRows)
private def box11133_12_gram5_right : Option (Grid 12) := box11133_12_gram5_rightRows.map Grid.ofRows
private theorem box11133_12_gram5_right_eq : splitChild? row11133Orientation.signs box11133_12_gram5_run0 0 0 3 4 (46096731560641) true = box11133_12_gram5_right := by decide +kernel

private def box11133_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_12_gram5_left.bind (run row11133Orientation.signs 7 0x632032b4b38484939341b3989364))).map Grid.toRows)
private def box11133_12_gram6_run0 : Option (Grid 12) := box11133_12_gram6_run0Rows.map Grid.ofRows
private theorem box11133_12_gram6_run0_eq : (box11133_12_gram5_left.bind (run row11133Orientation.signs 7 0x632032b4b38484939341b3989364)) = box11133_12_gram6_run0 := by decide +kernel

private theorem box11133_12_gram6_run : box11133_12_gram5_left.bind (run row11133Orientation.signs 7 0x632032b4b38484939341b3989364) = box11133_12_gram6_run0 :=
  box11133_12_gram6_run0_eq

def box11133_12_gram6 : Tree 12 := .close 7 0x632032b4b38484939341b3989364
private theorem box11133_12_gram6_checked : box11133_12_gram6.checkToFrom row11133Orientation.signs (fun _ => false) box11133_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box11133_12_gram6_run (by decide +kernel)

private def box11133_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_12_gram5_right.bind (run row11133Orientation.signs 8 0xb398b943b3423240b398936442634031))).map Grid.toRows)
private def box11133_12_gram7_run0 : Option (Grid 12) := box11133_12_gram7_run0Rows.map Grid.ofRows
private theorem box11133_12_gram7_run0_eq : (box11133_12_gram5_right.bind (run row11133Orientation.signs 8 0xb398b943b3423240b398936442634031)) = box11133_12_gram7_run0 := by decide +kernel

private theorem box11133_12_gram7_run : box11133_12_gram5_right.bind (run row11133Orientation.signs 8 0xb398b943b3423240b398936442634031) = box11133_12_gram7_run0 :=
  box11133_12_gram7_run0_eq

def box11133_12_gram7 : Tree 12 := .close 8 0xb398b943b3423240b398936442634031
private theorem box11133_12_gram7_checked : box11133_12_gram7.checkToFrom row11133Orientation.signs (fun _ => false) box11133_12_gram5_right = true :=
  Tree.checkToFrom_close_eq box11133_12_gram7_run (by decide +kernel)

def box11133_12_gram5 : Tree 12 := .split 9 0xb2a53260a297726360323260603232606031 3 4 (46096731560641) box11133_12_gram6 box11133_12_gram7
private theorem box11133_12_gram5_checked : box11133_12_gram5.checkToFrom row11133Orientation.signs (fun _ => false) box11133_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box11133_12_gram5_run box11133_12_gram5_left_eq box11133_12_gram5_right_eq box11133_12_gram6_checked box11133_12_gram7_checked

private theorem box11133_12_gram8_run : box11133_12_gram4_right.bind (run row11133Orientation.signs 0 0x0) = box11133_12_gram4_right :=
  run_from_zero row11133Orientation.signs 0 box11133_12_gram4_right

private def box11133_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_12_gram4_right 0 0 3 4 (46096731560641) false).map Grid.toRows)
private def box11133_12_gram8_left : Option (Grid 12) := box11133_12_gram8_leftRows.map Grid.ofRows
private theorem box11133_12_gram8_left_eq : splitChild? row11133Orientation.signs box11133_12_gram4_right 0 0 3 4 (46096731560641) false = box11133_12_gram8_left := by decide +kernel

private def box11133_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_12_gram4_right 0 0 3 4 (46096731560641) true).map Grid.toRows)
private def box11133_12_gram8_right : Option (Grid 12) := box11133_12_gram8_rightRows.map Grid.ofRows
private theorem box11133_12_gram8_right_eq : splitChild? row11133Orientation.signs box11133_12_gram4_right 0 0 3 4 (46096731560641) true = box11133_12_gram8_right := by decide +kernel

private def box11133_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_12_gram8_left.bind (run row11133Orientation.signs 3 0xb39893646143))).map Grid.toRows)
private def box11133_12_gram9_run0 : Option (Grid 12) := box11133_12_gram9_run0Rows.map Grid.ofRows
private theorem box11133_12_gram9_run0_eq : (box11133_12_gram8_left.bind (run row11133Orientation.signs 3 0xb39893646143)) = box11133_12_gram9_run0 := by decide +kernel

private theorem box11133_12_gram9_run : box11133_12_gram8_left.bind (run row11133Orientation.signs 3 0xb39893646143) = box11133_12_gram9_run0 :=
  box11133_12_gram9_run0_eq

private def box11133_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_12_gram9_run0 0 0 3 6 (58891270257040) false).map Grid.toRows)
private def box11133_12_gram9_left : Option (Grid 12) := box11133_12_gram9_leftRows.map Grid.ofRows
private theorem box11133_12_gram9_left_eq : splitChild? row11133Orientation.signs box11133_12_gram9_run0 0 0 3 6 (58891270257040) false = box11133_12_gram9_left := by decide +kernel

private def box11133_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_12_gram9_run0 0 0 3 6 (58891270257040) true).map Grid.toRows)
private def box11133_12_gram9_right : Option (Grid 12) := box11133_12_gram9_rightRows.map Grid.ofRows
private theorem box11133_12_gram9_right_eq : splitChild? row11133Orientation.signs box11133_12_gram9_run0 0 0 3 6 (58891270257040) true = box11133_12_gram9_right := by decide +kernel

private def box11133_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_12_gram9_left.bind (run row11133Orientation.signs 6 0x632032b4b384849360319364))).map Grid.toRows)
private def box11133_12_gram10_run0 : Option (Grid 12) := box11133_12_gram10_run0Rows.map Grid.ofRows
private theorem box11133_12_gram10_run0_eq : (box11133_12_gram9_left.bind (run row11133Orientation.signs 6 0x632032b4b384849360319364)) = box11133_12_gram10_run0 := by decide +kernel

private theorem box11133_12_gram10_run : box11133_12_gram9_left.bind (run row11133Orientation.signs 6 0x632032b4b384849360319364) = box11133_12_gram10_run0 :=
  box11133_12_gram10_run0_eq

def box11133_12_gram10 : Tree 12 := .close 6 0x632032b4b384849360319364
private theorem box11133_12_gram10_checked : box11133_12_gram10.checkToFrom row11133Orientation.signs (fun _ => false) box11133_12_gram9_left = true :=
  Tree.checkToFrom_close_eq box11133_12_gram10_run (by decide +kernel)

private def box11133_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_12_gram9_right.bind (run row11133Orientation.signs 8 0x632032b4b38484934263326093646031))).map Grid.toRows)
private def box11133_12_gram11_run0 : Option (Grid 12) := box11133_12_gram11_run0Rows.map Grid.ofRows
private theorem box11133_12_gram11_run0_eq : (box11133_12_gram9_right.bind (run row11133Orientation.signs 8 0x632032b4b38484934263326093646031)) = box11133_12_gram11_run0 := by decide +kernel

private theorem box11133_12_gram11_run : box11133_12_gram9_right.bind (run row11133Orientation.signs 8 0x632032b4b38484934263326093646031) = box11133_12_gram11_run0 :=
  box11133_12_gram11_run0_eq

def box11133_12_gram11 : Tree 12 := .close 8 0x632032b4b38484934263326093646031
private theorem box11133_12_gram11_checked : box11133_12_gram11.checkToFrom row11133Orientation.signs (fun _ => false) box11133_12_gram9_right = true :=
  Tree.checkToFrom_close_eq box11133_12_gram11_run (by decide +kernel)

def box11133_12_gram9 : Tree 12 := .split 3 0xb39893646143 3 6 (58891270257040) box11133_12_gram10 box11133_12_gram11
private theorem box11133_12_gram9_checked : box11133_12_gram9.checkToFrom row11133Orientation.signs (fun _ => false) box11133_12_gram8_left = true :=
  Tree.checkToFrom_split_eq box11133_12_gram9_run box11133_12_gram9_left_eq box11133_12_gram9_right_eq box11133_12_gram10_checked box11133_12_gram11_checked

private def box11133_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_12_gram8_right.bind (run row11133Orientation.signs 19 0x32bab398a2b5b2a5b243a342b940b398a2b5b943b243b0439043b3423240b398936490414031))).map Grid.toRows)
private def box11133_12_gram12_run0 : Option (Grid 12) := box11133_12_gram12_run0Rows.map Grid.ofRows
private theorem box11133_12_gram12_run0_eq : (box11133_12_gram8_right.bind (run row11133Orientation.signs 19 0x32bab398a2b5b2a5b243a342b940b398a2b5b943b243b0439043b3423240b398936490414031)) = box11133_12_gram12_run0 := by decide +kernel

private theorem box11133_12_gram12_run : box11133_12_gram8_right.bind (run row11133Orientation.signs 19 0x32bab398a2b5b2a5b243a342b940b398a2b5b943b243b0439043b3423240b398936490414031) = box11133_12_gram12_run0 :=
  box11133_12_gram12_run0_eq

def box11133_12_gram12 : Tree 12 := .close 19 0x32bab398a2b5b2a5b243a342b940b398a2b5b943b243b0439043b3423240b398936490414031
private theorem box11133_12_gram12_checked : box11133_12_gram12.checkToFrom row11133Orientation.signs (fun _ => false) box11133_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box11133_12_gram12_run (by decide +kernel)

def box11133_12_gram8 : Tree 12 := .split 0 0x0 3 4 (46096731560641) box11133_12_gram9 box11133_12_gram12
private theorem box11133_12_gram8_checked : box11133_12_gram8.checkToFrom row11133Orientation.signs (fun _ => false) box11133_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box11133_12_gram8_run box11133_12_gram8_left_eq box11133_12_gram8_right_eq box11133_12_gram9_checked box11133_12_gram12_checked

def box11133_12_gram4 : Tree 12 := .split 0 0x0 3 6 (48123567332846) box11133_12_gram5 box11133_12_gram8
private theorem box11133_12_gram4_checked : box11133_12_gram4.checkToFrom row11133Orientation.signs (fun _ => false) box11133_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box11133_12_gram4_run box11133_12_gram4_left_eq box11133_12_gram4_right_eq box11133_12_gram5_checked box11133_12_gram8_checked

private def box11133_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_12_gram3_right.bind (run row11133Orientation.signs 3 0x3240a3424031))).map Grid.toRows)
private def box11133_12_gram13_run0 : Option (Grid 12) := box11133_12_gram13_run0Rows.map Grid.ofRows
private theorem box11133_12_gram13_run0_eq : (box11133_12_gram3_right.bind (run row11133Orientation.signs 3 0x3240a3424031)) = box11133_12_gram13_run0 := by decide +kernel

private theorem box11133_12_gram13_run : box11133_12_gram3_right.bind (run row11133Orientation.signs 3 0x3240a3424031) = box11133_12_gram13_run0 :=
  box11133_12_gram13_run0_eq

private def box11133_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_12_gram13_run0 0 0 3 6 (48123567332846) false).map Grid.toRows)
private def box11133_12_gram13_left : Option (Grid 12) := box11133_12_gram13_leftRows.map Grid.ofRows
private theorem box11133_12_gram13_left_eq : splitChild? row11133Orientation.signs box11133_12_gram13_run0 0 0 3 6 (48123567332846) false = box11133_12_gram13_left := by decide +kernel

private def box11133_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_12_gram13_run0 0 0 3 6 (48123567332846) true).map Grid.toRows)
private def box11133_12_gram13_right : Option (Grid 12) := box11133_12_gram13_rightRows.map Grid.ofRows
private theorem box11133_12_gram13_right_eq : splitChild? row11133Orientation.signs box11133_12_gram13_run0 0 0 3 6 (48123567332846) true = box11133_12_gram13_right := by decide +kernel

private theorem box11133_12_gram14_run : box11133_12_gram13_left.bind (run row11133Orientation.signs 0 0x0) = box11133_12_gram13_left :=
  run_from_zero row11133Orientation.signs 0 box11133_12_gram13_left

private def box11133_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_12_gram13_left 0 0 3 4 (85113871713007) false).map Grid.toRows)
private def box11133_12_gram14_left : Option (Grid 12) := box11133_12_gram14_leftRows.map Grid.ofRows
private theorem box11133_12_gram14_left_eq : splitChild? row11133Orientation.signs box11133_12_gram13_left 0 0 3 4 (85113871713007) false = box11133_12_gram14_left := by decide +kernel

private def box11133_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_12_gram13_left 0 0 3 4 (85113871713007) true).map Grid.toRows)
private def box11133_12_gram14_right : Option (Grid 12) := box11133_12_gram14_rightRows.map Grid.ofRows
private theorem box11133_12_gram14_right_eq : splitChild? row11133Orientation.signs box11133_12_gram13_left 0 0 3 4 (85113871713007) true = box11133_12_gram14_right := by decide +kernel

private def box11133_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_12_gram14_left.bind (run row11133Orientation.signs 14 0x43b993b8b398b983b943b3423240b398b2a59364a273726342634031))).map Grid.toRows)
private def box11133_12_gram15_run0 : Option (Grid 12) := box11133_12_gram15_run0Rows.map Grid.ofRows
private theorem box11133_12_gram15_run0_eq : (box11133_12_gram14_left.bind (run row11133Orientation.signs 14 0x43b993b8b398b983b943b3423240b398b2a59364a273726342634031)) = box11133_12_gram15_run0 := by decide +kernel

private theorem box11133_12_gram15_run : box11133_12_gram14_left.bind (run row11133Orientation.signs 14 0x43b993b8b398b983b943b3423240b398b2a59364a273726342634031) = box11133_12_gram15_run0 :=
  box11133_12_gram15_run0_eq

def box11133_12_gram15 : Tree 12 := .close 14 0x43b993b8b398b983b943b3423240b398b2a59364a273726342634031
private theorem box11133_12_gram15_checked : box11133_12_gram15.checkToFrom row11133Orientation.signs (fun _ => false) box11133_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box11133_12_gram15_run (by decide +kernel)

private def box11133_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_12_gram14_right.bind (run row11133Orientation.signs 22 0xb084b0428490b04380439062b342b0426032b2a58493a2737263b243924390433240b3989364604390414031))).map Grid.toRows)
private def box11133_12_gram16_run0 : Option (Grid 12) := box11133_12_gram16_run0Rows.map Grid.ofRows
private theorem box11133_12_gram16_run0_eq : (box11133_12_gram14_right.bind (run row11133Orientation.signs 22 0xb084b0428490b04380439062b342b0426032b2a58493a2737263b243924390433240b3989364604390414031)) = box11133_12_gram16_run0 := by decide +kernel

private theorem box11133_12_gram16_run : box11133_12_gram14_right.bind (run row11133Orientation.signs 22 0xb084b0428490b04380439062b342b0426032b2a58493a2737263b243924390433240b3989364604390414031) = box11133_12_gram16_run0 :=
  box11133_12_gram16_run0_eq

def box11133_12_gram16 : Tree 12 := .close 22 0xb084b0428490b04380439062b342b0426032b2a58493a2737263b243924390433240b3989364604390414031
private theorem box11133_12_gram16_checked : box11133_12_gram16.checkToFrom row11133Orientation.signs (fun _ => false) box11133_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box11133_12_gram16_run (by decide +kernel)

def box11133_12_gram14 : Tree 12 := .split 0 0x0 3 4 (85113871713007) box11133_12_gram15 box11133_12_gram16
private theorem box11133_12_gram14_checked : box11133_12_gram14.checkToFrom row11133Orientation.signs (fun _ => false) box11133_12_gram13_left = true :=
  Tree.checkToFrom_split_eq box11133_12_gram14_run box11133_12_gram14_left_eq box11133_12_gram14_right_eq box11133_12_gram15_checked box11133_12_gram16_checked

private def box11133_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_12_gram13_right.bind (run row11133Orientation.signs 2 0x74a27263))).map Grid.toRows)
private def box11133_12_gram17_run0 : Option (Grid 12) := box11133_12_gram17_run0Rows.map Grid.ofRows
private theorem box11133_12_gram17_run0_eq : (box11133_12_gram13_right.bind (run row11133Orientation.signs 2 0x74a27263)) = box11133_12_gram17_run0 := by decide +kernel

private theorem box11133_12_gram17_run : box11133_12_gram13_right.bind (run row11133Orientation.signs 2 0x74a27263) = box11133_12_gram17_run0 :=
  box11133_12_gram17_run0_eq

private def box11133_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_12_gram17_run0 0 0 3 4 (85113871713007) false).map Grid.toRows)
private def box11133_12_gram17_left : Option (Grid 12) := box11133_12_gram17_leftRows.map Grid.ofRows
private theorem box11133_12_gram17_left_eq : splitChild? row11133Orientation.signs box11133_12_gram17_run0 0 0 3 4 (85113871713007) false = box11133_12_gram17_left := by decide +kernel

private def box11133_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_12_gram17_run0 0 0 3 4 (85113871713007) true).map Grid.toRows)
private def box11133_12_gram17_right : Option (Grid 12) := box11133_12_gram17_rightRows.map Grid.ofRows
private theorem box11133_12_gram17_right_eq : splitChild? row11133Orientation.signs box11133_12_gram17_run0 0 0 3 4 (85113871713007) true = box11133_12_gram17_right := by decide +kernel

private def box11133_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_12_gram17_left.bind (run row11133Orientation.signs 32 0xa098a8b5a08580b4a054b043a04384905480a8408540b34085baa3b850b8a8b5b084b483a0438043b342b042504284905480a840854085baa3b8a8b5b2a5a243a0438043b3428490a840854085baa3b8a8b5b2a55463a243a0438043536265328490a8408540324085baa3b853a780438490a840804390628490926454634263804353629062b342a342a0425042653260328490324053a7b2a592644263a243804353629062a342653260328490324053a792644263924390435362906250623240b3989364426365439243b043a04360435362b34240313240))).map Grid.toRows)
private def box11133_12_gram18_run0 : Option (Grid 12) := box11133_12_gram18_run0Rows.map Grid.ofRows
private theorem box11133_12_gram18_run0_eq : (box11133_12_gram17_left.bind (run row11133Orientation.signs 32 0xa098a8b5a08580b4a054b043a04384905480a8408540b34085baa3b850b8a8b5b084b483a0438043b342b042504284905480a840854085baa3b8a8b5b2a5a243a0438043b3428490a840854085baa3b8a8b5b2a55463a243a0438043536265328490a8408540324085baa3b853a780438490a840804390628490926454634263804353629062b342a342a0425042653260328490324053a7b2a592644263a243804353629062a342653260328490324053a792644263924390435362906250623240b3989364426365439243b043a04360435362b34240313240)) = box11133_12_gram18_run0 := by decide +kernel

private def box11133_12_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_12_gram18_run0.bind (run row11133Orientation.signs 32 0xa098a8b5a08580b4a054b043a04384905480a8408540b34085baa3b850b8a8b5b084b483a0438043b342b042504284905480a840854085baa3b8a8b5b2a5a243a0438043b3428490a840854085baa3b8a8b5b2a55463a243a0438043536265328490a8408540324085baa3b853a780438490a840804390628490926454634263804353629062b342a342a0425042653260328490324053a7b2a5))).map Grid.toRows)
private def box11133_12_gram18_run32 : Option (Grid 12) := box11133_12_gram18_run32Rows.map Grid.ofRows
private theorem box11133_12_gram18_run32_eq : (box11133_12_gram18_run0.bind (run row11133Orientation.signs 32 0xa098a8b5a08580b4a054b043a04384905480a8408540b34085baa3b850b8a8b5b084b483a0438043b342b042504284905480a840854085baa3b8a8b5b2a5a243a0438043b3428490a840854085baa3b8a8b5b2a55463a243a0438043536265328490a8408540324085baa3b853a780438490a840804390628490926454634263804353629062b342a342a0425042653260328490324053a7b2a5)) = box11133_12_gram18_run32 := by decide +kernel

private def box11133_12_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_12_gram18_run32.bind (run row11133Orientation.signs 32 0xa098a8b5a08580b4a054b043a04384905480a8408540b34085baa3b850b8a8b5b084b483a0438043b342b042504284905480a840854085baa3b8a8b5b2a5a243a0438043b3428490a840854085baa3b8a8b5b2a55463a243a043))).map Grid.toRows)
private def box11133_12_gram18_run64 : Option (Grid 12) := box11133_12_gram18_run64Rows.map Grid.ofRows
private theorem box11133_12_gram18_run64_eq : (box11133_12_gram18_run32.bind (run row11133Orientation.signs 32 0xa098a8b5a08580b4a054b043a04384905480a8408540b34085baa3b850b8a8b5b084b483a0438043b342b042504284905480a840854085baa3b8a8b5b2a5a243a0438043b3428490a840854085baa3b8a8b5b2a55463a243a043)) = box11133_12_gram18_run64 := by decide +kernel

private def box11133_12_gram18_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_12_gram18_run64.bind (run row11133Orientation.signs 13 0xa098a8b5a08580b4a054b043a04384905480a8408540b34085ba))).map Grid.toRows)
private def box11133_12_gram18_run96 : Option (Grid 12) := box11133_12_gram18_run96Rows.map Grid.ofRows
private theorem box11133_12_gram18_run96_eq : (box11133_12_gram18_run64.bind (run row11133Orientation.signs 13 0xa098a8b5a08580b4a054b043a04384905480a8408540b34085ba)) = box11133_12_gram18_run96 := by decide +kernel

private theorem box11133_12_gram18_run : box11133_12_gram17_left.bind (run row11133Orientation.signs 109 0xa098a8b5a08580b4a054b043a04384905480a8408540b34085baa3b850b8a8b5b084b483a0438043b342b042504284905480a840854085baa3b8a8b5b2a5a243a0438043b3428490a840854085baa3b8a8b5b2a55463a243a0438043536265328490a8408540324085baa3b853a780438490a840804390628490926454634263804353629062b342a342a0425042653260328490324053a7b2a592644263a243804353629062a342653260328490324053a792644263924390435362906250623240b3989364426365439243b043a04360435362b34240313240) = box11133_12_gram18_run96 :=
  run_from_eq row11133Orientation.signs 32 77 0xa098a8b5a08580b4a054b043a04384905480a8408540b34085baa3b850b8a8b5b084b483a0438043b342b042504284905480a840854085baa3b8a8b5b2a5a243a0438043b3428490a840854085baa3b8a8b5b2a55463a243a0438043536265328490a8408540324085baa3b853a780438490a840804390628490926454634263804353629062b342a342a0425042653260328490324053a7b2a592644263a243804353629062a342653260328490324053a792644263924390435362906250623240b3989364426365439243b043a04360435362b34240313240 box11133_12_gram18_run0_eq (run_from_eq row11133Orientation.signs 32 45 0xa098a8b5a08580b4a054b043a04384905480a8408540b34085baa3b850b8a8b5b084b483a0438043b342b042504284905480a840854085baa3b8a8b5b2a5a243a0438043b3428490a840854085baa3b8a8b5b2a55463a243a0438043536265328490a8408540324085baa3b853a780438490a840804390628490926454634263804353629062b342a342a0425042653260328490324053a7b2a5 box11133_12_gram18_run32_eq (run_from_eq row11133Orientation.signs 32 13 0xa098a8b5a08580b4a054b043a04384905480a8408540b34085baa3b850b8a8b5b084b483a0438043b342b042504284905480a840854085baa3b8a8b5b2a5a243a0438043b3428490a840854085baa3b8a8b5b2a55463a243a043 box11133_12_gram18_run64_eq (box11133_12_gram18_run96_eq)))

def box11133_12_gram18 : Tree 12 := .close 109 0xa098a8b5a08580b4a054b043a04384905480a8408540b34085baa3b850b8a8b5b084b483a0438043b342b042504284905480a840854085baa3b8a8b5b2a5a243a0438043b3428490a840854085baa3b8a8b5b2a55463a243a0438043536265328490a8408540324085baa3b853a780438490a840804390628490926454634263804353629062b342a342a0425042653260328490324053a7b2a592644263a243804353629062a342653260328490324053a792644263924390435362906250623240b3989364426365439243b043a04360435362b34240313240
private theorem box11133_12_gram18_checked : box11133_12_gram18.checkToFrom row11133Orientation.signs (fun _ => false) box11133_12_gram17_left = true :=
  Tree.checkToFrom_close_eq box11133_12_gram18_run (by decide +kernel)

private def box11133_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_12_gram17_right.bind (run row11133Orientation.signs 32 0xba53a3b25362b3426532b240324053bab398b9a7b2a5a9644263a253b04393625362b742b342a342a6326532324053bab398b9a7b2a5a9649264a2637263426374a25362b742a342a63232407430b2a59364a263726342637063a643924360439362a342603240313240))).map Grid.toRows)
private def box11133_12_gram19_run0 : Option (Grid 12) := box11133_12_gram19_run0Rows.map Grid.ofRows
private theorem box11133_12_gram19_run0_eq : (box11133_12_gram17_right.bind (run row11133Orientation.signs 32 0xba53a3b25362b3426532b240324053bab398b9a7b2a5a9644263a253b04393625362b742b342a342a6326532324053bab398b9a7b2a5a9649264a2637263426374a25362b742a342a63232407430b2a59364a263726342637063a643924360439362a342603240313240)) = box11133_12_gram19_run0 := by decide +kernel

private def box11133_12_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_12_gram19_run0.bind (run row11133Orientation.signs 21 0xba53a3b25362b3426532b240324053bab398b9a7b2a5a9644263a253b04393625362b742b342a342a632))).map Grid.toRows)
private def box11133_12_gram19_run32 : Option (Grid 12) := box11133_12_gram19_run32Rows.map Grid.ofRows
private theorem box11133_12_gram19_run32_eq : (box11133_12_gram19_run0.bind (run row11133Orientation.signs 21 0xba53a3b25362b3426532b240324053bab398b9a7b2a5a9644263a253b04393625362b742b342a342a632)) = box11133_12_gram19_run32 := by decide +kernel

private theorem box11133_12_gram19_run : box11133_12_gram17_right.bind (run row11133Orientation.signs 53 0xba53a3b25362b3426532b240324053bab398b9a7b2a5a9644263a253b04393625362b742b342a342a6326532324053bab398b9a7b2a5a9649264a2637263426374a25362b742a342a63232407430b2a59364a263726342637063a643924360439362a342603240313240) = box11133_12_gram19_run32 :=
  run_from_eq row11133Orientation.signs 32 21 0xba53a3b25362b3426532b240324053bab398b9a7b2a5a9644263a253b04393625362b742b342a342a6326532324053bab398b9a7b2a5a9649264a2637263426374a25362b742a342a63232407430b2a59364a263726342637063a643924360439362a342603240313240 box11133_12_gram19_run0_eq (box11133_12_gram19_run32_eq)

def box11133_12_gram19 : Tree 12 := .close 53 0xba53a3b25362b3426532b240324053bab398b9a7b2a5a9644263a253b04393625362b742b342a342a6326532324053bab398b9a7b2a5a9649264a2637263426374a25362b742a342a63232407430b2a59364a263726342637063a643924360439362a342603240313240
private theorem box11133_12_gram19_checked : box11133_12_gram19.checkToFrom row11133Orientation.signs (fun _ => false) box11133_12_gram17_right = true :=
  Tree.checkToFrom_close_eq box11133_12_gram19_run (by decide +kernel)

def box11133_12_gram17 : Tree 12 := .split 2 0x74a27263 3 4 (85113871713007) box11133_12_gram18 box11133_12_gram19
private theorem box11133_12_gram17_checked : box11133_12_gram17.checkToFrom row11133Orientation.signs (fun _ => false) box11133_12_gram13_right = true :=
  Tree.checkToFrom_split_eq box11133_12_gram17_run box11133_12_gram17_left_eq box11133_12_gram17_right_eq box11133_12_gram18_checked box11133_12_gram19_checked

def box11133_12_gram13 : Tree 12 := .split 3 0x3240a3424031 3 6 (48123567332846) box11133_12_gram14 box11133_12_gram17
private theorem box11133_12_gram13_checked : box11133_12_gram13.checkToFrom row11133Orientation.signs (fun _ => false) box11133_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box11133_12_gram13_run box11133_12_gram13_left_eq box11133_12_gram13_right_eq box11133_12_gram14_checked box11133_12_gram17_checked

def box11133_12_gram3 : Tree 12 := .split 0 0x0 3 4 (65605301636824) box11133_12_gram4 box11133_12_gram13
private theorem box11133_12_gram3_checked : box11133_12_gram3.checkToFrom row11133Orientation.signs (fun _ => false) box11133_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box11133_12_gram3_run box11133_12_gram3_left_eq box11133_12_gram3_right_eq box11133_12_gram4_checked box11133_12_gram13_checked

private theorem box11133_12_gram20_run : box11133_12_gram2_right.bind (run row11133Orientation.signs 0 0x0) = box11133_12_gram2_right :=
  run_from_zero row11133Orientation.signs 0 box11133_12_gram2_right

private def box11133_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_12_gram2_right 0 0 3 4 (65605301636824) false).map Grid.toRows)
private def box11133_12_gram20_left : Option (Grid 12) := box11133_12_gram20_leftRows.map Grid.ofRows
private theorem box11133_12_gram20_left_eq : splitChild? row11133Orientation.signs box11133_12_gram2_right 0 0 3 4 (65605301636824) false = box11133_12_gram20_left := by decide +kernel

private def box11133_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_12_gram2_right 0 0 3 4 (65605301636824) true).map Grid.toRows)
private def box11133_12_gram20_right : Option (Grid 12) := box11133_12_gram20_rightRows.map Grid.ofRows
private theorem box11133_12_gram20_right_eq : splitChild? row11133Orientation.signs box11133_12_gram2_right 0 0 3 4 (65605301636824) true = box11133_12_gram20_right := by decide +kernel

private theorem box11133_12_gram21_run : box11133_12_gram20_left.bind (run row11133Orientation.signs 0 0x0) = box11133_12_gram20_left :=
  run_from_zero row11133Orientation.signs 0 box11133_12_gram20_left

private def box11133_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_12_gram20_left 0 0 3 6 (91194379029624) false).map Grid.toRows)
private def box11133_12_gram21_left : Option (Grid 12) := box11133_12_gram21_leftRows.map Grid.ofRows
private theorem box11133_12_gram21_left_eq : splitChild? row11133Orientation.signs box11133_12_gram20_left 0 0 3 6 (91194379029624) false = box11133_12_gram21_left := by decide +kernel

private def box11133_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_12_gram20_left 0 0 3 6 (91194379029624) true).map Grid.toRows)
private def box11133_12_gram21_right : Option (Grid 12) := box11133_12_gram21_rightRows.map Grid.ofRows
private theorem box11133_12_gram21_right_eq : splitChild? row11133Orientation.signs box11133_12_gram20_left 0 0 3 6 (91194379029624) true = box11133_12_gram21_right := by decide +kernel

private theorem box11133_12_gram22_run : box11133_12_gram21_left.bind (run row11133Orientation.signs 0 0x0) = box11133_12_gram21_left :=
  run_from_zero row11133Orientation.signs 0 box11133_12_gram21_left

private def box11133_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_12_gram21_left 0 0 3 4 (46096731560641) false).map Grid.toRows)
private def box11133_12_gram22_left : Option (Grid 12) := box11133_12_gram22_leftRows.map Grid.ofRows
private theorem box11133_12_gram22_left_eq : splitChild? row11133Orientation.signs box11133_12_gram21_left 0 0 3 4 (46096731560641) false = box11133_12_gram22_left := by decide +kernel

private def box11133_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_12_gram21_left 0 0 3 4 (46096731560641) true).map Grid.toRows)
private def box11133_12_gram22_right : Option (Grid 12) := box11133_12_gram22_rightRows.map Grid.ofRows
private theorem box11133_12_gram22_right_eq : splitChild? row11133Orientation.signs box11133_12_gram21_left 0 0 3 4 (46096731560641) true = box11133_12_gram22_right := by decide +kernel

private theorem box11133_12_gram23_run : box11133_12_gram22_left.bind (run row11133Orientation.signs 0 0x0) = box11133_12_gram22_left :=
  run_from_zero row11133Orientation.signs 0 box11133_12_gram22_left

private def box11133_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_12_gram22_left 0 0 3 6 (80426676105429) false).map Grid.toRows)
private def box11133_12_gram23_left : Option (Grid 12) := box11133_12_gram23_leftRows.map Grid.ofRows
private theorem box11133_12_gram23_left_eq : splitChild? row11133Orientation.signs box11133_12_gram22_left 0 0 3 6 (80426676105429) false = box11133_12_gram23_left := by decide +kernel

private def box11133_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_12_gram22_left 0 0 3 6 (80426676105429) true).map Grid.toRows)
private def box11133_12_gram23_right : Option (Grid 12) := box11133_12_gram23_rightRows.map Grid.ofRows
private theorem box11133_12_gram23_right_eq : splitChild? row11133Orientation.signs box11133_12_gram22_left 0 0 3 6 (80426676105429) true = box11133_12_gram23_right := by decide +kernel

private def box11133_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_12_gram23_left.bind (run row11133Orientation.signs 4 0x6031849393646143))).map Grid.toRows)
private def box11133_12_gram24_run0 : Option (Grid 12) := box11133_12_gram24_run0Rows.map Grid.ofRows
private theorem box11133_12_gram24_run0_eq : (box11133_12_gram23_left.bind (run row11133Orientation.signs 4 0x6031849393646143)) = box11133_12_gram24_run0 := by decide +kernel

private theorem box11133_12_gram24_run : box11133_12_gram23_left.bind (run row11133Orientation.signs 4 0x6031849393646143) = box11133_12_gram24_run0 :=
  box11133_12_gram24_run0_eq

private def box11133_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_12_gram24_run0 0 0 3 4 (36342446522549) false).map Grid.toRows)
private def box11133_12_gram24_left : Option (Grid 12) := box11133_12_gram24_leftRows.map Grid.ofRows
private theorem box11133_12_gram24_left_eq : splitChild? row11133Orientation.signs box11133_12_gram24_run0 0 0 3 4 (36342446522549) false = box11133_12_gram24_left := by decide +kernel

private def box11133_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_12_gram24_run0 0 0 3 4 (36342446522549) true).map Grid.toRows)
private def box11133_12_gram24_right : Option (Grid 12) := box11133_12_gram24_rightRows.map Grid.ofRows
private theorem box11133_12_gram24_right_eq : splitChild? row11133Orientation.signs box11133_12_gram24_run0 0 0 3 4 (36342446522549) true = box11133_12_gram24_right := by decide +kernel

private def box11133_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_12_gram24_left.bind (run row11133Orientation.signs 8 0x32b4b384849342633260936460434031))).map Grid.toRows)
private def box11133_12_gram25_run0 : Option (Grid 12) := box11133_12_gram25_run0Rows.map Grid.ofRows
private theorem box11133_12_gram25_run0_eq : (box11133_12_gram24_left.bind (run row11133Orientation.signs 8 0x32b4b384849342633260936460434031)) = box11133_12_gram25_run0 := by decide +kernel

private theorem box11133_12_gram25_run : box11133_12_gram24_left.bind (run row11133Orientation.signs 8 0x32b4b384849342633260936460434031) = box11133_12_gram25_run0 :=
  box11133_12_gram25_run0_eq

def box11133_12_gram25 : Tree 12 := .close 8 0x32b4b384849342633260936460434031
private theorem box11133_12_gram25_checked : box11133_12_gram25.checkToFrom row11133Orientation.signs (fun _ => false) box11133_12_gram24_left = true :=
  Tree.checkToFrom_close_eq box11133_12_gram25_run (by decide +kernel)

private def box11133_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_12_gram24_right.bind (run row11133Orientation.signs 10 0xb483b34284903240b39893649043804390414031))).map Grid.toRows)
private def box11133_12_gram26_run0 : Option (Grid 12) := box11133_12_gram26_run0Rows.map Grid.ofRows
private theorem box11133_12_gram26_run0_eq : (box11133_12_gram24_right.bind (run row11133Orientation.signs 10 0xb483b34284903240b39893649043804390414031)) = box11133_12_gram26_run0 := by decide +kernel

private theorem box11133_12_gram26_run : box11133_12_gram24_right.bind (run row11133Orientation.signs 10 0xb483b34284903240b39893649043804390414031) = box11133_12_gram26_run0 :=
  box11133_12_gram26_run0_eq

def box11133_12_gram26 : Tree 12 := .close 10 0xb483b34284903240b39893649043804390414031
private theorem box11133_12_gram26_checked : box11133_12_gram26.checkToFrom row11133Orientation.signs (fun _ => false) box11133_12_gram24_right = true :=
  Tree.checkToFrom_close_eq box11133_12_gram26_run (by decide +kernel)

def box11133_12_gram24 : Tree 12 := .split 4 0x6031849393646143 3 4 (36342446522549) box11133_12_gram25 box11133_12_gram26
private theorem box11133_12_gram24_checked : box11133_12_gram24.checkToFrom row11133Orientation.signs (fun _ => false) box11133_12_gram23_left = true :=
  Tree.checkToFrom_split_eq box11133_12_gram24_run box11133_12_gram24_left_eq box11133_12_gram24_right_eq box11133_12_gram25_checked box11133_12_gram26_checked

private theorem box11133_12_gram27_run : box11133_12_gram23_right.bind (run row11133Orientation.signs 0 0x0) = box11133_12_gram23_right :=
  run_from_zero row11133Orientation.signs 0 box11133_12_gram23_right

private def box11133_12_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_12_gram23_right 0 0 3 4 (36342446522549) false).map Grid.toRows)
private def box11133_12_gram27_left : Option (Grid 12) := box11133_12_gram27_leftRows.map Grid.ofRows
private theorem box11133_12_gram27_left_eq : splitChild? row11133Orientation.signs box11133_12_gram23_right 0 0 3 4 (36342446522549) false = box11133_12_gram27_left := by decide +kernel

private def box11133_12_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_12_gram23_right 0 0 3 4 (36342446522549) true).map Grid.toRows)
private def box11133_12_gram27_right : Option (Grid 12) := box11133_12_gram27_rightRows.map Grid.ofRows
private theorem box11133_12_gram27_right_eq : splitChild? row11133Orientation.signs box11133_12_gram23_right 0 0 3 4 (36342446522549) true = box11133_12_gram27_right := by decide +kernel

private def box11133_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_12_gram27_left.bind (run row11133Orientation.signs 6 0x632032b4b384849360319364))).map Grid.toRows)
private def box11133_12_gram28_run0 : Option (Grid 12) := box11133_12_gram28_run0Rows.map Grid.ofRows
private theorem box11133_12_gram28_run0_eq : (box11133_12_gram27_left.bind (run row11133Orientation.signs 6 0x632032b4b384849360319364)) = box11133_12_gram28_run0 := by decide +kernel

private theorem box11133_12_gram28_run : box11133_12_gram27_left.bind (run row11133Orientation.signs 6 0x632032b4b384849360319364) = box11133_12_gram28_run0 :=
  box11133_12_gram28_run0_eq

def box11133_12_gram28 : Tree 12 := .close 6 0x632032b4b384849360319364
private theorem box11133_12_gram28_checked : box11133_12_gram28.checkToFrom row11133Orientation.signs (fun _ => false) box11133_12_gram27_left = true :=
  Tree.checkToFrom_close_eq box11133_12_gram28_run (by decide +kernel)

private def box11133_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_12_gram27_right.bind (run row11133Orientation.signs 6 0xb3848493b342324093644031))).map Grid.toRows)
private def box11133_12_gram29_run0 : Option (Grid 12) := box11133_12_gram29_run0Rows.map Grid.ofRows
private theorem box11133_12_gram29_run0_eq : (box11133_12_gram27_right.bind (run row11133Orientation.signs 6 0xb3848493b342324093644031)) = box11133_12_gram29_run0 := by decide +kernel

private theorem box11133_12_gram29_run : box11133_12_gram27_right.bind (run row11133Orientation.signs 6 0xb3848493b342324093644031) = box11133_12_gram29_run0 :=
  box11133_12_gram29_run0_eq

def box11133_12_gram29 : Tree 12 := .close 6 0xb3848493b342324093644031
private theorem box11133_12_gram29_checked : box11133_12_gram29.checkToFrom row11133Orientation.signs (fun _ => false) box11133_12_gram27_right = true :=
  Tree.checkToFrom_close_eq box11133_12_gram29_run (by decide +kernel)

def box11133_12_gram27 : Tree 12 := .split 0 0x0 3 4 (36342446522549) box11133_12_gram28 box11133_12_gram29
private theorem box11133_12_gram27_checked : box11133_12_gram27.checkToFrom row11133Orientation.signs (fun _ => false) box11133_12_gram23_right = true :=
  Tree.checkToFrom_split_eq box11133_12_gram27_run box11133_12_gram27_left_eq box11133_12_gram27_right_eq box11133_12_gram28_checked box11133_12_gram29_checked

def box11133_12_gram23 : Tree 12 := .split 0 0x0 3 6 (80426676105429) box11133_12_gram24 box11133_12_gram27
private theorem box11133_12_gram23_checked : box11133_12_gram23.checkToFrom row11133Orientation.signs (fun _ => false) box11133_12_gram22_left = true :=
  Tree.checkToFrom_split_eq box11133_12_gram23_run box11133_12_gram23_left_eq box11133_12_gram23_right_eq box11133_12_gram24_checked box11133_12_gram27_checked

private def box11133_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_12_gram22_right.bind (run row11133Orientation.signs 32 0xb384b4938493b983b34284b093b8b398b9a7b2a5b742b342b042a2b5b2a5746372634263b043b342b042743232407430a2b5726342637063b2436031324093644031))).map Grid.toRows)
private def box11133_12_gram30_run0 : Option (Grid 12) := box11133_12_gram30_run0Rows.map Grid.ofRows
private theorem box11133_12_gram30_run0_eq : (box11133_12_gram22_right.bind (run row11133Orientation.signs 32 0xb384b4938493b983b34284b093b8b398b9a7b2a5b742b342b042a2b5b2a5746372634263b043b342b042743232407430a2b5726342637063b2436031324093644031)) = box11133_12_gram30_run0 := by decide +kernel

private def box11133_12_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_12_gram30_run0.bind (run row11133Orientation.signs 1 0xb384))).map Grid.toRows)
private def box11133_12_gram30_run32 : Option (Grid 12) := box11133_12_gram30_run32Rows.map Grid.ofRows
private theorem box11133_12_gram30_run32_eq : (box11133_12_gram30_run0.bind (run row11133Orientation.signs 1 0xb384)) = box11133_12_gram30_run32 := by decide +kernel

private theorem box11133_12_gram30_run : box11133_12_gram22_right.bind (run row11133Orientation.signs 33 0xb384b4938493b983b34284b093b8b398b9a7b2a5b742b342b042a2b5b2a5746372634263b043b342b042743232407430a2b5726342637063b2436031324093644031) = box11133_12_gram30_run32 :=
  run_from_eq row11133Orientation.signs 32 1 0xb384b4938493b983b34284b093b8b398b9a7b2a5b742b342b042a2b5b2a5746372634263b043b342b042743232407430a2b5726342637063b2436031324093644031 box11133_12_gram30_run0_eq (box11133_12_gram30_run32_eq)

def box11133_12_gram30 : Tree 12 := .close 33 0xb384b4938493b983b34284b093b8b398b9a7b2a5b742b342b042a2b5b2a5746372634263b043b342b042743232407430a2b5726342637063b2436031324093644031
private theorem box11133_12_gram30_checked : box11133_12_gram30.checkToFrom row11133Orientation.signs (fun _ => false) box11133_12_gram22_right = true :=
  Tree.checkToFrom_close_eq box11133_12_gram30_run (by decide +kernel)

def box11133_12_gram22 : Tree 12 := .split 0 0x0 3 4 (46096731560641) box11133_12_gram23 box11133_12_gram30
private theorem box11133_12_gram22_checked : box11133_12_gram22.checkToFrom row11133Orientation.signs (fun _ => false) box11133_12_gram21_left = true :=
  Tree.checkToFrom_split_eq box11133_12_gram22_run box11133_12_gram22_left_eq box11133_12_gram22_right_eq box11133_12_gram23_checked box11133_12_gram30_checked

private def box11133_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_12_gram21_right.bind (run row11133Orientation.signs 1 0xa643))).map Grid.toRows)
private def box11133_12_gram31_run0 : Option (Grid 12) := box11133_12_gram31_run0Rows.map Grid.ofRows
private theorem box11133_12_gram31_run0_eq : (box11133_12_gram21_right.bind (run row11133Orientation.signs 1 0xa643)) = box11133_12_gram31_run0 := by decide +kernel

private theorem box11133_12_gram31_run : box11133_12_gram21_right.bind (run row11133Orientation.signs 1 0xa643) = box11133_12_gram31_run0 :=
  box11133_12_gram31_run0_eq

private def box11133_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_12_gram31_run0 0 0 3 4 (46096731560641) false).map Grid.toRows)
private def box11133_12_gram31_left : Option (Grid 12) := box11133_12_gram31_leftRows.map Grid.ofRows
private theorem box11133_12_gram31_left_eq : splitChild? row11133Orientation.signs box11133_12_gram31_run0 0 0 3 4 (46096731560641) false = box11133_12_gram31_left := by decide +kernel

private def box11133_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_12_gram31_run0 0 0 3 4 (46096731560641) true).map Grid.toRows)
private def box11133_12_gram31_right : Option (Grid 12) := box11133_12_gram31_rightRows.map Grid.ofRows
private theorem box11133_12_gram31_right_eq : splitChild? row11133Orientation.signs box11133_12_gram31_run0 0 0 3 4 (46096731560641) true = box11133_12_gram31_right := by decide +kernel

private theorem box11133_12_gram32_run : box11133_12_gram31_left.bind (run row11133Orientation.signs 0 0x0) = box11133_12_gram31_left :=
  run_from_zero row11133Orientation.signs 0 box11133_12_gram31_left

private def box11133_12_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_12_gram31_left 0 0 3 6 (101962081953818) false).map Grid.toRows)
private def box11133_12_gram32_left : Option (Grid 12) := box11133_12_gram32_leftRows.map Grid.ofRows
private theorem box11133_12_gram32_left_eq : splitChild? row11133Orientation.signs box11133_12_gram31_left 0 0 3 6 (101962081953818) false = box11133_12_gram32_left := by decide +kernel

private def box11133_12_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_12_gram31_left 0 0 3 6 (101962081953818) true).map Grid.toRows)
private def box11133_12_gram32_right : Option (Grid 12) := box11133_12_gram32_rightRows.map Grid.ofRows
private theorem box11133_12_gram32_right_eq : splitChild? row11133Orientation.signs box11133_12_gram31_left 0 0 3 6 (101962081953818) true = box11133_12_gram32_right := by decide +kernel

private theorem box11133_12_gram33_run : box11133_12_gram32_left.bind (run row11133Orientation.signs 0 0x0) = box11133_12_gram32_left :=
  run_from_zero row11133Orientation.signs 0 box11133_12_gram32_left

private def box11133_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_12_gram32_left 0 0 3 4 (36342446522549) false).map Grid.toRows)
private def box11133_12_gram33_left : Option (Grid 12) := box11133_12_gram33_leftRows.map Grid.ofRows
private theorem box11133_12_gram33_left_eq : splitChild? row11133Orientation.signs box11133_12_gram32_left 0 0 3 4 (36342446522549) false = box11133_12_gram33_left := by decide +kernel

private def box11133_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_12_gram32_left 0 0 3 4 (36342446522549) true).map Grid.toRows)
private def box11133_12_gram33_right : Option (Grid 12) := box11133_12_gram33_rightRows.map Grid.ofRows
private theorem box11133_12_gram33_right_eq : splitChild? row11133Orientation.signs box11133_12_gram32_left 0 0 3 4 (36342446522549) true = box11133_12_gram33_right := by decide +kernel

private def box11133_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_12_gram33_left.bind (run row11133Orientation.signs 21 0x42a554b342b3b4835362b342653232614230213053baa39732b4b38484933240a3769764936474634031))).map Grid.toRows)
private def box11133_12_gram34_run0 : Option (Grid 12) := box11133_12_gram34_run0Rows.map Grid.ofRows
private theorem box11133_12_gram34_run0_eq : (box11133_12_gram33_left.bind (run row11133Orientation.signs 21 0x42a554b342b3b4835362b342653232614230213053baa39732b4b38484933240a3769764936474634031)) = box11133_12_gram34_run0 := by decide +kernel

private theorem box11133_12_gram34_run : box11133_12_gram33_left.bind (run row11133Orientation.signs 21 0x42a554b342b3b4835362b342653232614230213053baa39732b4b38484933240a3769764936474634031) = box11133_12_gram34_run0 :=
  box11133_12_gram34_run0_eq

def box11133_12_gram34 : Tree 12 := .close 21 0x42a554b342b3b4835362b342653232614230213053baa39732b4b38484933240a3769764936474634031
private theorem box11133_12_gram34_checked : box11133_12_gram34.checkToFrom row11133Orientation.signs (fun _ => false) box11133_12_gram33_left = true :=
  Tree.checkToFrom_close_eq box11133_12_gram34_run (by decide +kernel)

private def box11133_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_12_gram33_right.bind (run row11133Orientation.signs 6 0x43b88493b342324093644031))).map Grid.toRows)
private def box11133_12_gram35_run0 : Option (Grid 12) := box11133_12_gram35_run0Rows.map Grid.ofRows
private theorem box11133_12_gram35_run0_eq : (box11133_12_gram33_right.bind (run row11133Orientation.signs 6 0x43b88493b342324093644031)) = box11133_12_gram35_run0 := by decide +kernel

private theorem box11133_12_gram35_run : box11133_12_gram33_right.bind (run row11133Orientation.signs 6 0x43b88493b342324093644031) = box11133_12_gram35_run0 :=
  box11133_12_gram35_run0_eq

def box11133_12_gram35 : Tree 12 := .close 6 0x43b88493b342324093644031
private theorem box11133_12_gram35_checked : box11133_12_gram35.checkToFrom row11133Orientation.signs (fun _ => false) box11133_12_gram33_right = true :=
  Tree.checkToFrom_close_eq box11133_12_gram35_run (by decide +kernel)

def box11133_12_gram33 : Tree 12 := .split 0 0x0 3 4 (36342446522549) box11133_12_gram34 box11133_12_gram35
private theorem box11133_12_gram33_checked : box11133_12_gram33.checkToFrom row11133Orientation.signs (fun _ => false) box11133_12_gram32_left = true :=
  Tree.checkToFrom_split_eq box11133_12_gram33_run box11133_12_gram33_left_eq box11133_12_gram33_right_eq box11133_12_gram34_checked box11133_12_gram35_checked

private def box11133_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_12_gram32_right.bind (run row11133Orientation.signs 1 0xa376))).map Grid.toRows)
private def box11133_12_gram36_run0 : Option (Grid 12) := box11133_12_gram36_run0Rows.map Grid.ofRows
private theorem box11133_12_gram36_run0_eq : (box11133_12_gram32_right.bind (run row11133Orientation.signs 1 0xa376)) = box11133_12_gram36_run0 := by decide +kernel

private theorem box11133_12_gram36_run : box11133_12_gram32_right.bind (run row11133Orientation.signs 1 0xa376) = box11133_12_gram36_run0 :=
  box11133_12_gram36_run0_eq

private def box11133_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_12_gram36_run0 0 0 3 4 (36342446522549) false).map Grid.toRows)
private def box11133_12_gram36_left : Option (Grid 12) := box11133_12_gram36_leftRows.map Grid.ofRows
private theorem box11133_12_gram36_left_eq : splitChild? row11133Orientation.signs box11133_12_gram36_run0 0 0 3 4 (36342446522549) false = box11133_12_gram36_left := by decide +kernel

private def box11133_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_12_gram36_run0 0 0 3 4 (36342446522549) true).map Grid.toRows)
private def box11133_12_gram36_right : Option (Grid 12) := box11133_12_gram36_rightRows.map Grid.ofRows
private theorem box11133_12_gram36_right_eq : splitChild? row11133Orientation.signs box11133_12_gram36_run0 0 0 3 4 (36342446522549) true = box11133_12_gram36_right := by decide +kernel

private def box11133_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_12_gram36_left.bind (run row11133Orientation.signs 23 0xb45354a253203210b398a2b5b943b24350432130532053ba32b4b384b398a3978493b943b3423240936450424031))).map Grid.toRows)
private def box11133_12_gram37_run0 : Option (Grid 12) := box11133_12_gram37_run0Rows.map Grid.ofRows
private theorem box11133_12_gram37_run0_eq : (box11133_12_gram36_left.bind (run row11133Orientation.signs 23 0xb45354a253203210b398a2b5b943b24350432130532053ba32b4b384b398a3978493b943b3423240936450424031)) = box11133_12_gram37_run0 := by decide +kernel

private theorem box11133_12_gram37_run : box11133_12_gram36_left.bind (run row11133Orientation.signs 23 0xb45354a253203210b398a2b5b943b24350432130532053ba32b4b384b398a3978493b943b3423240936450424031) = box11133_12_gram37_run0 :=
  box11133_12_gram37_run0_eq

def box11133_12_gram37 : Tree 12 := .close 23 0xb45354a253203210b398a2b5b943b24350432130532053ba32b4b384b398a3978493b943b3423240936450424031
private theorem box11133_12_gram37_checked : box11133_12_gram37.checkToFrom row11133Orientation.signs (fun _ => false) box11133_12_gram36_left = true :=
  Tree.checkToFrom_close_eq box11133_12_gram37_run (by decide +kernel)

private def box11133_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_12_gram36_right.bind (run row11133Orientation.signs 32 0xb0a4b084b054b483b043804354a2b342a042b398a097a2b5b2a584934263a253b943b243a0439043536290625062b3426532324065a753a7a39797649364326474637063a643604353624031))).map Grid.toRows)
private def box11133_12_gram38_run0 : Option (Grid 12) := box11133_12_gram38_run0Rows.map Grid.ofRows
private theorem box11133_12_gram38_run0_eq : (box11133_12_gram36_right.bind (run row11133Orientation.signs 32 0xb0a4b084b054b483b043804354a2b342a042b398a097a2b5b2a584934263a253b943b243a0439043536290625062b3426532324065a753a7a39797649364326474637063a643604353624031)) = box11133_12_gram38_run0 := by decide +kernel

private def box11133_12_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_12_gram38_run0.bind (run row11133Orientation.signs 6 0xb0a4b084b054b483b0438043))).map Grid.toRows)
private def box11133_12_gram38_run32 : Option (Grid 12) := box11133_12_gram38_run32Rows.map Grid.ofRows
private theorem box11133_12_gram38_run32_eq : (box11133_12_gram38_run0.bind (run row11133Orientation.signs 6 0xb0a4b084b054b483b0438043)) = box11133_12_gram38_run32 := by decide +kernel

private theorem box11133_12_gram38_run : box11133_12_gram36_right.bind (run row11133Orientation.signs 38 0xb0a4b084b054b483b043804354a2b342a042b398a097a2b5b2a584934263a253b943b243a0439043536290625062b3426532324065a753a7a39797649364326474637063a643604353624031) = box11133_12_gram38_run32 :=
  run_from_eq row11133Orientation.signs 32 6 0xb0a4b084b054b483b043804354a2b342a042b398a097a2b5b2a584934263a253b943b243a0439043536290625062b3426532324065a753a7a39797649364326474637063a643604353624031 box11133_12_gram38_run0_eq (box11133_12_gram38_run32_eq)

def box11133_12_gram38 : Tree 12 := .close 38 0xb0a4b084b054b483b043804354a2b342a042b398a097a2b5b2a584934263a253b943b243a0439043536290625062b3426532324065a753a7a39797649364326474637063a643604353624031
private theorem box11133_12_gram38_checked : box11133_12_gram38.checkToFrom row11133Orientation.signs (fun _ => false) box11133_12_gram36_right = true :=
  Tree.checkToFrom_close_eq box11133_12_gram38_run (by decide +kernel)

def box11133_12_gram36 : Tree 12 := .split 1 0xa376 3 4 (36342446522549) box11133_12_gram37 box11133_12_gram38
private theorem box11133_12_gram36_checked : box11133_12_gram36.checkToFrom row11133Orientation.signs (fun _ => false) box11133_12_gram32_right = true :=
  Tree.checkToFrom_split_eq box11133_12_gram36_run box11133_12_gram36_left_eq box11133_12_gram36_right_eq box11133_12_gram37_checked box11133_12_gram38_checked

def box11133_12_gram32 : Tree 12 := .split 0 0x0 3 6 (101962081953818) box11133_12_gram33 box11133_12_gram36
private theorem box11133_12_gram32_checked : box11133_12_gram32.checkToFrom row11133Orientation.signs (fun _ => false) box11133_12_gram31_left = true :=
  Tree.checkToFrom_split_eq box11133_12_gram32_run box11133_12_gram32_left_eq box11133_12_gram32_right_eq box11133_12_gram33_checked box11133_12_gram36_checked

private def box11133_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_12_gram31_right.bind (run row11133Orientation.signs 32 0x431040b8b098b09480438490b980b940b098b9a7b98380439062b742b342b042604274328490b2a5926472634263b0439062b342b042604260323240a2b592644263b2439243324093644031))).map Grid.toRows)
private def box11133_12_gram39_run0 : Option (Grid 12) := box11133_12_gram39_run0Rows.map Grid.ofRows
private theorem box11133_12_gram39_run0_eq : (box11133_12_gram31_right.bind (run row11133Orientation.signs 32 0x431040b8b098b09480438490b980b940b098b9a7b98380439062b742b342b042604274328490b2a5926472634263b0439062b342b042604260323240a2b592644263b2439243324093644031)) = box11133_12_gram39_run0 := by decide +kernel

private def box11133_12_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_12_gram39_run0.bind (run row11133Orientation.signs 6 0x431040b8b098b09480438490))).map Grid.toRows)
private def box11133_12_gram39_run32 : Option (Grid 12) := box11133_12_gram39_run32Rows.map Grid.ofRows
private theorem box11133_12_gram39_run32_eq : (box11133_12_gram39_run0.bind (run row11133Orientation.signs 6 0x431040b8b098b09480438490)) = box11133_12_gram39_run32 := by decide +kernel

private theorem box11133_12_gram39_run : box11133_12_gram31_right.bind (run row11133Orientation.signs 38 0x431040b8b098b09480438490b980b940b098b9a7b98380439062b742b342b042604274328490b2a5926472634263b0439062b342b042604260323240a2b592644263b2439243324093644031) = box11133_12_gram39_run32 :=
  run_from_eq row11133Orientation.signs 32 6 0x431040b8b098b09480438490b980b940b098b9a7b98380439062b742b342b042604274328490b2a5926472634263b0439062b342b042604260323240a2b592644263b2439243324093644031 box11133_12_gram39_run0_eq (box11133_12_gram39_run32_eq)

def box11133_12_gram39 : Tree 12 := .close 38 0x431040b8b098b09480438490b980b940b098b9a7b98380439062b742b342b042604274328490b2a5926472634263b0439062b342b042604260323240a2b592644263b2439243324093644031
private theorem box11133_12_gram39_checked : box11133_12_gram39.checkToFrom row11133Orientation.signs (fun _ => false) box11133_12_gram31_right = true :=
  Tree.checkToFrom_close_eq box11133_12_gram39_run (by decide +kernel)

def box11133_12_gram31 : Tree 12 := .split 1 0xa643 3 4 (46096731560641) box11133_12_gram32 box11133_12_gram39
private theorem box11133_12_gram31_checked : box11133_12_gram31.checkToFrom row11133Orientation.signs (fun _ => false) box11133_12_gram21_right = true :=
  Tree.checkToFrom_split_eq box11133_12_gram31_run box11133_12_gram31_left_eq box11133_12_gram31_right_eq box11133_12_gram32_checked box11133_12_gram39_checked

def box11133_12_gram21 : Tree 12 := .split 0 0x0 3 6 (91194379029624) box11133_12_gram22 box11133_12_gram31
private theorem box11133_12_gram21_checked : box11133_12_gram21.checkToFrom row11133Orientation.signs (fun _ => false) box11133_12_gram20_left = true :=
  Tree.checkToFrom_split_eq box11133_12_gram21_run box11133_12_gram21_left_eq box11133_12_gram21_right_eq box11133_12_gram22_checked box11133_12_gram31_checked

private def box11133_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_12_gram20_right.bind (run row11133Orientation.signs 6 0x324042639243324093644031))).map Grid.toRows)
private def box11133_12_gram40_run0 : Option (Grid 12) := box11133_12_gram40_run0Rows.map Grid.ofRows
private theorem box11133_12_gram40_run0_eq : (box11133_12_gram20_right.bind (run row11133Orientation.signs 6 0x324042639243324093644031)) = box11133_12_gram40_run0 := by decide +kernel

private theorem box11133_12_gram40_run : box11133_12_gram20_right.bind (run row11133Orientation.signs 6 0x324042639243324093644031) = box11133_12_gram40_run0 :=
  box11133_12_gram40_run0_eq

private def box11133_12_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_12_gram40_run0 0 0 3 6 (91194379029624) false).map Grid.toRows)
private def box11133_12_gram40_left : Option (Grid 12) := box11133_12_gram40_leftRows.map Grid.ofRows
private theorem box11133_12_gram40_left_eq : splitChild? row11133Orientation.signs box11133_12_gram40_run0 0 0 3 6 (91194379029624) false = box11133_12_gram40_left := by decide +kernel

private def box11133_12_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_12_gram40_run0 0 0 3 6 (91194379029624) true).map Grid.toRows)
private def box11133_12_gram40_right : Option (Grid 12) := box11133_12_gram40_rightRows.map Grid.ofRows
private theorem box11133_12_gram40_right_eq : splitChild? row11133Orientation.signs box11133_12_gram40_run0 0 0 3 6 (91194379029624) true = box11133_12_gram40_right := by decide +kernel

private def box11133_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_12_gram40_left.bind (run row11133Orientation.signs 4 0x9264726342636031))).map Grid.toRows)
private def box11133_12_gram41_run0 : Option (Grid 12) := box11133_12_gram41_run0Rows.map Grid.ofRows
private theorem box11133_12_gram41_run0_eq : (box11133_12_gram40_left.bind (run row11133Orientation.signs 4 0x9264726342636031)) = box11133_12_gram41_run0 := by decide +kernel

private theorem box11133_12_gram41_run : box11133_12_gram40_left.bind (run row11133Orientation.signs 4 0x9264726342636031) = box11133_12_gram41_run0 :=
  box11133_12_gram41_run0_eq

private def box11133_12_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_12_gram41_run0 0 0 3 4 (85113871713007) false).map Grid.toRows)
private def box11133_12_gram41_left : Option (Grid 12) := box11133_12_gram41_leftRows.map Grid.ofRows
private theorem box11133_12_gram41_left_eq : splitChild? row11133Orientation.signs box11133_12_gram41_run0 0 0 3 4 (85113871713007) false = box11133_12_gram41_left := by decide +kernel

private def box11133_12_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_12_gram41_run0 0 0 3 4 (85113871713007) true).map Grid.toRows)
private def box11133_12_gram41_right : Option (Grid 12) := box11133_12_gram41_rightRows.map Grid.ofRows
private theorem box11133_12_gram41_right_eq : splitChild? row11133Orientation.signs box11133_12_gram41_run0 0 0 3 4 (85113871713007) true = box11133_12_gram41_right := by decide +kernel

private def box11133_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_12_gram41_left.bind (run row11133Orientation.signs 27 0xb084b0438043b0428490b398b9a7b04380439062b742b34260428490b2a593649264746372634263a243904390627432603240313240))).map Grid.toRows)
private def box11133_12_gram42_run0 : Option (Grid 12) := box11133_12_gram42_run0Rows.map Grid.ofRows
private theorem box11133_12_gram42_run0_eq : (box11133_12_gram41_left.bind (run row11133Orientation.signs 27 0xb084b0438043b0428490b398b9a7b04380439062b742b34260428490b2a593649264746372634263a243904390627432603240313240)) = box11133_12_gram42_run0 := by decide +kernel

private theorem box11133_12_gram42_run : box11133_12_gram41_left.bind (run row11133Orientation.signs 27 0xb084b0438043b0428490b398b9a7b04380439062b742b34260428490b2a593649264746372634263a243904390627432603240313240) = box11133_12_gram42_run0 :=
  box11133_12_gram42_run0_eq

def box11133_12_gram42 : Tree 12 := .close 27 0xb084b0438043b0428490b398b9a7b04380439062b742b34260428490b2a593649264746372634263a243904390627432603240313240
private theorem box11133_12_gram42_checked : box11133_12_gram42.checkToFrom row11133Orientation.signs (fun _ => false) box11133_12_gram41_left = true :=
  Tree.checkToFrom_close_eq box11133_12_gram42_run (by decide +kernel)

private def box11133_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_12_gram41_right.bind (run row11133Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11133_12_gram43_run0 : Option (Grid 12) := box11133_12_gram43_run0Rows.map Grid.ofRows
private theorem box11133_12_gram43_run0_eq : (box11133_12_gram41_right.bind (run row11133Orientation.signs 3 0x432032644031)) = box11133_12_gram43_run0 := by decide +kernel

private theorem box11133_12_gram43_run : box11133_12_gram41_right.bind (run row11133Orientation.signs 3 0x432032644031) = box11133_12_gram43_run0 :=
  box11133_12_gram43_run0_eq

def box11133_12_gram43 : Tree 12 := .close 3 0x432032644031
private theorem box11133_12_gram43_checked : box11133_12_gram43.checkToFrom row11133Orientation.signs (fun _ => false) box11133_12_gram41_right = true :=
  Tree.checkToFrom_close_eq box11133_12_gram43_run (by decide +kernel)

def box11133_12_gram41 : Tree 12 := .split 4 0x9264726342636031 3 4 (85113871713007) box11133_12_gram42 box11133_12_gram43
private theorem box11133_12_gram41_checked : box11133_12_gram41.checkToFrom row11133Orientation.signs (fun _ => false) box11133_12_gram40_left = true :=
  Tree.checkToFrom_split_eq box11133_12_gram41_run box11133_12_gram41_left_eq box11133_12_gram41_right_eq box11133_12_gram42_checked box11133_12_gram43_checked

private def box11133_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_12_gram40_right.bind (run row11133Orientation.signs 4 0x3120326421434362))).map Grid.toRows)
private def box11133_12_gram44_run0 : Option (Grid 12) := box11133_12_gram44_run0Rows.map Grid.ofRows
private theorem box11133_12_gram44_run0_eq : (box11133_12_gram40_right.bind (run row11133Orientation.signs 4 0x3120326421434362)) = box11133_12_gram44_run0 := by decide +kernel

private theorem box11133_12_gram44_run : box11133_12_gram40_right.bind (run row11133Orientation.signs 4 0x3120326421434362) = box11133_12_gram44_run0 :=
  box11133_12_gram44_run0_eq

def box11133_12_gram44 : Tree 12 := .close 4 0x3120326421434362
private theorem box11133_12_gram44_checked : box11133_12_gram44.checkToFrom row11133Orientation.signs (fun _ => false) box11133_12_gram40_right = true :=
  Tree.checkToFrom_close_eq box11133_12_gram44_run (by decide +kernel)

def box11133_12_gram40 : Tree 12 := .split 6 0x324042639243324093644031 3 6 (91194379029624) box11133_12_gram41 box11133_12_gram44
private theorem box11133_12_gram40_checked : box11133_12_gram40.checkToFrom row11133Orientation.signs (fun _ => false) box11133_12_gram20_right = true :=
  Tree.checkToFrom_split_eq box11133_12_gram40_run box11133_12_gram40_left_eq box11133_12_gram40_right_eq box11133_12_gram41_checked box11133_12_gram44_checked

def box11133_12_gram20 : Tree 12 := .split 0 0x0 3 4 (65605301636824) box11133_12_gram21 box11133_12_gram40
private theorem box11133_12_gram20_checked : box11133_12_gram20.checkToFrom row11133Orientation.signs (fun _ => false) box11133_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box11133_12_gram20_run box11133_12_gram20_left_eq box11133_12_gram20_right_eq box11133_12_gram21_checked box11133_12_gram40_checked

def box11133_12_gram2 : Tree 12 := .split 1 0x3210 3 6 (69658973181235) box11133_12_gram3 box11133_12_gram20
private theorem box11133_12_gram2_checked : box11133_12_gram2.checkToFrom row11133Orientation.signs (fun _ => false) box11133_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box11133_12_gram2_run box11133_12_gram2_left_eq box11133_12_gram2_right_eq box11133_12_gram3_checked box11133_12_gram20_checked

private def box11133_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_12_gram1_right.bind (run row11133Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11133_12_gram45_run0 : Option (Grid 12) := box11133_12_gram45_run0Rows.map Grid.ofRows
private theorem box11133_12_gram45_run0_eq : (box11133_12_gram1_right.bind (run row11133Orientation.signs 1 0x3041)) = box11133_12_gram45_run0 := by decide +kernel

private theorem box11133_12_gram45_run : box11133_12_gram1_right.bind (run row11133Orientation.signs 1 0x3041) = box11133_12_gram45_run0 :=
  box11133_12_gram45_run0_eq

def box11133_12_gram45 : Tree 12 := .close 1 0x3041
private theorem box11133_12_gram45_checked : box11133_12_gram45.checkToFrom row11133Orientation.signs (fun _ => false) box11133_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box11133_12_gram45_run (by decide +kernel)

def box11133_12_gram1 : Tree 12 := .split 0 0x0 3 4 (104622441789191) box11133_12_gram2 box11133_12_gram45
theorem box11133_12_gram1_checked : box11133_12_gram1.checkToFrom row11133Orientation.signs (fun _ => false) box11133_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box11133_12_gram1_run box11133_12_gram1_left_eq box11133_12_gram1_right_eq box11133_12_gram2_checked box11133_12_gram45_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
