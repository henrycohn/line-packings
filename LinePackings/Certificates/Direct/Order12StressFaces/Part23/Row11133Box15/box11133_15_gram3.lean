module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Box15.Bounds

/-! # Gram checks for row 11133 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11133_15_gram3_run : box11133_15_gram2_left.bind (run row11133Orientation.signs 0 0x0) = box11133_15_gram2_left :=
  run_from_zero row11133Orientation.signs 0 box11133_15_gram2_left

private def box11133_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram2_left 0 0 3 4 (67497401150975) false).map Grid.toRows)
private def box11133_15_gram3_left : Option (Grid 12) := box11133_15_gram3_leftRows.map Grid.ofRows
private theorem box11133_15_gram3_left_eq : splitChild? row11133Orientation.signs box11133_15_gram2_left 0 0 3 4 (67497401150975) false = box11133_15_gram3_left := by decide +kernel

private def box11133_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram2_left 0 0 3 4 (67497401150975) true).map Grid.toRows)
private def box11133_15_gram3_right : Option (Grid 12) := box11133_15_gram3_rightRows.map Grid.ofRows
private theorem box11133_15_gram3_right_eq : splitChild? row11133Orientation.signs box11133_15_gram2_left 0 0 3 4 (67497401150975) true = box11133_15_gram3_right := by decide +kernel

private theorem box11133_15_gram4_run : box11133_15_gram3_left.bind (run row11133Orientation.signs 0 0x0) = box11133_15_gram3_left :=
  run_from_zero row11133Orientation.signs 0 box11133_15_gram3_left

private def box11133_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram3_left 0 0 3 6 (50294157267896) false).map Grid.toRows)
private def box11133_15_gram4_left : Option (Grid 12) := box11133_15_gram4_leftRows.map Grid.ofRows
private theorem box11133_15_gram4_left_eq : splitChild? row11133Orientation.signs box11133_15_gram3_left 0 0 3 6 (50294157267896) false = box11133_15_gram4_left := by decide +kernel

private def box11133_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram3_left 0 0 3 6 (50294157267896) true).map Grid.toRows)
private def box11133_15_gram4_right : Option (Grid 12) := box11133_15_gram4_rightRows.map Grid.ofRows
private theorem box11133_15_gram4_right_eq : splitChild? row11133Orientation.signs box11133_15_gram3_left 0 0 3 6 (50294157267896) true = box11133_15_gram4_right := by decide +kernel

private def box11133_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram4_left.bind (run row11133Orientation.signs 7 0xb2a5a29772633260936460436031))).map Grid.toRows)
private def box11133_15_gram5_run0 : Option (Grid 12) := box11133_15_gram5_run0Rows.map Grid.ofRows
private theorem box11133_15_gram5_run0_eq : (box11133_15_gram4_left.bind (run row11133Orientation.signs 7 0xb2a5a29772633260936460436031)) = box11133_15_gram5_run0 := by decide +kernel

private theorem box11133_15_gram5_run : box11133_15_gram4_left.bind (run row11133Orientation.signs 7 0xb2a5a29772633260936460436031) = box11133_15_gram5_run0 :=
  box11133_15_gram5_run0_eq

private def box11133_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram5_run0 0 0 3 4 (48686886552288) false).map Grid.toRows)
private def box11133_15_gram5_left : Option (Grid 12) := box11133_15_gram5_leftRows.map Grid.ofRows
private theorem box11133_15_gram5_left_eq : splitChild? row11133Orientation.signs box11133_15_gram5_run0 0 0 3 4 (48686886552288) false = box11133_15_gram5_left := by decide +kernel

private def box11133_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram5_run0 0 0 3 4 (48686886552288) true).map Grid.toRows)
private def box11133_15_gram5_right : Option (Grid 12) := box11133_15_gram5_rightRows.map Grid.ofRows
private theorem box11133_15_gram5_right_eq : splitChild? row11133Orientation.signs box11133_15_gram5_run0 0 0 3 4 (48686886552288) true = box11133_15_gram5_right := by decide +kernel

private def box11133_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram5_left.bind (run row11133Orientation.signs 32 0xb086b6948694b09484b3b983b943b643864360b2b062b3429031b398b2a5b08484934263b943b643b0439043b642b342b04293413260a2b542634063b243914360313260b39893644263614360434031))).map Grid.toRows)
private def box11133_15_gram6_run0 : Option (Grid 12) := box11133_15_gram6_run0Rows.map Grid.ofRows
private theorem box11133_15_gram6_run0_eq : (box11133_15_gram5_left.bind (run row11133Orientation.signs 32 0xb086b6948694b09484b3b983b943b643864360b2b062b3429031b398b2a5b08484934263b943b643b0439043b642b342b04293413260a2b542634063b243914360313260b39893644263614360434031)) = box11133_15_gram6_run0 := by decide +kernel

private def box11133_15_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram6_run0.bind (run row11133Orientation.signs 8 0xb086b6948694b09484b3b983b943b643))).map Grid.toRows)
private def box11133_15_gram6_run32 : Option (Grid 12) := box11133_15_gram6_run32Rows.map Grid.ofRows
private theorem box11133_15_gram6_run32_eq : (box11133_15_gram6_run0.bind (run row11133Orientation.signs 8 0xb086b6948694b09484b3b983b943b643)) = box11133_15_gram6_run32 := by decide +kernel

private theorem box11133_15_gram6_run : box11133_15_gram5_left.bind (run row11133Orientation.signs 40 0xb086b6948694b09484b3b983b943b643864360b2b062b3429031b398b2a5b08484934263b943b643b0439043b642b342b04293413260a2b542634063b243914360313260b39893644263614360434031) = box11133_15_gram6_run32 :=
  run_from_eq row11133Orientation.signs 32 8 0xb086b6948694b09484b3b983b943b643864360b2b062b3429031b398b2a5b08484934263b943b643b0439043b642b342b04293413260a2b542634063b243914360313260b39893644263614360434031 box11133_15_gram6_run0_eq (box11133_15_gram6_run32_eq)

def box11133_15_gram6 : Tree 12 := .close 40 0xb086b6948694b09484b3b983b943b643864360b2b062b3429031b398b2a5b08484934263b943b643b0439043b642b342b04293413260a2b542634063b243914360313260b39893644263614360434031
private theorem box11133_15_gram6_checked : box11133_15_gram6.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram5_left = true :=
  Tree.checkToFrom_close_eq box11133_15_gram6_run (by decide +kernel)

private def box11133_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram5_right.bind (run row11133Orientation.signs 25 0xb084b4838043b342b0428490b398b2a5a27372634263b943b04390438043b34284903240b398936484939043a34290414031))).map Grid.toRows)
private def box11133_15_gram7_run0 : Option (Grid 12) := box11133_15_gram7_run0Rows.map Grid.ofRows
private theorem box11133_15_gram7_run0_eq : (box11133_15_gram5_right.bind (run row11133Orientation.signs 25 0xb084b4838043b342b0428490b398b2a5a27372634263b943b04390438043b34284903240b398936484939043a34290414031)) = box11133_15_gram7_run0 := by decide +kernel

private theorem box11133_15_gram7_run : box11133_15_gram5_right.bind (run row11133Orientation.signs 25 0xb084b4838043b342b0428490b398b2a5a27372634263b943b04390438043b34284903240b398936484939043a34290414031) = box11133_15_gram7_run0 :=
  box11133_15_gram7_run0_eq

def box11133_15_gram7 : Tree 12 := .close 25 0xb084b4838043b342b0428490b398b2a5a27372634263b943b04390438043b34284903240b398936484939043a34290414031
private theorem box11133_15_gram7_checked : box11133_15_gram7.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram5_right = true :=
  Tree.checkToFrom_close_eq box11133_15_gram7_run (by decide +kernel)

def box11133_15_gram5 : Tree 12 := .split 7 0xb2a5a29772633260936460436031 3 4 (48686886552288) box11133_15_gram6 box11133_15_gram7
private theorem box11133_15_gram5_checked : box11133_15_gram5.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box11133_15_gram5_run box11133_15_gram5_left_eq box11133_15_gram5_right_eq box11133_15_gram6_checked box11133_15_gram7_checked

private theorem box11133_15_gram8_run : box11133_15_gram4_right.bind (run row11133Orientation.signs 0 0x0) = box11133_15_gram4_right :=
  run_from_zero row11133Orientation.signs 0 box11133_15_gram4_right

private def box11133_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram4_right 0 0 3 4 (48686886552288) false).map Grid.toRows)
private def box11133_15_gram8_left : Option (Grid 12) := box11133_15_gram8_leftRows.map Grid.ofRows
private theorem box11133_15_gram8_left_eq : splitChild? row11133Orientation.signs box11133_15_gram4_right 0 0 3 4 (48686886552288) false = box11133_15_gram8_left := by decide +kernel

private def box11133_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram4_right 0 0 3 4 (48686886552288) true).map Grid.toRows)
private def box11133_15_gram8_right : Option (Grid 12) := box11133_15_gram8_rightRows.map Grid.ofRows
private theorem box11133_15_gram8_right_eq : splitChild? row11133Orientation.signs box11133_15_gram4_right 0 0 3 4 (48686886552288) true = box11133_15_gram8_right := by decide +kernel

private def box11133_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram8_left.bind (run row11133Orientation.signs 4 0xb2a5a24361434031))).map Grid.toRows)
private def box11133_15_gram9_run0 : Option (Grid 12) := box11133_15_gram9_run0Rows.map Grid.ofRows
private theorem box11133_15_gram9_run0_eq : (box11133_15_gram8_left.bind (run row11133Orientation.signs 4 0xb2a5a24361434031)) = box11133_15_gram9_run0 := by decide +kernel

private theorem box11133_15_gram9_run : box11133_15_gram8_left.bind (run row11133Orientation.signs 4 0xb2a5a24361434031) = box11133_15_gram9_run0 :=
  box11133_15_gram9_run0_eq

private def box11133_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram9_run0 0 0 3 6 (60503049925043) false).map Grid.toRows)
private def box11133_15_gram9_left : Option (Grid 12) := box11133_15_gram9_leftRows.map Grid.ofRows
private theorem box11133_15_gram9_left_eq : splitChild? row11133Orientation.signs box11133_15_gram9_run0 0 0 3 6 (60503049925043) false = box11133_15_gram9_left := by decide +kernel

private def box11133_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram9_run0 0 0 3 6 (60503049925043) true).map Grid.toRows)
private def box11133_15_gram9_right : Option (Grid 12) := box11133_15_gram9_rightRows.map Grid.ofRows
private theorem box11133_15_gram9_right_eq : splitChild? row11133Orientation.signs box11133_15_gram9_run0 0 0 3 6 (60503049925043) true = box11133_15_gram9_right := by decide +kernel

private def box11133_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram9_left.bind (run row11133Orientation.signs 14 0x326442b3b3423261213032b4b384849342633260b398936460436031))).map Grid.toRows)
private def box11133_15_gram10_run0 : Option (Grid 12) := box11133_15_gram10_run0Rows.map Grid.ofRows
private theorem box11133_15_gram10_run0_eq : (box11133_15_gram9_left.bind (run row11133Orientation.signs 14 0x326442b3b3423261213032b4b384849342633260b398936460436031)) = box11133_15_gram10_run0 := by decide +kernel

private theorem box11133_15_gram10_run : box11133_15_gram9_left.bind (run row11133Orientation.signs 14 0x326442b3b3423261213032b4b384849342633260b398936460436031) = box11133_15_gram10_run0 :=
  box11133_15_gram10_run0_eq

def box11133_15_gram10 : Tree 12 := .close 14 0x326442b3b3423261213032b4b384849342633260b398936460436031
private theorem box11133_15_gram10_checked : box11133_15_gram10.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram9_left = true :=
  Tree.checkToFrom_close_eq box11133_15_gram10_run (by decide +kernel)

private def box11133_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram9_right.bind (run row11133Orientation.signs 6 0x326060316194914393646043))).map Grid.toRows)
private def box11133_15_gram11_run0 : Option (Grid 12) := box11133_15_gram11_run0Rows.map Grid.ofRows
private theorem box11133_15_gram11_run0_eq : (box11133_15_gram9_right.bind (run row11133Orientation.signs 6 0x326060316194914393646043)) = box11133_15_gram11_run0 := by decide +kernel

private theorem box11133_15_gram11_run : box11133_15_gram9_right.bind (run row11133Orientation.signs 6 0x326060316194914393646043) = box11133_15_gram11_run0 :=
  box11133_15_gram11_run0_eq

private def box11133_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram11_run0 0 0 3 4 (39281629252945) false).map Grid.toRows)
private def box11133_15_gram11_left : Option (Grid 12) := box11133_15_gram11_leftRows.map Grid.ofRows
private theorem box11133_15_gram11_left_eq : splitChild? row11133Orientation.signs box11133_15_gram11_run0 0 0 3 4 (39281629252945) false = box11133_15_gram11_left := by decide +kernel

private def box11133_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram11_run0 0 0 3 4 (39281629252945) true).map Grid.toRows)
private def box11133_15_gram11_right : Option (Grid 12) := box11133_15_gram11_rightRows.map Grid.ofRows
private theorem box11133_15_gram11_right_eq : splitChild? row11133Orientation.signs box11133_15_gram11_run0 0 0 3 4 (39281629252945) true = box11133_15_gram11_right := by decide +kernel

private def box11133_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram11_left.bind (run row11133Orientation.signs 13 0xb3848493b483b3423260b398b2a5936484934263a24360434031))).map Grid.toRows)
private def box11133_15_gram12_run0 : Option (Grid 12) := box11133_15_gram12_run0Rows.map Grid.ofRows
private theorem box11133_15_gram12_run0_eq : (box11133_15_gram11_left.bind (run row11133Orientation.signs 13 0xb3848493b483b3423260b398b2a5936484934263a24360434031)) = box11133_15_gram12_run0 := by decide +kernel

private theorem box11133_15_gram12_run : box11133_15_gram11_left.bind (run row11133Orientation.signs 13 0xb3848493b483b3423260b398b2a5936484934263a24360434031) = box11133_15_gram12_run0 :=
  box11133_15_gram12_run0_eq

def box11133_15_gram12 : Tree 12 := .close 13 0xb3848493b483b3423260b398b2a5936484934263a24360434031
private theorem box11133_15_gram12_checked : box11133_15_gram12.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram11_left = true :=
  Tree.checkToFrom_close_eq box11133_15_gram12_run (by decide +kernel)

private def box11133_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram11_right.bind (run row11133Orientation.signs 6 0xb3848493b342324093644031))).map Grid.toRows)
private def box11133_15_gram13_run0 : Option (Grid 12) := box11133_15_gram13_run0Rows.map Grid.ofRows
private theorem box11133_15_gram13_run0_eq : (box11133_15_gram11_right.bind (run row11133Orientation.signs 6 0xb3848493b342324093644031)) = box11133_15_gram13_run0 := by decide +kernel

private theorem box11133_15_gram13_run : box11133_15_gram11_right.bind (run row11133Orientation.signs 6 0xb3848493b342324093644031) = box11133_15_gram13_run0 :=
  box11133_15_gram13_run0_eq

def box11133_15_gram13 : Tree 12 := .close 6 0xb3848493b342324093644031
private theorem box11133_15_gram13_checked : box11133_15_gram13.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram11_right = true :=
  Tree.checkToFrom_close_eq box11133_15_gram13_run (by decide +kernel)

def box11133_15_gram11 : Tree 12 := .split 6 0x326060316194914393646043 3 4 (39281629252945) box11133_15_gram12 box11133_15_gram13
private theorem box11133_15_gram11_checked : box11133_15_gram11.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram9_right = true :=
  Tree.checkToFrom_split_eq box11133_15_gram11_run box11133_15_gram11_left_eq box11133_15_gram11_right_eq box11133_15_gram12_checked box11133_15_gram13_checked

def box11133_15_gram9 : Tree 12 := .split 4 0xb2a5a24361434031 3 6 (60503049925043) box11133_15_gram10 box11133_15_gram11
private theorem box11133_15_gram9_checked : box11133_15_gram9.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram8_left = true :=
  Tree.checkToFrom_split_eq box11133_15_gram9_run box11133_15_gram9_left_eq box11133_15_gram9_right_eq box11133_15_gram10_checked box11133_15_gram11_checked

private def box11133_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram8_right.bind (run row11133Orientation.signs 16 0x804384908043849080438490b0439043b3423240b398b2a59364a24390414031))).map Grid.toRows)
private def box11133_15_gram14_run0 : Option (Grid 12) := box11133_15_gram14_run0Rows.map Grid.ofRows
private theorem box11133_15_gram14_run0_eq : (box11133_15_gram8_right.bind (run row11133Orientation.signs 16 0x804384908043849080438490b0439043b3423240b398b2a59364a24390414031)) = box11133_15_gram14_run0 := by decide +kernel

private theorem box11133_15_gram14_run : box11133_15_gram8_right.bind (run row11133Orientation.signs 16 0x804384908043849080438490b0439043b3423240b398b2a59364a24390414031) = box11133_15_gram14_run0 :=
  box11133_15_gram14_run0_eq

private def box11133_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram14_run0 0 0 3 6 (60503049925043) false).map Grid.toRows)
private def box11133_15_gram14_left : Option (Grid 12) := box11133_15_gram14_leftRows.map Grid.ofRows
private theorem box11133_15_gram14_left_eq : splitChild? row11133Orientation.signs box11133_15_gram14_run0 0 0 3 6 (60503049925043) false = box11133_15_gram14_left := by decide +kernel

private def box11133_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram14_run0 0 0 3 6 (60503049925043) true).map Grid.toRows)
private def box11133_15_gram14_right : Option (Grid 12) := box11133_15_gram14_rightRows.map Grid.ofRows
private theorem box11133_15_gram14_right_eq : splitChild? row11133Orientation.signs box11133_15_gram14_run0 0 0 3 6 (60503049925043) true = box11133_15_gram14_right := by decide +kernel

private def box11133_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram14_left.bind (run row11133Orientation.signs 14 0x431043b840b8b398b943b0438043b342b04284903240b39893644263))).map Grid.toRows)
private def box11133_15_gram15_run0 : Option (Grid 12) := box11133_15_gram15_run0Rows.map Grid.ofRows
private theorem box11133_15_gram15_run0_eq : (box11133_15_gram14_left.bind (run row11133Orientation.signs 14 0x431043b840b8b398b943b0438043b342b04284903240b39893644263)) = box11133_15_gram15_run0 := by decide +kernel

private theorem box11133_15_gram15_run : box11133_15_gram14_left.bind (run row11133Orientation.signs 14 0x431043b840b8b398b943b0438043b342b04284903240b39893644263) = box11133_15_gram15_run0 :=
  box11133_15_gram15_run0_eq

def box11133_15_gram15 : Tree 12 := .close 14 0x431043b840b8b398b943b0438043b342b04284903240b39893644263
private theorem box11133_15_gram15_checked : box11133_15_gram15.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram14_left = true :=
  Tree.checkToFrom_close_eq box11133_15_gram15_run (by decide +kernel)

private def box11133_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram14_right.bind (run row11133Orientation.signs 10 0xb2a5a24384904263804384903240426380438490))).map Grid.toRows)
private def box11133_15_gram16_run0 : Option (Grid 12) := box11133_15_gram16_run0Rows.map Grid.ofRows
private theorem box11133_15_gram16_run0_eq : (box11133_15_gram14_right.bind (run row11133Orientation.signs 10 0xb2a5a24384904263804384903240426380438490)) = box11133_15_gram16_run0 := by decide +kernel

private theorem box11133_15_gram16_run : box11133_15_gram14_right.bind (run row11133Orientation.signs 10 0xb2a5a24384904263804384903240426380438490) = box11133_15_gram16_run0 :=
  box11133_15_gram16_run0_eq

private def box11133_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram16_run0 0 0 3 4 (58092143851631) false).map Grid.toRows)
private def box11133_15_gram16_left : Option (Grid 12) := box11133_15_gram16_leftRows.map Grid.ofRows
private theorem box11133_15_gram16_left_eq : splitChild? row11133Orientation.signs box11133_15_gram16_run0 0 0 3 4 (58092143851631) false = box11133_15_gram16_left := by decide +kernel

private def box11133_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram16_run0 0 0 3 4 (58092143851631) true).map Grid.toRows)
private def box11133_15_gram16_right : Option (Grid 12) := box11133_15_gram16_rightRows.map Grid.ofRows
private theorem box11133_15_gram16_right_eq : splitChild? row11133Orientation.signs box11133_15_gram16_run0 0 0 3 4 (58092143851631) true = box11133_15_gram16_right := by decide +kernel

private def box11133_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram16_left.bind (run row11133Orientation.signs 7 0x431040b8b084b0438043b0424031))).map Grid.toRows)
private def box11133_15_gram17_run0 : Option (Grid 12) := box11133_15_gram17_run0Rows.map Grid.ofRows
private theorem box11133_15_gram17_run0_eq : (box11133_15_gram16_left.bind (run row11133Orientation.signs 7 0x431040b8b084b0438043b0424031)) = box11133_15_gram17_run0 := by decide +kernel

private theorem box11133_15_gram17_run : box11133_15_gram16_left.bind (run row11133Orientation.signs 7 0x431040b8b084b0438043b0424031) = box11133_15_gram17_run0 :=
  box11133_15_gram17_run0_eq

def box11133_15_gram17 : Tree 12 := .close 7 0x431040b8b084b0438043b0424031
private theorem box11133_15_gram17_checked : box11133_15_gram17.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram16_left = true :=
  Tree.checkToFrom_close_eq box11133_15_gram17_run (by decide +kernel)

private def box11133_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram16_right.bind (run row11133Orientation.signs 6 0x40b880b4b0438043b0424031))).map Grid.toRows)
private def box11133_15_gram18_run0 : Option (Grid 12) := box11133_15_gram18_run0Rows.map Grid.ofRows
private theorem box11133_15_gram18_run0_eq : (box11133_15_gram16_right.bind (run row11133Orientation.signs 6 0x40b880b4b0438043b0424031)) = box11133_15_gram18_run0 := by decide +kernel

private theorem box11133_15_gram18_run : box11133_15_gram16_right.bind (run row11133Orientation.signs 6 0x40b880b4b0438043b0424031) = box11133_15_gram18_run0 :=
  box11133_15_gram18_run0_eq

def box11133_15_gram18 : Tree 12 := .close 6 0x40b880b4b0438043b0424031
private theorem box11133_15_gram18_checked : box11133_15_gram18.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram16_right = true :=
  Tree.checkToFrom_close_eq box11133_15_gram18_run (by decide +kernel)

def box11133_15_gram16 : Tree 12 := .split 10 0xb2a5a24384904263804384903240426380438490 3 4 (58092143851631) box11133_15_gram17 box11133_15_gram18
private theorem box11133_15_gram16_checked : box11133_15_gram16.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram14_right = true :=
  Tree.checkToFrom_split_eq box11133_15_gram16_run box11133_15_gram16_left_eq box11133_15_gram16_right_eq box11133_15_gram17_checked box11133_15_gram18_checked

def box11133_15_gram14 : Tree 12 := .split 16 0x804384908043849080438490b0439043b3423240b398b2a59364a24390414031 3 6 (60503049925043) box11133_15_gram15 box11133_15_gram16
private theorem box11133_15_gram14_checked : box11133_15_gram14.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram8_right = true :=
  Tree.checkToFrom_split_eq box11133_15_gram14_run box11133_15_gram14_left_eq box11133_15_gram14_right_eq box11133_15_gram15_checked box11133_15_gram16_checked

def box11133_15_gram8 : Tree 12 := .split 0 0x0 3 4 (48686886552288) box11133_15_gram9 box11133_15_gram14
private theorem box11133_15_gram8_checked : box11133_15_gram8.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box11133_15_gram8_run box11133_15_gram8_left_eq box11133_15_gram8_right_eq box11133_15_gram9_checked box11133_15_gram14_checked

def box11133_15_gram4 : Tree 12 := .split 0 0x0 3 6 (50294157267896) box11133_15_gram5 box11133_15_gram8
private theorem box11133_15_gram4_checked : box11133_15_gram4.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram3_left = true :=
  Tree.checkToFrom_split_eq box11133_15_gram4_run box11133_15_gram4_left_eq box11133_15_gram4_right_eq box11133_15_gram5_checked box11133_15_gram8_checked

private def box11133_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram3_right.bind (run row11133Orientation.signs 3 0x3240a3424031))).map Grid.toRows)
private def box11133_15_gram19_run0 : Option (Grid 12) := box11133_15_gram19_run0Rows.map Grid.ofRows
private theorem box11133_15_gram19_run0_eq : (box11133_15_gram3_right.bind (run row11133Orientation.signs 3 0x3240a3424031)) = box11133_15_gram19_run0 := by decide +kernel

private theorem box11133_15_gram19_run : box11133_15_gram3_right.bind (run row11133Orientation.signs 3 0x3240a3424031) = box11133_15_gram19_run0 :=
  box11133_15_gram19_run0_eq

private def box11133_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram19_run0 0 0 3 6 (50294157267896) false).map Grid.toRows)
private def box11133_15_gram19_left : Option (Grid 12) := box11133_15_gram19_leftRows.map Grid.ofRows
private theorem box11133_15_gram19_left_eq : splitChild? row11133Orientation.signs box11133_15_gram19_run0 0 0 3 6 (50294157267896) false = box11133_15_gram19_left := by decide +kernel

private def box11133_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram19_run0 0 0 3 6 (50294157267896) true).map Grid.toRows)
private def box11133_15_gram19_right : Option (Grid 12) := box11133_15_gram19_rightRows.map Grid.ofRows
private theorem box11133_15_gram19_right_eq : splitChild? row11133Orientation.signs box11133_15_gram19_run0 0 0 3 6 (50294157267896) true = box11133_15_gram19_right := by decide +kernel

private def box11133_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram19_left.bind (run row11133Orientation.signs 10 0xa376a276a632a37674a2a6329364a673a2737263))).map Grid.toRows)
private def box11133_15_gram20_run0 : Option (Grid 12) := box11133_15_gram20_run0Rows.map Grid.ofRows
private theorem box11133_15_gram20_run0_eq : (box11133_15_gram19_left.bind (run row11133Orientation.signs 10 0xa376a276a632a37674a2a6329364a673a2737263)) = box11133_15_gram20_run0 := by decide +kernel

private theorem box11133_15_gram20_run : box11133_15_gram19_left.bind (run row11133Orientation.signs 10 0xa376a276a632a37674a2a6329364a673a2737263) = box11133_15_gram20_run0 :=
  box11133_15_gram20_run0_eq

private def box11133_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram20_run0 0 0 3 4 (86307915749661) false).map Grid.toRows)
private def box11133_15_gram20_left : Option (Grid 12) := box11133_15_gram20_leftRows.map Grid.ofRows
private theorem box11133_15_gram20_left_eq : splitChild? row11133Orientation.signs box11133_15_gram20_run0 0 0 3 4 (86307915749661) false = box11133_15_gram20_left := by decide +kernel

private def box11133_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram20_run0 0 0 3 4 (86307915749661) true).map Grid.toRows)
private def box11133_15_gram20_right : Option (Grid 12) := box11133_15_gram20_rightRows.map Grid.ofRows
private theorem box11133_15_gram20_right_eq : splitChild? row11133Orientation.signs box11133_15_gram20_run0 0 0 3 4 (86307915749661) true = box11133_15_gram20_right := by decide +kernel

private def box11133_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram20_left.bind (run row11133Orientation.signs 17 0xb0848043b0428490b04390438043b342849084a9b398b2a5a9649364904390414031))).map Grid.toRows)
private def box11133_15_gram21_run0 : Option (Grid 12) := box11133_15_gram21_run0Rows.map Grid.ofRows
private theorem box11133_15_gram21_run0_eq : (box11133_15_gram20_left.bind (run row11133Orientation.signs 17 0xb0848043b0428490b04390438043b342849084a9b398b2a5a9649364904390414031)) = box11133_15_gram21_run0 := by decide +kernel

private theorem box11133_15_gram21_run : box11133_15_gram20_left.bind (run row11133Orientation.signs 17 0xb0848043b0428490b04390438043b342849084a9b398b2a5a9649364904390414031) = box11133_15_gram21_run0 :=
  box11133_15_gram21_run0_eq

def box11133_15_gram21 : Tree 12 := .close 17 0xb0848043b0428490b04390438043b342849084a9b398b2a5a9649364904390414031
private theorem box11133_15_gram21_checked : box11133_15_gram21.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram20_left = true :=
  Tree.checkToFrom_close_eq box11133_15_gram21_run (by decide +kernel)

private def box11133_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram20_right.bind (run row11133Orientation.signs 31 0x312032bab398b9a7a376a276b2a5a9649764b754a673a2637263214374a2b3a2a632324054a75476a376a276b2a59364a67374637263a342a63240313240))).map Grid.toRows)
private def box11133_15_gram22_run0 : Option (Grid 12) := box11133_15_gram22_run0Rows.map Grid.ofRows
private theorem box11133_15_gram22_run0_eq : (box11133_15_gram20_right.bind (run row11133Orientation.signs 31 0x312032bab398b9a7a376a276b2a5a9649764b754a673a2637263214374a2b3a2a632324054a75476a376a276b2a59364a67374637263a342a63240313240)) = box11133_15_gram22_run0 := by decide +kernel

private theorem box11133_15_gram22_run : box11133_15_gram20_right.bind (run row11133Orientation.signs 31 0x312032bab398b9a7a376a276b2a5a9649764b754a673a2637263214374a2b3a2a632324054a75476a376a276b2a59364a67374637263a342a63240313240) = box11133_15_gram22_run0 :=
  box11133_15_gram22_run0_eq

def box11133_15_gram22 : Tree 12 := .close 31 0x312032bab398b9a7a376a276b2a5a9649764b754a673a2637263214374a2b3a2a632324054a75476a376a276b2a59364a67374637263a342a63240313240
private theorem box11133_15_gram22_checked : box11133_15_gram22.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram20_right = true :=
  Tree.checkToFrom_close_eq box11133_15_gram22_run (by decide +kernel)

def box11133_15_gram20 : Tree 12 := .split 10 0xa376a276a632a37674a2a6329364a673a2737263 3 4 (86307915749661) box11133_15_gram21 box11133_15_gram22
private theorem box11133_15_gram20_checked : box11133_15_gram20.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram19_left = true :=
  Tree.checkToFrom_split_eq box11133_15_gram20_run box11133_15_gram20_left_eq box11133_15_gram20_right_eq box11133_15_gram21_checked box11133_15_gram22_checked

private def box11133_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram19_right.bind (run row11133Orientation.signs 3 0xb2a59364a263))).map Grid.toRows)
private def box11133_15_gram23_run0 : Option (Grid 12) := box11133_15_gram23_run0Rows.map Grid.ofRows
private theorem box11133_15_gram23_run0_eq : (box11133_15_gram19_right.bind (run row11133Orientation.signs 3 0xb2a59364a263)) = box11133_15_gram23_run0 := by decide +kernel

private theorem box11133_15_gram23_run : box11133_15_gram19_right.bind (run row11133Orientation.signs 3 0xb2a59364a263) = box11133_15_gram23_run0 :=
  box11133_15_gram23_run0_eq

private def box11133_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram23_run0 0 0 3 4 (86307915749661) false).map Grid.toRows)
private def box11133_15_gram23_left : Option (Grid 12) := box11133_15_gram23_leftRows.map Grid.ofRows
private theorem box11133_15_gram23_left_eq : splitChild? row11133Orientation.signs box11133_15_gram23_run0 0 0 3 4 (86307915749661) false = box11133_15_gram23_left := by decide +kernel

private def box11133_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram23_run0 0 0 3 4 (86307915749661) true).map Grid.toRows)
private def box11133_15_gram23_right : Option (Grid 12) := box11133_15_gram23_rightRows.map Grid.ofRows
private theorem box11133_15_gram23_right_eq : splitChild? row11133Orientation.signs box11133_15_gram23_run0 0 0 3 4 (86307915749661) true = box11133_15_gram23_right := by decide +kernel

private def box11133_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram23_left.bind (run row11133Orientation.signs 6 0x324074a27263426340313240))).map Grid.toRows)
private def box11133_15_gram24_run0 : Option (Grid 12) := box11133_15_gram24_run0Rows.map Grid.ofRows
private theorem box11133_15_gram24_run0_eq : (box11133_15_gram23_left.bind (run row11133Orientation.signs 6 0x324074a27263426340313240)) = box11133_15_gram24_run0 := by decide +kernel

private theorem box11133_15_gram24_run : box11133_15_gram23_left.bind (run row11133Orientation.signs 6 0x324074a27263426340313240) = box11133_15_gram24_run0 :=
  box11133_15_gram24_run0_eq

private def box11133_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram24_run0 0 0 3 6 (60503049925043) false).map Grid.toRows)
private def box11133_15_gram24_left : Option (Grid 12) := box11133_15_gram24_leftRows.map Grid.ofRows
private theorem box11133_15_gram24_left_eq : splitChild? row11133Orientation.signs box11133_15_gram24_run0 0 0 3 6 (60503049925043) false = box11133_15_gram24_left := by decide +kernel

private def box11133_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram24_run0 0 0 3 6 (60503049925043) true).map Grid.toRows)
private def box11133_15_gram24_right : Option (Grid 12) := box11133_15_gram24_rightRows.map Grid.ofRows
private theorem box11133_15_gram24_right_eq : splitChild? row11133Orientation.signs box11133_15_gram24_run0 0 0 3 6 (60503049925043) true = box11133_15_gram24_right := by decide +kernel

private def box11133_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram24_left.bind (run row11133Orientation.signs 25 0xb653b6435362b6326532324053bab398b9a7b6a7a964b6435362b742b342a342a632b2a5a674a27497649364746372634263))).map Grid.toRows)
private def box11133_15_gram25_run0 : Option (Grid 12) := box11133_15_gram25_run0Rows.map Grid.ofRows
private theorem box11133_15_gram25_run0_eq : (box11133_15_gram24_left.bind (run row11133Orientation.signs 25 0xb653b6435362b6326532324053bab398b9a7b6a7a964b6435362b742b342a342a632b2a5a674a27497649364746372634263)) = box11133_15_gram25_run0 := by decide +kernel

private theorem box11133_15_gram25_run : box11133_15_gram24_left.bind (run row11133Orientation.signs 25 0xb653b6435362b6326532324053bab398b9a7b6a7a964b6435362b742b342a342a632b2a5a674a27497649364746372634263) = box11133_15_gram25_run0 :=
  box11133_15_gram25_run0_eq

def box11133_15_gram25 : Tree 12 := .close 25 0xb653b6435362b6326532324053bab398b9a7b6a7a964b6435362b742b342a342a632b2a5a674a27497649364746372634263
private theorem box11133_15_gram25_checked : box11133_15_gram25.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram24_left = true :=
  Tree.checkToFrom_close_eq box11133_15_gram25_run (by decide +kernel)

private def box11133_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram24_right.bind (run row11133Orientation.signs 20 0xb253b24353626532324053bab398b9a7a964b742b342a632b2a5976493647463a26372634263a643))).map Grid.toRows)
private def box11133_15_gram26_run0 : Option (Grid 12) := box11133_15_gram26_run0Rows.map Grid.ofRows
private theorem box11133_15_gram26_run0_eq : (box11133_15_gram24_right.bind (run row11133Orientation.signs 20 0xb253b24353626532324053bab398b9a7a964b742b342a632b2a5976493647463a26372634263a643)) = box11133_15_gram26_run0 := by decide +kernel

private theorem box11133_15_gram26_run : box11133_15_gram24_right.bind (run row11133Orientation.signs 20 0xb253b24353626532324053bab398b9a7a964b742b342a632b2a5976493647463a26372634263a643) = box11133_15_gram26_run0 :=
  box11133_15_gram26_run0_eq

def box11133_15_gram26 : Tree 12 := .close 20 0xb253b24353626532324053bab398b9a7a964b742b342a632b2a5976493647463a26372634263a643
private theorem box11133_15_gram26_checked : box11133_15_gram26.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram24_right = true :=
  Tree.checkToFrom_close_eq box11133_15_gram26_run (by decide +kernel)

def box11133_15_gram24 : Tree 12 := .split 6 0x324074a27263426340313240 3 6 (60503049925043) box11133_15_gram25 box11133_15_gram26
private theorem box11133_15_gram24_checked : box11133_15_gram24.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram23_left = true :=
  Tree.checkToFrom_split_eq box11133_15_gram24_run box11133_15_gram24_left_eq box11133_15_gram24_right_eq box11133_15_gram25_checked box11133_15_gram26_checked

private def box11133_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram23_right.bind (run row11133Orientation.signs 32 0x30b8b398b3a580b4b084b964b483b0438043a3b293625362b042b632653284b08490324053bab398b9a7b6a7a9649264a2634263b643b043804393629062b742b342a342b0426042a63284903240b398b9a7b2a560a4a9649264b7545463a26372634263904374a2936253629062a342a042a632653260313240743053a793649264a263726342637063a64392436143b043a04360435362b342a342603240313240))).map Grid.toRows)
private def box11133_15_gram27_run0 : Option (Grid 12) := box11133_15_gram27_run0Rows.map Grid.ofRows
private theorem box11133_15_gram27_run0_eq : (box11133_15_gram23_right.bind (run row11133Orientation.signs 32 0x30b8b398b3a580b4b084b964b483b0438043a3b293625362b042b632653284b08490324053bab398b9a7b6a7a9649264a2634263b643b043804393629062b742b342a342b0426042a63284903240b398b9a7b2a560a4a9649264b7545463a26372634263904374a2936253629062a342a042a632653260313240743053a793649264a263726342637063a64392436143b043a04360435362b342a342603240313240)) = box11133_15_gram27_run0 := by decide +kernel

private def box11133_15_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram27_run0.bind (run row11133Orientation.signs 32 0x30b8b398b3a580b4b084b964b483b0438043a3b293625362b042b632653284b08490324053bab398b9a7b6a7a9649264a2634263b643b043804393629062b742b342a342b0426042a63284903240b398b9a7b2a560a4a9649264b7545463a2637263))).map Grid.toRows)
private def box11133_15_gram27_run32 : Option (Grid 12) := box11133_15_gram27_run32Rows.map Grid.ofRows
private theorem box11133_15_gram27_run32_eq : (box11133_15_gram27_run0.bind (run row11133Orientation.signs 32 0x30b8b398b3a580b4b084b964b483b0438043a3b293625362b042b632653284b08490324053bab398b9a7b6a7a9649264a2634263b643b043804393629062b742b342a342b0426042a63284903240b398b9a7b2a560a4a9649264b7545463a2637263)) = box11133_15_gram27_run32 := by decide +kernel

private def box11133_15_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram27_run32.bind (run row11133Orientation.signs 17 0x30b8b398b3a580b4b084b964b483b0438043a3b293625362b042b632653284b08490))).map Grid.toRows)
private def box11133_15_gram27_run64 : Option (Grid 12) := box11133_15_gram27_run64Rows.map Grid.ofRows
private theorem box11133_15_gram27_run64_eq : (box11133_15_gram27_run32.bind (run row11133Orientation.signs 17 0x30b8b398b3a580b4b084b964b483b0438043a3b293625362b042b632653284b08490)) = box11133_15_gram27_run64 := by decide +kernel

private theorem box11133_15_gram27_run : box11133_15_gram23_right.bind (run row11133Orientation.signs 81 0x30b8b398b3a580b4b084b964b483b0438043a3b293625362b042b632653284b08490324053bab398b9a7b6a7a9649264a2634263b643b043804393629062b742b342a342b0426042a63284903240b398b9a7b2a560a4a9649264b7545463a26372634263904374a2936253629062a342a042a632653260313240743053a793649264a263726342637063a64392436143b043a04360435362b342a342603240313240) = box11133_15_gram27_run64 :=
  run_from_eq row11133Orientation.signs 32 49 0x30b8b398b3a580b4b084b964b483b0438043a3b293625362b042b632653284b08490324053bab398b9a7b6a7a9649264a2634263b643b043804393629062b742b342a342b0426042a63284903240b398b9a7b2a560a4a9649264b7545463a26372634263904374a2936253629062a342a042a632653260313240743053a793649264a263726342637063a64392436143b043a04360435362b342a342603240313240 box11133_15_gram27_run0_eq (run_from_eq row11133Orientation.signs 32 17 0x30b8b398b3a580b4b084b964b483b0438043a3b293625362b042b632653284b08490324053bab398b9a7b6a7a9649264a2634263b643b043804393629062b742b342a342b0426042a63284903240b398b9a7b2a560a4a9649264b7545463a2637263 box11133_15_gram27_run32_eq (box11133_15_gram27_run64_eq))

def box11133_15_gram27 : Tree 12 := .close 81 0x30b8b398b3a580b4b084b964b483b0438043a3b293625362b042b632653284b08490324053bab398b9a7b6a7a9649264a2634263b643b043804393629062b742b342a342b0426042a63284903240b398b9a7b2a560a4a9649264b7545463a26372634263904374a2936253629062a342a042a632653260313240743053a793649264a263726342637063a64392436143b043a04360435362b342a342603240313240
private theorem box11133_15_gram27_checked : box11133_15_gram27.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram23_right = true :=
  Tree.checkToFrom_close_eq box11133_15_gram27_run (by decide +kernel)

def box11133_15_gram23 : Tree 12 := .split 3 0xb2a59364a263 3 4 (86307915749661) box11133_15_gram24 box11133_15_gram27
private theorem box11133_15_gram23_checked : box11133_15_gram23.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram19_right = true :=
  Tree.checkToFrom_split_eq box11133_15_gram23_run box11133_15_gram23_left_eq box11133_15_gram23_right_eq box11133_15_gram24_checked box11133_15_gram27_checked

def box11133_15_gram19 : Tree 12 := .split 3 0x3240a3424031 3 6 (50294157267896) box11133_15_gram20 box11133_15_gram23
private theorem box11133_15_gram19_checked : box11133_15_gram19.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box11133_15_gram19_run box11133_15_gram19_left_eq box11133_15_gram19_right_eq box11133_15_gram20_checked box11133_15_gram23_checked

def box11133_15_gram3 : Tree 12 := .split 0 0x0 3 4 (67497401150975) box11133_15_gram4 box11133_15_gram19
theorem box11133_15_gram3_checked : box11133_15_gram3.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box11133_15_gram3_run box11133_15_gram3_left_eq box11133_15_gram3_right_eq box11133_15_gram4_checked box11133_15_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
