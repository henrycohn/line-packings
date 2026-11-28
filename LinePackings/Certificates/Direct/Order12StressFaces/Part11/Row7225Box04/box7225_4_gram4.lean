module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box04.Bounds

/-! # Gram checks for row 7225 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box7225_4_gram4_run : box7225_4_gram2_right.bind (run row7225Orientation.signs 0 0x0) = box7225_4_gram2_right :=
  run_from_zero row7225Orientation.signs 0 box7225_4_gram2_right

private def box7225_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_4_gram2_right 0 0 0 5 (95614160328788) false).map Grid.toRows)
private def box7225_4_gram4_left : Option (Grid 12) := box7225_4_gram4_leftRows.map Grid.ofRows
private theorem box7225_4_gram4_left_eq : splitChild? row7225Orientation.signs box7225_4_gram2_right 0 0 0 5 (95614160328788) false = box7225_4_gram4_left := by decide +kernel

private def box7225_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_4_gram2_right 0 0 0 5 (95614160328788) true).map Grid.toRows)
private def box7225_4_gram4_right : Option (Grid 12) := box7225_4_gram4_rightRows.map Grid.ofRows
private theorem box7225_4_gram4_right_eq : splitChild? row7225Orientation.signs box7225_4_gram2_right 0 0 0 5 (95614160328788) true = box7225_4_gram4_right := by decide +kernel

private def box7225_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_4_gram4_left.bind (run row7225Orientation.signs 2 0x65805120))).map Grid.toRows)
private def box7225_4_gram5_run0 : Option (Grid 12) := box7225_4_gram5_run0Rows.map Grid.ofRows
private theorem box7225_4_gram5_run0_eq : (box7225_4_gram4_left.bind (run row7225Orientation.signs 2 0x65805120)) = box7225_4_gram5_run0 := by decide +kernel

private theorem box7225_4_gram5_run : box7225_4_gram4_left.bind (run row7225Orientation.signs 2 0x65805120) = box7225_4_gram5_run0 :=
  box7225_4_gram5_run0_eq

private def box7225_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_4_gram5_run0 0 0 3 5 (-64837470614227) false).map Grid.toRows)
private def box7225_4_gram5_left : Option (Grid 12) := box7225_4_gram5_leftRows.map Grid.ofRows
private theorem box7225_4_gram5_left_eq : splitChild? row7225Orientation.signs box7225_4_gram5_run0 0 0 3 5 (-64837470614227) false = box7225_4_gram5_left := by decide +kernel

private def box7225_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_4_gram5_run0 0 0 3 5 (-64837470614227) true).map Grid.toRows)
private def box7225_4_gram5_right : Option (Grid 12) := box7225_4_gram5_rightRows.map Grid.ofRows
private theorem box7225_4_gram5_right_eq : splitChild? row7225Orientation.signs box7225_4_gram5_run0 0 0 3 5 (-64837470614227) true = box7225_4_gram5_right := by decide +kernel

private def box7225_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_4_gram5_left.bind (run row7225Orientation.signs 7 0x8650508660858065652151835163))).map Grid.toRows)
private def box7225_4_gram6_run0 : Option (Grid 12) := box7225_4_gram6_run0Rows.map Grid.ofRows
private theorem box7225_4_gram6_run0_eq : (box7225_4_gram5_left.bind (run row7225Orientation.signs 7 0x8650508660858065652151835163)) = box7225_4_gram6_run0 := by decide +kernel

private theorem box7225_4_gram6_run : box7225_4_gram5_left.bind (run row7225Orientation.signs 7 0x8650508660858065652151835163) = box7225_4_gram6_run0 :=
  box7225_4_gram6_run0_eq

def box7225_4_gram6 : Tree 12 := .close 7 0x8650508660858065652151835163
private theorem box7225_4_gram6_checked : box7225_4_gram6.checkToFrom row7225Orientation.signs (fun _ => false) box7225_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box7225_4_gram6_run (by decide +kernel)

private def box7225_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_4_gram5_right.bind (run row7225Orientation.signs 1 0x5183))).map Grid.toRows)
private def box7225_4_gram7_run0 : Option (Grid 12) := box7225_4_gram7_run0Rows.map Grid.ofRows
private theorem box7225_4_gram7_run0_eq : (box7225_4_gram5_right.bind (run row7225Orientation.signs 1 0x5183)) = box7225_4_gram7_run0 := by decide +kernel

private theorem box7225_4_gram7_run : box7225_4_gram5_right.bind (run row7225Orientation.signs 1 0x5183) = box7225_4_gram7_run0 :=
  box7225_4_gram7_run0_eq

private def box7225_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_4_gram7_run0 0 0 3 10 (-63780891942564) false).map Grid.toRows)
private def box7225_4_gram7_left : Option (Grid 12) := box7225_4_gram7_leftRows.map Grid.ofRows
private theorem box7225_4_gram7_left_eq : splitChild? row7225Orientation.signs box7225_4_gram7_run0 0 0 3 10 (-63780891942564) false = box7225_4_gram7_left := by decide +kernel

private def box7225_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_4_gram7_run0 0 0 3 10 (-63780891942564) true).map Grid.toRows)
private def box7225_4_gram7_right : Option (Grid 12) := box7225_4_gram7_rightRows.map Grid.ofRows
private theorem box7225_4_gram7_right_eq : splitChild? row7225Orientation.signs box7225_4_gram7_run0 0 0 3 10 (-63780891942564) true = box7225_4_gram7_right := by decide +kernel

private def box7225_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_4_gram7_left.bind (run row7225Orientation.signs 23 0x7532726172517521532175805170213072a532a55062605265715071a26175805170a28575a3a183a873a673a631))).map Grid.toRows)
private def box7225_4_gram8_run0 : Option (Grid 12) := box7225_4_gram8_run0Rows.map Grid.ofRows
private theorem box7225_4_gram8_run0_eq : (box7225_4_gram7_left.bind (run row7225Orientation.signs 23 0x7532726172517521532175805170213072a532a55062605265715071a26175805170a28575a3a183a873a673a631)) = box7225_4_gram8_run0 := by decide +kernel

private theorem box7225_4_gram8_run : box7225_4_gram7_left.bind (run row7225Orientation.signs 23 0x7532726172517521532175805170213072a532a55062605265715071a26175805170a28575a3a183a873a673a631) = box7225_4_gram8_run0 :=
  box7225_4_gram8_run0_eq

def box7225_4_gram8 : Tree 12 := .close 23 0x7532726172517521532175805170213072a532a55062605265715071a26175805170a28575a3a183a873a673a631
private theorem box7225_4_gram8_checked : box7225_4_gram8.checkToFrom row7225Orientation.signs (fun _ => false) box7225_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box7225_4_gram8_run (by decide +kernel)

private theorem box7225_4_gram9_run : box7225_4_gram7_right.bind (run row7225Orientation.signs 0 0x0) = box7225_4_gram7_right :=
  run_from_zero row7225Orientation.signs 0 box7225_4_gram7_right

private def box7225_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_4_gram7_right 0 0 0 5 (56759550128349) false).map Grid.toRows)
private def box7225_4_gram9_left : Option (Grid 12) := box7225_4_gram9_leftRows.map Grid.ofRows
private theorem box7225_4_gram9_left_eq : splitChild? row7225Orientation.signs box7225_4_gram7_right 0 0 0 5 (56759550128349) false = box7225_4_gram9_left := by decide +kernel

private def box7225_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_4_gram7_right 0 0 0 5 (56759550128349) true).map Grid.toRows)
private def box7225_4_gram9_right : Option (Grid 12) := box7225_4_gram9_rightRows.map Grid.ofRows
private theorem box7225_4_gram9_right_eq : splitChild? row7225Orientation.signs box7225_4_gram7_right 0 0 0 5 (56759550128349) true = box7225_4_gram9_right := by decide +kernel

private def box7225_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_4_gram9_left.bind (run row7225Orientation.signs 2 0x31505130))).map Grid.toRows)
private def box7225_4_gram10_run0 : Option (Grid 12) := box7225_4_gram10_run0Rows.map Grid.ofRows
private theorem box7225_4_gram10_run0_eq : (box7225_4_gram9_left.bind (run row7225Orientation.signs 2 0x31505130)) = box7225_4_gram10_run0 := by decide +kernel

private theorem box7225_4_gram10_run : box7225_4_gram9_left.bind (run row7225Orientation.signs 2 0x31505130) = box7225_4_gram10_run0 :=
  box7225_4_gram10_run0_eq

def box7225_4_gram10 : Tree 12 := .close 2 0x31505130
private theorem box7225_4_gram10_checked : box7225_4_gram10.checkToFrom row7225Orientation.signs (fun _ => false) box7225_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box7225_4_gram10_run (by decide +kernel)

private def box7225_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_4_gram9_right.bind (run row7225Orientation.signs 7 0x3150513051835062605265805320))).map Grid.toRows)
private def box7225_4_gram11_run0 : Option (Grid 12) := box7225_4_gram11_run0Rows.map Grid.ofRows
private theorem box7225_4_gram11_run0_eq : (box7225_4_gram9_right.bind (run row7225Orientation.signs 7 0x3150513051835062605265805320)) = box7225_4_gram11_run0 := by decide +kernel

private theorem box7225_4_gram11_run : box7225_4_gram9_right.bind (run row7225Orientation.signs 7 0x3150513051835062605265805320) = box7225_4_gram11_run0 :=
  box7225_4_gram11_run0_eq

def box7225_4_gram11 : Tree 12 := .close 7 0x3150513051835062605265805320
private theorem box7225_4_gram11_checked : box7225_4_gram11.checkToFrom row7225Orientation.signs (fun _ => false) box7225_4_gram9_right = true :=
  Tree.checkToFrom_close_eq box7225_4_gram11_run (by decide +kernel)

def box7225_4_gram9 : Tree 12 := .split 0 0x0 0 5 (56759550128349) box7225_4_gram10 box7225_4_gram11
private theorem box7225_4_gram9_checked : box7225_4_gram9.checkToFrom row7225Orientation.signs (fun _ => false) box7225_4_gram7_right = true :=
  Tree.checkToFrom_split_eq box7225_4_gram9_run box7225_4_gram9_left_eq box7225_4_gram9_right_eq box7225_4_gram10_checked box7225_4_gram11_checked

def box7225_4_gram7 : Tree 12 := .split 1 0x5183 3 10 (-63780891942564) box7225_4_gram8 box7225_4_gram9
private theorem box7225_4_gram7_checked : box7225_4_gram7.checkToFrom row7225Orientation.signs (fun _ => false) box7225_4_gram5_right = true :=
  Tree.checkToFrom_split_eq box7225_4_gram7_run box7225_4_gram7_left_eq box7225_4_gram7_right_eq box7225_4_gram8_checked box7225_4_gram9_checked

def box7225_4_gram5 : Tree 12 := .split 2 0x65805120 3 5 (-64837470614227) box7225_4_gram6 box7225_4_gram7
private theorem box7225_4_gram5_checked : box7225_4_gram5.checkToFrom row7225Orientation.signs (fun _ => false) box7225_4_gram4_left = true :=
  Tree.checkToFrom_split_eq box7225_4_gram5_run box7225_4_gram5_left_eq box7225_4_gram5_right_eq box7225_4_gram6_checked box7225_4_gram7_checked

private def box7225_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_4_gram4_right.bind (run row7225Orientation.signs 9 0x752151868265652151866521518660525120))).map Grid.toRows)
private def box7225_4_gram12_run0 : Option (Grid 12) := box7225_4_gram12_run0Rows.map Grid.ofRows
private theorem box7225_4_gram12_run0_eq : (box7225_4_gram4_right.bind (run row7225Orientation.signs 9 0x752151868265652151866521518660525120)) = box7225_4_gram12_run0 := by decide +kernel

private theorem box7225_4_gram12_run : box7225_4_gram4_right.bind (run row7225Orientation.signs 9 0x752151868265652151866521518660525120) = box7225_4_gram12_run0 :=
  box7225_4_gram12_run0_eq

private def box7225_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_4_gram12_run0 0 0 3 5 (-64837470614227) false).map Grid.toRows)
private def box7225_4_gram12_left : Option (Grid 12) := box7225_4_gram12_leftRows.map Grid.ofRows
private theorem box7225_4_gram12_left_eq : splitChild? row7225Orientation.signs box7225_4_gram12_run0 0 0 3 5 (-64837470614227) false = box7225_4_gram12_left := by decide +kernel

private def box7225_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_4_gram12_run0 0 0 3 5 (-64837470614227) true).map Grid.toRows)
private def box7225_4_gram12_right : Option (Grid 12) := box7225_4_gram12_rightRows.map Grid.ofRows
private theorem box7225_4_gram12_right_eq : splitChild? row7225Orientation.signs box7225_4_gram12_run0 0 0 3 5 (-64837470614227) true = box7225_4_gram12_right := by decide +kernel

private def box7225_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_4_gram12_left.bind (run row7225Orientation.signs 3 0x652151835163))).map Grid.toRows)
private def box7225_4_gram13_run0 : Option (Grid 12) := box7225_4_gram13_run0Rows.map Grid.ofRows
private theorem box7225_4_gram13_run0_eq : (box7225_4_gram12_left.bind (run row7225Orientation.signs 3 0x652151835163)) = box7225_4_gram13_run0 := by decide +kernel

private theorem box7225_4_gram13_run : box7225_4_gram12_left.bind (run row7225Orientation.signs 3 0x652151835163) = box7225_4_gram13_run0 :=
  box7225_4_gram13_run0_eq

private def box7225_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_4_gram13_run0 0 0 3 10 (-63780891942564) false).map Grid.toRows)
private def box7225_4_gram13_left : Option (Grid 12) := box7225_4_gram13_leftRows.map Grid.ofRows
private theorem box7225_4_gram13_left_eq : splitChild? row7225Orientation.signs box7225_4_gram13_run0 0 0 3 10 (-63780891942564) false = box7225_4_gram13_left := by decide +kernel

private def box7225_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_4_gram13_run0 0 0 3 10 (-63780891942564) true).map Grid.toRows)
private def box7225_4_gram13_right : Option (Grid 12) := box7225_4_gram13_rightRows.map Grid.ofRows
private theorem box7225_4_gram13_right_eq : splitChild? row7225Orientation.signs box7225_4_gram13_run0 0 0 3 10 (-63780891942564) true = box7225_4_gram13_right := by decide +kernel

private def box7225_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_4_gram13_left.bind (run row7225Orientation.signs 7 0xa38686a5a685a385a873a673a853))).map Grid.toRows)
private def box7225_4_gram14_run0 : Option (Grid 12) := box7225_4_gram14_run0Rows.map Grid.ofRows
private theorem box7225_4_gram14_run0_eq : (box7225_4_gram13_left.bind (run row7225Orientation.signs 7 0xa38686a5a685a385a873a673a853)) = box7225_4_gram14_run0 := by decide +kernel

private theorem box7225_4_gram14_run : box7225_4_gram13_left.bind (run row7225Orientation.signs 7 0xa38686a5a685a385a873a673a853) = box7225_4_gram14_run0 :=
  box7225_4_gram14_run0_eq

def box7225_4_gram14 : Tree 12 := .close 7 0xa38686a5a685a385a873a673a853
private theorem box7225_4_gram14_checked : box7225_4_gram14.checkToFrom row7225Orientation.signs (fun _ => false) box7225_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box7225_4_gram14_run (by decide +kernel)

private def box7225_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_4_gram13_right.bind (run row7225Orientation.signs 1 0xa073))).map Grid.toRows)
private def box7225_4_gram15_run0 : Option (Grid 12) := box7225_4_gram15_run0Rows.map Grid.ofRows
private theorem box7225_4_gram15_run0_eq : (box7225_4_gram13_right.bind (run row7225Orientation.signs 1 0xa073)) = box7225_4_gram15_run0 := by decide +kernel

private theorem box7225_4_gram15_run : box7225_4_gram13_right.bind (run row7225Orientation.signs 1 0xa073) = box7225_4_gram15_run0 :=
  box7225_4_gram15_run0_eq

private def box7225_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_4_gram15_run0 0 0 0 5 (134468770529227) false).map Grid.toRows)
private def box7225_4_gram15_left : Option (Grid 12) := box7225_4_gram15_leftRows.map Grid.ofRows
private theorem box7225_4_gram15_left_eq : splitChild? row7225Orientation.signs box7225_4_gram15_run0 0 0 0 5 (134468770529227) false = box7225_4_gram15_left := by decide +kernel

private def box7225_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_4_gram15_run0 0 0 0 5 (134468770529227) true).map Grid.toRows)
private def box7225_4_gram15_right : Option (Grid 12) := box7225_4_gram15_rightRows.map Grid.ofRows
private theorem box7225_4_gram15_right_eq : splitChild? row7225Orientation.signs box7225_4_gram15_run0 0 0 0 5 (134468770529227) true = box7225_4_gram15_right := by decide +kernel

private theorem box7225_4_gram16_run : box7225_4_gram15_left.bind (run row7225Orientation.signs 0 0x0) = box7225_4_gram15_left :=
  run_from_zero row7225Orientation.signs 0 box7225_4_gram15_left

private def box7225_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_4_gram15_left 0 0 3 5 (-88303735957386) false).map Grid.toRows)
private def box7225_4_gram16_left : Option (Grid 12) := box7225_4_gram16_leftRows.map Grid.ofRows
private theorem box7225_4_gram16_left_eq : splitChild? row7225Orientation.signs box7225_4_gram15_left 0 0 3 5 (-88303735957386) false = box7225_4_gram16_left := by decide +kernel

private def box7225_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_4_gram15_left 0 0 3 5 (-88303735957386) true).map Grid.toRows)
private def box7225_4_gram16_right : Option (Grid 12) := box7225_4_gram16_rightRows.map Grid.ofRows
private theorem box7225_4_gram16_right_eq : splitChild? row7225Orientation.signs box7225_4_gram15_left 0 0 3 5 (-88303735957386) true = box7225_4_gram16_right := by decide +kernel

private def box7225_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_4_gram16_left.bind (run row7225Orientation.signs 32 0xb16554a1ba71b571403165214321217042103210b165b071725142514031652121704310b165b571725160314031652121704310b1878153615372514051a631b586a1547583a1837183518386735163a8538753))).map Grid.toRows)
private def box7225_4_gram17_run0 : Option (Grid 12) := box7225_4_gram17_run0Rows.map Grid.ofRows
private theorem box7225_4_gram17_run0_eq : (box7225_4_gram16_left.bind (run row7225Orientation.signs 32 0xb16554a1ba71b571403165214321217042103210b165b071725142514031652121704310b165b571725160314031652121704310b1878153615372514051a631b586a1547583a1837183518386735163a8538753)) = box7225_4_gram17_run0 := by decide +kernel

private def box7225_4_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_4_gram17_run0.bind (run row7225Orientation.signs 10 0xb16554a1ba71b571403165214321217042103210))).map Grid.toRows)
private def box7225_4_gram17_run32 : Option (Grid 12) := box7225_4_gram17_run32Rows.map Grid.ofRows
private theorem box7225_4_gram17_run32_eq : (box7225_4_gram17_run0.bind (run row7225Orientation.signs 10 0xb16554a1ba71b571403165214321217042103210)) = box7225_4_gram17_run32 := by decide +kernel

private theorem box7225_4_gram17_run : box7225_4_gram16_left.bind (run row7225Orientation.signs 42 0xb16554a1ba71b571403165214321217042103210b165b071725142514031652121704310b165b571725160314031652121704310b1878153615372514051a631b586a1547583a1837183518386735163a8538753) = box7225_4_gram17_run32 :=
  run_from_eq row7225Orientation.signs 32 10 0xb16554a1ba71b571403165214321217042103210b165b071725142514031652121704310b165b571725160314031652121704310b1878153615372514051a631b586a1547583a1837183518386735163a8538753 box7225_4_gram17_run0_eq (box7225_4_gram17_run32_eq)

private def box7225_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_4_gram17_run32 0 0 3 10 (-40842915935237) false).map Grid.toRows)
private def box7225_4_gram17_left : Option (Grid 12) := box7225_4_gram17_leftRows.map Grid.ofRows
private theorem box7225_4_gram17_left_eq : splitChild? row7225Orientation.signs box7225_4_gram17_run32 0 0 3 10 (-40842915935237) false = box7225_4_gram17_left := by decide +kernel

private def box7225_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_4_gram17_run32 0 0 3 10 (-40842915935237) true).map Grid.toRows)
private def box7225_4_gram17_right : Option (Grid 12) := box7225_4_gram17_rightRows.map Grid.ofRows
private theorem box7225_4_gram17_right_eq : splitChild? row7225Orientation.signs box7225_4_gram17_run32 0 0 3 10 (-40842915935237) true = box7225_4_gram17_right := by decide +kernel

private def box7225_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_4_gram17_left.bind (run row7225Orientation.signs 6 0xa86586a3a873a673a853a653))).map Grid.toRows)
private def box7225_4_gram18_run0 : Option (Grid 12) := box7225_4_gram18_run0Rows.map Grid.ofRows
private theorem box7225_4_gram18_run0_eq : (box7225_4_gram17_left.bind (run row7225Orientation.signs 6 0xa86586a3a873a673a853a653)) = box7225_4_gram18_run0 := by decide +kernel

private theorem box7225_4_gram18_run : box7225_4_gram17_left.bind (run row7225Orientation.signs 6 0xa86586a3a873a673a853a653) = box7225_4_gram18_run0 :=
  box7225_4_gram18_run0_eq

def box7225_4_gram18 : Tree 12 := .close 6 0xa86586a3a873a673a853a653
private theorem box7225_4_gram18_checked : box7225_4_gram18.checkToFrom row7225Orientation.signs (fun _ => false) box7225_4_gram17_left = true :=
  Tree.checkToFrom_close_eq box7225_4_gram18_run (by decide +kernel)

private def box7225_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_4_gram17_right.bind (run row7225Orientation.signs 24 0xb15454a3b1624351b251b541b5a7b465b26554a3ba71b57164514351b450b086b1a454a3a183a85364314321b8704210))).map Grid.toRows)
private def box7225_4_gram19_run0 : Option (Grid 12) := box7225_4_gram19_run0Rows.map Grid.ofRows
private theorem box7225_4_gram19_run0_eq : (box7225_4_gram17_right.bind (run row7225Orientation.signs 24 0xb15454a3b1624351b251b541b5a7b465b26554a3ba71b57164514351b450b086b1a454a3a183a85364314321b8704210)) = box7225_4_gram19_run0 := by decide +kernel

private theorem box7225_4_gram19_run : box7225_4_gram17_right.bind (run row7225Orientation.signs 24 0xb15454a3b1624351b251b541b5a7b465b26554a3ba71b57164514351b450b086b1a454a3a183a85364314321b8704210) = box7225_4_gram19_run0 :=
  box7225_4_gram19_run0_eq

def box7225_4_gram19 : Tree 12 := .close 24 0xb15454a3b1624351b251b541b5a7b465b26554a3ba71b57164514351b450b086b1a454a3a183a85364314321b8704210
private theorem box7225_4_gram19_checked : box7225_4_gram19.checkToFrom row7225Orientation.signs (fun _ => false) box7225_4_gram17_right = true :=
  Tree.checkToFrom_close_eq box7225_4_gram19_run (by decide +kernel)

def box7225_4_gram17 : Tree 12 := .split 42 0xb16554a1ba71b571403165214321217042103210b165b071725142514031652121704310b165b571725160314031652121704310b1878153615372514051a631b586a1547583a1837183518386735163a8538753 3 10 (-40842915935237) box7225_4_gram18 box7225_4_gram19
private theorem box7225_4_gram17_checked : box7225_4_gram17.checkToFrom row7225Orientation.signs (fun _ => false) box7225_4_gram16_left = true :=
  Tree.checkToFrom_split_eq box7225_4_gram17_run box7225_4_gram17_left_eq box7225_4_gram17_right_eq box7225_4_gram18_checked box7225_4_gram19_checked

private def box7225_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_4_gram16_right.bind (run row7225Orientation.signs 4 0x6521a1835183a853))).map Grid.toRows)
private def box7225_4_gram20_run0 : Option (Grid 12) := box7225_4_gram20_run0Rows.map Grid.ofRows
private theorem box7225_4_gram20_run0_eq : (box7225_4_gram16_right.bind (run row7225Orientation.signs 4 0x6521a1835183a853)) = box7225_4_gram20_run0 := by decide +kernel

private theorem box7225_4_gram20_run : box7225_4_gram16_right.bind (run row7225Orientation.signs 4 0x6521a1835183a853) = box7225_4_gram20_run0 :=
  box7225_4_gram20_run0_eq

private def box7225_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_4_gram20_run0 0 0 3 10 (-40842915935237) false).map Grid.toRows)
private def box7225_4_gram20_left : Option (Grid 12) := box7225_4_gram20_leftRows.map Grid.ofRows
private theorem box7225_4_gram20_left_eq : splitChild? row7225Orientation.signs box7225_4_gram20_run0 0 0 3 10 (-40842915935237) false = box7225_4_gram20_left := by decide +kernel

private def box7225_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_4_gram20_run0 0 0 3 10 (-40842915935237) true).map Grid.toRows)
private def box7225_4_gram20_right : Option (Grid 12) := box7225_4_gram20_rightRows.map Grid.ofRows
private theorem box7225_4_gram20_right_eq : splitChild? row7225Orientation.signs box7225_4_gram20_run0 0 0 3 10 (-40842915935237) true = box7225_4_gram20_right := by decide +kernel

private def box7225_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_4_gram20_left.bind (run row7225Orientation.signs 15 0x8132823121303210218632a5a285a865826586a365a3a673a853a653a631))).map Grid.toRows)
private def box7225_4_gram21_run0 : Option (Grid 12) := box7225_4_gram21_run0Rows.map Grid.ofRows
private theorem box7225_4_gram21_run0_eq : (box7225_4_gram20_left.bind (run row7225Orientation.signs 15 0x8132823121303210218632a5a285a865826586a365a3a673a853a653a631)) = box7225_4_gram21_run0 := by decide +kernel

private theorem box7225_4_gram21_run : box7225_4_gram20_left.bind (run row7225Orientation.signs 15 0x8132823121303210218632a5a285a865826586a365a3a673a853a653a631) = box7225_4_gram21_run0 :=
  box7225_4_gram21_run0_eq

def box7225_4_gram21 : Tree 12 := .close 15 0x8132823121303210218632a5a285a865826586a365a3a673a853a653a631
private theorem box7225_4_gram21_checked : box7225_4_gram21.checkToFrom row7225Orientation.signs (fun _ => false) box7225_4_gram20_left = true :=
  Tree.checkToFrom_close_eq box7225_4_gram21_run (by decide +kernel)

private def box7225_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_4_gram20_right.bind (run row7225Orientation.signs 1 0xa631))).map Grid.toRows)
private def box7225_4_gram22_run0 : Option (Grid 12) := box7225_4_gram22_run0Rows.map Grid.ofRows
private theorem box7225_4_gram22_run0_eq : (box7225_4_gram20_right.bind (run row7225Orientation.signs 1 0xa631)) = box7225_4_gram22_run0 := by decide +kernel

private theorem box7225_4_gram22_run : box7225_4_gram20_right.bind (run row7225Orientation.signs 1 0xa631) = box7225_4_gram22_run0 :=
  box7225_4_gram22_run0_eq

private def box7225_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_4_gram22_run0 0 0 0 5 (115041465429007) false).map Grid.toRows)
private def box7225_4_gram22_left : Option (Grid 12) := box7225_4_gram22_leftRows.map Grid.ofRows
private theorem box7225_4_gram22_left_eq : splitChild? row7225Orientation.signs box7225_4_gram22_run0 0 0 0 5 (115041465429007) false = box7225_4_gram22_left := by decide +kernel

private def box7225_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_4_gram22_run0 0 0 0 5 (115041465429007) true).map Grid.toRows)
private def box7225_4_gram22_right : Option (Grid 12) := box7225_4_gram22_rightRows.map Grid.ofRows
private theorem box7225_4_gram22_right_eq : splitChild? row7225Orientation.signs box7225_4_gram22_run0 0 0 0 5 (115041465429007) true = box7225_4_gram22_right := by decide +kernel

private theorem box7225_4_gram23_run : box7225_4_gram22_left.bind (run row7225Orientation.signs 0 0x0) = box7225_4_gram22_left :=
  run_from_zero row7225Orientation.signs 0 box7225_4_gram22_left

private def box7225_4_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_4_gram22_left 0 0 3 5 (-76570603285807) false).map Grid.toRows)
private def box7225_4_gram23_left : Option (Grid 12) := box7225_4_gram23_leftRows.map Grid.ofRows
private theorem box7225_4_gram23_left_eq : splitChild? row7225Orientation.signs box7225_4_gram22_left 0 0 3 5 (-76570603285807) false = box7225_4_gram23_left := by decide +kernel

private def box7225_4_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_4_gram22_left 0 0 3 5 (-76570603285807) true).map Grid.toRows)
private def box7225_4_gram23_right : Option (Grid 12) := box7225_4_gram23_rightRows.map Grid.ofRows
private theorem box7225_4_gram23_right_eq : splitChild? row7225Orientation.signs box7225_4_gram22_left 0 0 3 5 (-76570603285807) true = box7225_4_gram23_right := by decide +kernel

private def box7225_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_4_gram23_left.bind (run row7225Orientation.signs 32 0xb086a15454a17261605140316580b87021704310a6b7b5a7b086b3658065a154756354a1ba71b07172514031658021704310b586b376b1658065a154a653765354a1725160514031658086504310b187b586a154718386538153615354a140516521b8a7a15487a375a3a18351835163a853))).map Grid.toRows)
private def box7225_4_gram24_run0 : Option (Grid 12) := box7225_4_gram24_run0Rows.map Grid.ofRows
private theorem box7225_4_gram24_run0_eq : (box7225_4_gram23_left.bind (run row7225Orientation.signs 32 0xb086a15454a17261605140316580b87021704310a6b7b5a7b086b3658065a154756354a1ba71b07172514031658021704310b586b376b1658065a154a653765354a1725160514031658086504310b187b586a154718386538153615354a140516521b8a7a15487a375a3a18351835163a853)) = box7225_4_gram24_run0 := by decide +kernel

private def box7225_4_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_4_gram24_run0.bind (run row7225Orientation.signs 25 0xb086a15454a17261605140316580b87021704310a6b7b5a7b086b3658065a154756354a1ba71b07172514031658021704310))).map Grid.toRows)
private def box7225_4_gram24_run32 : Option (Grid 12) := box7225_4_gram24_run32Rows.map Grid.ofRows
private theorem box7225_4_gram24_run32_eq : (box7225_4_gram24_run0.bind (run row7225Orientation.signs 25 0xb086a15454a17261605140316580b87021704310a6b7b5a7b086b3658065a154756354a1ba71b07172514031658021704310)) = box7225_4_gram24_run32 := by decide +kernel

private theorem box7225_4_gram24_run : box7225_4_gram23_left.bind (run row7225Orientation.signs 57 0xb086a15454a17261605140316580b87021704310a6b7b5a7b086b3658065a154756354a1ba71b07172514031658021704310b586b376b1658065a154a653765354a1725160514031658086504310b187b586a154718386538153615354a140516521b8a7a15487a375a3a18351835163a853) = box7225_4_gram24_run32 :=
  run_from_eq row7225Orientation.signs 32 25 0xb086a15454a17261605140316580b87021704310a6b7b5a7b086b3658065a154756354a1ba71b07172514031658021704310b586b376b1658065a154a653765354a1725160514031658086504310b187b586a154718386538153615354a140516521b8a7a15487a375a3a18351835163a853 box7225_4_gram24_run0_eq (box7225_4_gram24_run32_eq)

private def box7225_4_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_4_gram24_run32 0 0 3 10 (-29373927931574) false).map Grid.toRows)
private def box7225_4_gram24_left : Option (Grid 12) := box7225_4_gram24_leftRows.map Grid.ofRows
private theorem box7225_4_gram24_left_eq : splitChild? row7225Orientation.signs box7225_4_gram24_run32 0 0 3 10 (-29373927931574) false = box7225_4_gram24_left := by decide +kernel

private def box7225_4_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_4_gram24_run32 0 0 3 10 (-29373927931574) true).map Grid.toRows)
private def box7225_4_gram24_right : Option (Grid 12) := box7225_4_gram24_rightRows.map Grid.ofRows
private theorem box7225_4_gram24_right_eq : splitChild? row7225Orientation.signs box7225_4_gram24_run32 0 0 3 10 (-29373927931574) true = box7225_4_gram24_right := by decide +kernel

private def box7225_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_4_gram24_left.bind (run row7225Orientation.signs 11 0x7280875070858265806587a386a375a365a3a673a853))).map Grid.toRows)
private def box7225_4_gram25_run0 : Option (Grid 12) := box7225_4_gram25_run0Rows.map Grid.ofRows
private theorem box7225_4_gram25_run0_eq : (box7225_4_gram24_left.bind (run row7225Orientation.signs 11 0x7280875070858265806587a386a375a365a3a673a853)) = box7225_4_gram25_run0 := by decide +kernel

private theorem box7225_4_gram25_run : box7225_4_gram24_left.bind (run row7225Orientation.signs 11 0x7280875070858265806587a386a375a365a3a673a853) = box7225_4_gram25_run0 :=
  box7225_4_gram25_run0_eq

def box7225_4_gram25 : Tree 12 := .close 11 0x7280875070858265806587a386a375a365a3a673a853
private theorem box7225_4_gram25_checked : box7225_4_gram25.checkToFrom row7225Orientation.signs (fun _ => false) box7225_4_gram24_left = true :=
  Tree.checkToFrom_close_eq box7225_4_gram25_run (by decide +kernel)

private def box7225_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_4_gram24_right.bind (run row7225Orientation.signs 32 0x54a354b1b561b4514351b4504310b5a7b08640a5b1658065b1a4a154a05354a140a1ba7160516580b870b450b5a7b086b165806551a4a15486a375a3a183ba73a063a85354a14031b8704310))).map Grid.toRows)
private def box7225_4_gram26_run0 : Option (Grid 12) := box7225_4_gram26_run0Rows.map Grid.ofRows
private theorem box7225_4_gram26_run0_eq : (box7225_4_gram24_right.bind (run row7225Orientation.signs 32 0x54a354b1b561b4514351b4504310b5a7b08640a5b1658065b1a4a154a05354a140a1ba7160516580b870b450b5a7b086b165806551a4a15486a375a3a183ba73a063a85354a14031b8704310)) = box7225_4_gram26_run0 := by decide +kernel

private def box7225_4_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_4_gram26_run0.bind (run row7225Orientation.signs 6 0x54a354b1b561b4514351b450))).map Grid.toRows)
private def box7225_4_gram26_run32 : Option (Grid 12) := box7225_4_gram26_run32Rows.map Grid.ofRows
private theorem box7225_4_gram26_run32_eq : (box7225_4_gram26_run0.bind (run row7225Orientation.signs 6 0x54a354b1b561b4514351b450)) = box7225_4_gram26_run32 := by decide +kernel

private theorem box7225_4_gram26_run : box7225_4_gram24_right.bind (run row7225Orientation.signs 38 0x54a354b1b561b4514351b4504310b5a7b08640a5b1658065b1a4a154a05354a140a1ba7160516580b870b450b5a7b086b165806551a4a15486a375a3a183ba73a063a85354a14031b8704310) = box7225_4_gram26_run32 :=
  run_from_eq row7225Orientation.signs 32 6 0x54a354b1b561b4514351b4504310b5a7b08640a5b1658065b1a4a154a05354a140a1ba7160516580b870b450b5a7b086b165806551a4a15486a375a3a183ba73a063a85354a14031b8704310 box7225_4_gram26_run0_eq (box7225_4_gram26_run32_eq)

def box7225_4_gram26 : Tree 12 := .close 38 0x54a354b1b561b4514351b4504310b5a7b08640a5b1658065b1a4a154a05354a140a1ba7160516580b870b450b5a7b086b165806551a4a15486a375a3a183ba73a063a85354a14031b8704310
private theorem box7225_4_gram26_checked : box7225_4_gram26.checkToFrom row7225Orientation.signs (fun _ => false) box7225_4_gram24_right = true :=
  Tree.checkToFrom_close_eq box7225_4_gram26_run (by decide +kernel)

def box7225_4_gram24 : Tree 12 := .split 57 0xb086a15454a17261605140316580b87021704310a6b7b5a7b086b3658065a154756354a1ba71b07172514031658021704310b586b376b1658065a154a653765354a1725160514031658086504310b187b586a154718386538153615354a140516521b8a7a15487a375a3a18351835163a853 3 10 (-29373927931574) box7225_4_gram25 box7225_4_gram26
private theorem box7225_4_gram24_checked : box7225_4_gram24.checkToFrom row7225Orientation.signs (fun _ => false) box7225_4_gram23_left = true :=
  Tree.checkToFrom_split_eq box7225_4_gram24_run box7225_4_gram24_left_eq box7225_4_gram24_right_eq box7225_4_gram25_checked box7225_4_gram26_checked

private def box7225_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_4_gram23_right.bind (run row7225Orientation.signs 2 0x31505130))).map Grid.toRows)
private def box7225_4_gram27_run0 : Option (Grid 12) := box7225_4_gram27_run0Rows.map Grid.ofRows
private theorem box7225_4_gram27_run0_eq : (box7225_4_gram23_right.bind (run row7225Orientation.signs 2 0x31505130)) = box7225_4_gram27_run0 := by decide +kernel

private theorem box7225_4_gram27_run : box7225_4_gram23_right.bind (run row7225Orientation.signs 2 0x31505130) = box7225_4_gram27_run0 :=
  box7225_4_gram27_run0_eq

def box7225_4_gram27 : Tree 12 := .close 2 0x31505130
private theorem box7225_4_gram27_checked : box7225_4_gram27.checkToFrom row7225Orientation.signs (fun _ => false) box7225_4_gram23_right = true :=
  Tree.checkToFrom_close_eq box7225_4_gram27_run (by decide +kernel)

def box7225_4_gram23 : Tree 12 := .split 0 0x0 3 5 (-76570603285807) box7225_4_gram24 box7225_4_gram27
private theorem box7225_4_gram23_checked : box7225_4_gram23.checkToFrom row7225Orientation.signs (fun _ => false) box7225_4_gram22_left = true :=
  Tree.checkToFrom_split_eq box7225_4_gram23_run box7225_4_gram23_left_eq box7225_4_gram23_right_eq box7225_4_gram24_checked box7225_4_gram27_checked

private def box7225_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_4_gram22_right.bind (run row7225Orientation.signs 9 0x82612170a2508730a0637063a65360527251))).map Grid.toRows)
private def box7225_4_gram28_run0 : Option (Grid 12) := box7225_4_gram28_run0Rows.map Grid.ofRows
private theorem box7225_4_gram28_run0_eq : (box7225_4_gram22_right.bind (run row7225Orientation.signs 9 0x82612170a2508730a0637063a65360527251)) = box7225_4_gram28_run0 := by decide +kernel

private theorem box7225_4_gram28_run : box7225_4_gram22_right.bind (run row7225Orientation.signs 9 0x82612170a2508730a0637063a65360527251) = box7225_4_gram28_run0 :=
  box7225_4_gram28_run0_eq

private def box7225_4_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_4_gram28_run0 0 0 3 5 (-76570603285807) false).map Grid.toRows)
private def box7225_4_gram28_left : Option (Grid 12) := box7225_4_gram28_leftRows.map Grid.ofRows
private theorem box7225_4_gram28_left_eq : splitChild? row7225Orientation.signs box7225_4_gram28_run0 0 0 3 5 (-76570603285807) false = box7225_4_gram28_left := by decide +kernel

private def box7225_4_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_4_gram28_run0 0 0 3 5 (-76570603285807) true).map Grid.toRows)
private def box7225_4_gram28_right : Option (Grid 12) := box7225_4_gram28_rightRows.map Grid.ofRows
private theorem box7225_4_gram28_right_eq : splitChild? row7225Orientation.signs box7225_4_gram28_run0 0 0 3 5 (-76570603285807) true = box7225_4_gram28_right := by decide +kernel

private def box7225_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_4_gram28_left.bind (run row7225Orientation.signs 32 0xb15454a3b4514351b570b450b086b165b1a454a375638063865354a140316521432142a0b8702170a250873043103210ba86b586b086a285a1545163a0638063a65386536153b0627261725142514051652121706130b8a7b187b28687a375a3a183718351835163a85387538653815361536053))).map Grid.toRows)
private def box7225_4_gram29_run0 : Option (Grid 12) := box7225_4_gram29_run0Rows.map Grid.ofRows
private theorem box7225_4_gram29_run0_eq : (box7225_4_gram28_left.bind (run row7225Orientation.signs 32 0xb15454a3b4514351b570b450b086b165b1a454a375638063865354a140316521432142a0b8702170a250873043103210ba86b586b086a285a1545163a0638063a65386536153b0627261725142514051652121706130b8a7b187b28687a375a3a183718351835163a85387538653815361536053)) = box7225_4_gram29_run0 := by decide +kernel

private def box7225_4_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_4_gram29_run0.bind (run row7225Orientation.signs 26 0xb15454a3b4514351b570b450b086b165b1a454a375638063865354a140316521432142a0b8702170a250873043103210ba86b586))).map Grid.toRows)
private def box7225_4_gram29_run32 : Option (Grid 12) := box7225_4_gram29_run32Rows.map Grid.ofRows
private theorem box7225_4_gram29_run32_eq : (box7225_4_gram29_run0.bind (run row7225Orientation.signs 26 0xb15454a3b4514351b570b450b086b165b1a454a375638063865354a140316521432142a0b8702170a250873043103210ba86b586)) = box7225_4_gram29_run32 := by decide +kernel

private theorem box7225_4_gram29_run : box7225_4_gram28_left.bind (run row7225Orientation.signs 58 0xb15454a3b4514351b570b450b086b165b1a454a375638063865354a140316521432142a0b8702170a250873043103210ba86b586b086a285a1545163a0638063a65386536153b0627261725142514051652121706130b8a7b187b28687a375a3a183718351835163a85387538653815361536053) = box7225_4_gram29_run32 :=
  run_from_eq row7225Orientation.signs 32 26 0xb15454a3b4514351b570b450b086b165b1a454a375638063865354a140316521432142a0b8702170a250873043103210ba86b586b086a285a1545163a0638063a65386536153b0627261725142514051652121706130b8a7b187b28687a375a3a183718351835163a85387538653815361536053 box7225_4_gram29_run0_eq (box7225_4_gram29_run32_eq)

def box7225_4_gram29 : Tree 12 := .close 58 0xb15454a3b4514351b570b450b086b165b1a454a375638063865354a140316521432142a0b8702170a250873043103210ba86b586b086a285a1545163a0638063a65386536153b0627261725142514051652121706130b8a7b187b28687a375a3a183718351835163a85387538653815361536053
private theorem box7225_4_gram29_checked : box7225_4_gram29.checkToFrom row7225Orientation.signs (fun _ => false) box7225_4_gram28_left = true :=
  Tree.checkToFrom_close_eq box7225_4_gram29_run (by decide +kernel)

private def box7225_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_4_gram28_right.bind (run row7225Orientation.signs 32 0xb36540a3a063a65321703210a6b7b5a76032ba71b1657653b571726132617251652121703210b5a78265b1657563ba71b571725165212170b5a7b165b5a3ba73b1737563a253b17272617251652121703210b365b5a7ba86b586b376a183718375638753a653865376536521517021707250b8a772a5a28587a375a35183a853a2536153))).map Grid.toRows)
private def box7225_4_gram30_run0 : Option (Grid 12) := box7225_4_gram30_run0Rows.map Grid.ofRows
private theorem box7225_4_gram30_run0_eq : (box7225_4_gram28_right.bind (run row7225Orientation.signs 32 0xb36540a3a063a65321703210a6b7b5a76032ba71b1657653b571726132617251652121703210b5a78265b1657563ba71b571725165212170b5a7b165b5a3ba73b1737563a253b17272617251652121703210b365b5a7ba86b586b376a183718375638753a653865376536521517021707250b8a772a5a28587a375a35183a853a2536153)) = box7225_4_gram30_run0 := by decide +kernel

private def box7225_4_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_4_gram30_run0.bind (run row7225Orientation.signs 32 0xb36540a3a063a65321703210a6b7b5a76032ba71b1657653b571726132617251652121703210b5a78265b1657563ba71b571725165212170b5a7b165b5a3ba73b1737563))).map Grid.toRows)
private def box7225_4_gram30_run32 : Option (Grid 12) := box7225_4_gram30_run32Rows.map Grid.ofRows
private theorem box7225_4_gram30_run32_eq : (box7225_4_gram30_run0.bind (run row7225Orientation.signs 32 0xb36540a3a063a65321703210a6b7b5a76032ba71b1657653b571726132617251652121703210b5a78265b1657563ba71b571725165212170b5a7b165b5a3ba73b1737563)) = box7225_4_gram30_run32 := by decide +kernel

private def box7225_4_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_4_gram30_run32.bind (run row7225Orientation.signs 2 0xb36540a3))).map Grid.toRows)
private def box7225_4_gram30_run64 : Option (Grid 12) := box7225_4_gram30_run64Rows.map Grid.ofRows
private theorem box7225_4_gram30_run64_eq : (box7225_4_gram30_run32.bind (run row7225Orientation.signs 2 0xb36540a3)) = box7225_4_gram30_run64 := by decide +kernel

private theorem box7225_4_gram30_run : box7225_4_gram28_right.bind (run row7225Orientation.signs 66 0xb36540a3a063a65321703210a6b7b5a76032ba71b1657653b571726132617251652121703210b5a78265b1657563ba71b571725165212170b5a7b165b5a3ba73b1737563a253b17272617251652121703210b365b5a7ba86b586b376a183718375638753a653865376536521517021707250b8a772a5a28587a375a35183a853a2536153) = box7225_4_gram30_run64 :=
  run_from_eq row7225Orientation.signs 32 34 0xb36540a3a063a65321703210a6b7b5a76032ba71b1657653b571726132617251652121703210b5a78265b1657563ba71b571725165212170b5a7b165b5a3ba73b1737563a253b17272617251652121703210b365b5a7ba86b586b376a183718375638753a653865376536521517021707250b8a772a5a28587a375a35183a853a2536153 box7225_4_gram30_run0_eq (run_from_eq row7225Orientation.signs 32 2 0xb36540a3a063a65321703210a6b7b5a76032ba71b1657653b571726132617251652121703210b5a78265b1657563ba71b571725165212170b5a7b165b5a3ba73b1737563 box7225_4_gram30_run32_eq (box7225_4_gram30_run64_eq))

private def box7225_4_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_4_gram30_run64 0 0 3 10 (-29373927931574) false).map Grid.toRows)
private def box7225_4_gram30_left : Option (Grid 12) := box7225_4_gram30_leftRows.map Grid.ofRows
private theorem box7225_4_gram30_left_eq : splitChild? row7225Orientation.signs box7225_4_gram30_run64 0 0 3 10 (-29373927931574) false = box7225_4_gram30_left := by decide +kernel

private def box7225_4_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_4_gram30_run64 0 0 3 10 (-29373927931574) true).map Grid.toRows)
private def box7225_4_gram30_right : Option (Grid 12) := box7225_4_gram30_rightRows.map Grid.ofRows
private theorem box7225_4_gram30_right_eq : splitChild? row7225Orientation.signs box7225_4_gram30_run64 0 0 3 10 (-29373927931574) true = box7225_4_gram30_right := by decide +kernel

private def box7225_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_4_gram30_left.bind (run row7225Orientation.signs 5 0x32858265326565a3a673))).map Grid.toRows)
private def box7225_4_gram31_run0 : Option (Grid 12) := box7225_4_gram31_run0Rows.map Grid.ofRows
private theorem box7225_4_gram31_run0_eq : (box7225_4_gram30_left.bind (run row7225Orientation.signs 5 0x32858265326565a3a673)) = box7225_4_gram31_run0 := by decide +kernel

private theorem box7225_4_gram31_run : box7225_4_gram30_left.bind (run row7225Orientation.signs 5 0x32858265326565a3a673) = box7225_4_gram31_run0 :=
  box7225_4_gram31_run0_eq

def box7225_4_gram31 : Tree 12 := .close 5 0x32858265326565a3a673
private theorem box7225_4_gram31_checked : box7225_4_gram31.checkToFrom row7225Orientation.signs (fun _ => false) box7225_4_gram30_left = true :=
  Tree.checkToFrom_close_eq box7225_4_gram31_run (by decide +kernel)

private def box7225_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_4_gram30_right.bind (run row7225Orientation.signs 32 0xb4a3ba53ba43b4514351b5415170b450b5a740b5b365b165b5a354a37183b083ba73b5637563b063b172725140316521432154a042a051704310b3a7b28642a5a285b36587a3b5a375a382a340a3ba73a063a85340314310))).map Grid.toRows)
private def box7225_4_gram32_run0 : Option (Grid 12) := box7225_4_gram32_run0Rows.map Grid.ofRows
private theorem box7225_4_gram32_run0_eq : (box7225_4_gram30_right.bind (run row7225Orientation.signs 32 0xb4a3ba53ba43b4514351b5415170b450b5a740b5b365b165b5a354a37183b083ba73b5637563b063b172725140316521432154a042a051704310b3a7b28642a5a285b36587a3b5a375a382a340a3ba73a063a85340314310)) = box7225_4_gram32_run0 := by decide +kernel

private def box7225_4_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_4_gram32_run0.bind (run row7225Orientation.signs 12 0xb4a3ba53ba43b4514351b5415170b450b5a740b5b365b165))).map Grid.toRows)
private def box7225_4_gram32_run32 : Option (Grid 12) := box7225_4_gram32_run32Rows.map Grid.ofRows
private theorem box7225_4_gram32_run32_eq : (box7225_4_gram32_run0.bind (run row7225Orientation.signs 12 0xb4a3ba53ba43b4514351b5415170b450b5a740b5b365b165)) = box7225_4_gram32_run32 := by decide +kernel

private theorem box7225_4_gram32_run : box7225_4_gram30_right.bind (run row7225Orientation.signs 44 0xb4a3ba53ba43b4514351b5415170b450b5a740b5b365b165b5a354a37183b083ba73b5637563b063b172725140316521432154a042a051704310b3a7b28642a5a285b36587a3b5a375a382a340a3ba73a063a85340314310) = box7225_4_gram32_run32 :=
  run_from_eq row7225Orientation.signs 32 12 0xb4a3ba53ba43b4514351b5415170b450b5a740b5b365b165b5a354a37183b083ba73b5637563b063b172725140316521432154a042a051704310b3a7b28642a5a285b36587a3b5a375a382a340a3ba73a063a85340314310 box7225_4_gram32_run0_eq (box7225_4_gram32_run32_eq)

def box7225_4_gram32 : Tree 12 := .close 44 0xb4a3ba53ba43b4514351b5415170b450b5a740b5b365b165b5a354a37183b083ba73b5637563b063b172725140316521432154a042a051704310b3a7b28642a5a285b36587a3b5a375a382a340a3ba73a063a85340314310
private theorem box7225_4_gram32_checked : box7225_4_gram32.checkToFrom row7225Orientation.signs (fun _ => false) box7225_4_gram30_right = true :=
  Tree.checkToFrom_close_eq box7225_4_gram32_run (by decide +kernel)

def box7225_4_gram30 : Tree 12 := .split 66 0xb36540a3a063a65321703210a6b7b5a76032ba71b1657653b571726132617251652121703210b5a78265b1657563ba71b571725165212170b5a7b165b5a3ba73b1737563a253b17272617251652121703210b365b5a7ba86b586b376a183718375638753a653865376536521517021707250b8a772a5a28587a375a35183a853a2536153 3 10 (-29373927931574) box7225_4_gram31 box7225_4_gram32
private theorem box7225_4_gram30_checked : box7225_4_gram30.checkToFrom row7225Orientation.signs (fun _ => false) box7225_4_gram28_right = true :=
  Tree.checkToFrom_split_eq box7225_4_gram30_run box7225_4_gram30_left_eq box7225_4_gram30_right_eq box7225_4_gram31_checked box7225_4_gram32_checked

def box7225_4_gram28 : Tree 12 := .split 9 0x82612170a2508730a0637063a65360527251 3 5 (-76570603285807) box7225_4_gram29 box7225_4_gram30
private theorem box7225_4_gram28_checked : box7225_4_gram28.checkToFrom row7225Orientation.signs (fun _ => false) box7225_4_gram22_right = true :=
  Tree.checkToFrom_split_eq box7225_4_gram28_run box7225_4_gram28_left_eq box7225_4_gram28_right_eq box7225_4_gram29_checked box7225_4_gram30_checked

def box7225_4_gram22 : Tree 12 := .split 1 0xa631 0 5 (115041465429007) box7225_4_gram23 box7225_4_gram28
private theorem box7225_4_gram22_checked : box7225_4_gram22.checkToFrom row7225Orientation.signs (fun _ => false) box7225_4_gram20_right = true :=
  Tree.checkToFrom_split_eq box7225_4_gram22_run box7225_4_gram22_left_eq box7225_4_gram22_right_eq box7225_4_gram23_checked box7225_4_gram28_checked

def box7225_4_gram20 : Tree 12 := .split 4 0x6521a1835183a853 3 10 (-40842915935237) box7225_4_gram21 box7225_4_gram22
private theorem box7225_4_gram20_checked : box7225_4_gram20.checkToFrom row7225Orientation.signs (fun _ => false) box7225_4_gram16_right = true :=
  Tree.checkToFrom_split_eq box7225_4_gram20_run box7225_4_gram20_left_eq box7225_4_gram20_right_eq box7225_4_gram21_checked box7225_4_gram22_checked

def box7225_4_gram16 : Tree 12 := .split 0 0x0 3 5 (-88303735957386) box7225_4_gram17 box7225_4_gram20
private theorem box7225_4_gram16_checked : box7225_4_gram16.checkToFrom row7225Orientation.signs (fun _ => false) box7225_4_gram15_left = true :=
  Tree.checkToFrom_split_eq box7225_4_gram16_run box7225_4_gram16_left_eq box7225_4_gram16_right_eq box7225_4_gram17_checked box7225_4_gram20_checked

private def box7225_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_4_gram15_right.bind (run row7225Orientation.signs 32 0xb541b42154a0b570b270b4507530423021305410431042103210b198a0b7ba86b086b165816591a472635163a0638063a853a65386534253a1535062a652b152405140316521b870b570536032605160216087307530613065204310b0868063706350636053b0626052405165215120))).map Grid.toRows)
private def box7225_4_gram33_run0 : Option (Grid 12) := box7225_4_gram33_run0Rows.map Grid.ofRows
private theorem box7225_4_gram33_run0_eq : (box7225_4_gram15_right.bind (run row7225Orientation.signs 32 0xb541b42154a0b570b270b4507530423021305410431042103210b198a0b7ba86b086b165816591a472635163a0638063a853a65386534253a1535062a652b152405140316521b870b570536032605160216087307530613065204310b0868063706350636053b0626052405165215120)) = box7225_4_gram33_run0 := by decide +kernel

private def box7225_4_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_4_gram33_run0.bind (run row7225Orientation.signs 24 0xb541b42154a0b570b270b4507530423021305410431042103210b198a0b7ba86b086b165816591a472635163a0638063))).map Grid.toRows)
private def box7225_4_gram33_run32 : Option (Grid 12) := box7225_4_gram33_run32Rows.map Grid.ofRows
private theorem box7225_4_gram33_run32_eq : (box7225_4_gram33_run0.bind (run row7225Orientation.signs 24 0xb541b42154a0b570b270b4507530423021305410431042103210b198a0b7ba86b086b165816591a472635163a0638063)) = box7225_4_gram33_run32 := by decide +kernel

private theorem box7225_4_gram33_run : box7225_4_gram15_right.bind (run row7225Orientation.signs 56 0xb541b42154a0b570b270b4507530423021305410431042103210b198a0b7ba86b086b165816591a472635163a0638063a853a65386534253a1535062a652b152405140316521b870b570536032605160216087307530613065204310b0868063706350636053b0626052405165215120) = box7225_4_gram33_run32 :=
  run_from_eq row7225Orientation.signs 32 24 0xb541b42154a0b570b270b4507530423021305410431042103210b198a0b7ba86b086b165816591a472635163a0638063a853a65386534253a1535062a652b152405140316521b870b570536032605160216087307530613065204310b0868063706350636053b0626052405165215120 box7225_4_gram33_run0_eq (box7225_4_gram33_run32_eq)

def box7225_4_gram33 : Tree 12 := .close 56 0xb541b42154a0b570b270b4507530423021305410431042103210b198a0b7ba86b086b165816591a472635163a0638063a853a65386534253a1535062a652b152405140316521b870b570536032605160216087307530613065204310b0868063706350636053b0626052405165215120
private theorem box7225_4_gram33_checked : box7225_4_gram33.checkToFrom row7225Orientation.signs (fun _ => false) box7225_4_gram15_right = true :=
  Tree.checkToFrom_close_eq box7225_4_gram33_run (by decide +kernel)

def box7225_4_gram15 : Tree 12 := .split 1 0xa073 0 5 (134468770529227) box7225_4_gram16 box7225_4_gram33
private theorem box7225_4_gram15_checked : box7225_4_gram15.checkToFrom row7225Orientation.signs (fun _ => false) box7225_4_gram13_right = true :=
  Tree.checkToFrom_split_eq box7225_4_gram15_run box7225_4_gram15_left_eq box7225_4_gram15_right_eq box7225_4_gram16_checked box7225_4_gram33_checked

def box7225_4_gram13 : Tree 12 := .split 3 0x652151835163 3 10 (-63780891942564) box7225_4_gram14 box7225_4_gram15
private theorem box7225_4_gram13_checked : box7225_4_gram13.checkToFrom row7225Orientation.signs (fun _ => false) box7225_4_gram12_left = true :=
  Tree.checkToFrom_split_eq box7225_4_gram13_run box7225_4_gram13_left_eq box7225_4_gram13_right_eq box7225_4_gram14_checked box7225_4_gram15_checked

private theorem box7225_4_gram34_run : box7225_4_gram12_right.bind (run row7225Orientation.signs 0 0x0) = box7225_4_gram12_right :=
  run_from_zero row7225Orientation.signs 0 box7225_4_gram12_right

private def box7225_4_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_4_gram12_right 0 0 3 10 (-63780891942564) false).map Grid.toRows)
private def box7225_4_gram34_left : Option (Grid 12) := box7225_4_gram34_leftRows.map Grid.ofRows
private theorem box7225_4_gram34_left_eq : splitChild? row7225Orientation.signs box7225_4_gram12_right 0 0 3 10 (-63780891942564) false = box7225_4_gram34_left := by decide +kernel

private def box7225_4_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_4_gram12_right 0 0 3 10 (-63780891942564) true).map Grid.toRows)
private def box7225_4_gram34_right : Option (Grid 12) := box7225_4_gram34_rightRows.map Grid.ofRows
private theorem box7225_4_gram34_right_eq : splitChild? row7225Orientation.signs box7225_4_gram12_right 0 0 3 10 (-63780891942564) true = box7225_4_gram34_right := by decide +kernel

private def box7225_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_4_gram34_left.bind (run row7225Orientation.signs 9 0x7052726176517251652151702170728575a3))).map Grid.toRows)
private def box7225_4_gram35_run0 : Option (Grid 12) := box7225_4_gram35_run0Rows.map Grid.ofRows
private theorem box7225_4_gram35_run0_eq : (box7225_4_gram34_left.bind (run row7225Orientation.signs 9 0x7052726176517251652151702170728575a3)) = box7225_4_gram35_run0 := by decide +kernel

private theorem box7225_4_gram35_run : box7225_4_gram34_left.bind (run row7225Orientation.signs 9 0x7052726176517251652151702170728575a3) = box7225_4_gram35_run0 :=
  box7225_4_gram35_run0_eq

def box7225_4_gram35 : Tree 12 := .close 9 0x7052726176517251652151702170728575a3
private theorem box7225_4_gram35_checked : box7225_4_gram35.checkToFrom row7225Orientation.signs (fun _ => false) box7225_4_gram34_left = true :=
  Tree.checkToFrom_close_eq box7225_4_gram35_run (by decide +kernel)

private def box7225_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_4_gram34_right.bind (run row7225Orientation.signs 2 0x75a3a853))).map Grid.toRows)
private def box7225_4_gram36_run0 : Option (Grid 12) := box7225_4_gram36_run0Rows.map Grid.ofRows
private theorem box7225_4_gram36_run0_eq : (box7225_4_gram34_right.bind (run row7225Orientation.signs 2 0x75a3a853)) = box7225_4_gram36_run0 := by decide +kernel

private theorem box7225_4_gram36_run : box7225_4_gram34_right.bind (run row7225Orientation.signs 2 0x75a3a853) = box7225_4_gram36_run0 :=
  box7225_4_gram36_run0_eq

private def box7225_4_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_4_gram36_run0 0 0 0 5 (134468770529227) false).map Grid.toRows)
private def box7225_4_gram36_left : Option (Grid 12) := box7225_4_gram36_leftRows.map Grid.ofRows
private theorem box7225_4_gram36_left_eq : splitChild? row7225Orientation.signs box7225_4_gram36_run0 0 0 0 5 (134468770529227) false = box7225_4_gram36_left := by decide +kernel

private def box7225_4_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_4_gram36_run0 0 0 0 5 (134468770529227) true).map Grid.toRows)
private def box7225_4_gram36_right : Option (Grid 12) := box7225_4_gram36_rightRows.map Grid.ofRows
private theorem box7225_4_gram36_right_eq : splitChild? row7225Orientation.signs box7225_4_gram36_run0 0 0 0 5 (134468770529227) true = box7225_4_gram36_right := by decide +kernel

private theorem box7225_4_gram37_run : box7225_4_gram36_left.bind (run row7225Orientation.signs 0 0x0) = box7225_4_gram36_left :=
  run_from_zero row7225Orientation.signs 0 box7225_4_gram36_left

private def box7225_4_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_4_gram36_left 0 0 3 5 (-41371205271069) false).map Grid.toRows)
private def box7225_4_gram37_left : Option (Grid 12) := box7225_4_gram37_leftRows.map Grid.ofRows
private theorem box7225_4_gram37_left_eq : splitChild? row7225Orientation.signs box7225_4_gram36_left 0 0 3 5 (-41371205271069) false = box7225_4_gram37_left := by decide +kernel

private def box7225_4_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_4_gram36_left 0 0 3 5 (-41371205271069) true).map Grid.toRows)
private def box7225_4_gram37_right : Option (Grid 12) := box7225_4_gram37_rightRows.map Grid.ofRows
private theorem box7225_4_gram37_right_eq : splitChild? row7225Orientation.signs box7225_4_gram36_left 0 0 3 5 (-41371205271069) true = box7225_4_gram37_right := by decide +kernel

private def box7225_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_4_gram37_left.bind (run row7225Orientation.signs 6 0xa6856521517075a351835163))).map Grid.toRows)
private def box7225_4_gram38_run0 : Option (Grid 12) := box7225_4_gram38_run0Rows.map Grid.ofRows
private theorem box7225_4_gram38_run0_eq : (box7225_4_gram37_left.bind (run row7225Orientation.signs 6 0xa6856521517075a351835163)) = box7225_4_gram38_run0 := by decide +kernel

private theorem box7225_4_gram38_run : box7225_4_gram37_left.bind (run row7225Orientation.signs 6 0xa6856521517075a351835163) = box7225_4_gram38_run0 :=
  box7225_4_gram38_run0_eq

private def box7225_4_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_4_gram38_run0 0 0 3 10 (-40842915935237) false).map Grid.toRows)
private def box7225_4_gram38_left : Option (Grid 12) := box7225_4_gram38_leftRows.map Grid.ofRows
private theorem box7225_4_gram38_left_eq : splitChild? row7225Orientation.signs box7225_4_gram38_run0 0 0 3 10 (-40842915935237) false = box7225_4_gram38_left := by decide +kernel

private def box7225_4_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_4_gram38_run0 0 0 3 10 (-40842915935237) true).map Grid.toRows)
private def box7225_4_gram38_right : Option (Grid 12) := box7225_4_gram38_rightRows.map Grid.ofRows
private theorem box7225_4_gram38_right_eq : splitChild? row7225Orientation.signs box7225_4_gram38_run0 0 0 3 10 (-40842915935237) true = box7225_4_gram38_right := by decide +kernel

private def box7225_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_4_gram38_left.bind (run row7225Orientation.signs 7 0x321032858265216565a3a673a653))).map Grid.toRows)
private def box7225_4_gram39_run0 : Option (Grid 12) := box7225_4_gram39_run0Rows.map Grid.ofRows
private theorem box7225_4_gram39_run0_eq : (box7225_4_gram38_left.bind (run row7225Orientation.signs 7 0x321032858265216565a3a673a653)) = box7225_4_gram39_run0 := by decide +kernel

private theorem box7225_4_gram39_run : box7225_4_gram38_left.bind (run row7225Orientation.signs 7 0x321032858265216565a3a673a653) = box7225_4_gram39_run0 :=
  box7225_4_gram39_run0_eq

def box7225_4_gram39 : Tree 12 := .close 7 0x321032858265216565a3a673a653
private theorem box7225_4_gram39_checked : box7225_4_gram39.checkToFrom row7225Orientation.signs (fun _ => false) box7225_4_gram38_left = true :=
  Tree.checkToFrom_close_eq box7225_4_gram39_run (by decide +kernel)

private def box7225_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_4_gram38_right.bind (run row7225Orientation.signs 14 0x513232102170326172512170513272513210513221707251517075a3))).map Grid.toRows)
private def box7225_4_gram40_run0 : Option (Grid 12) := box7225_4_gram40_run0Rows.map Grid.ofRows
private theorem box7225_4_gram40_run0_eq : (box7225_4_gram38_right.bind (run row7225Orientation.signs 14 0x513232102170326172512170513272513210513221707251517075a3)) = box7225_4_gram40_run0 := by decide +kernel

private theorem box7225_4_gram40_run : box7225_4_gram38_right.bind (run row7225Orientation.signs 14 0x513232102170326172512170513272513210513221707251517075a3) = box7225_4_gram40_run0 :=
  box7225_4_gram40_run0_eq

private def box7225_4_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_4_gram40_run0 0 0 0 5 (115041465429007) false).map Grid.toRows)
private def box7225_4_gram40_left : Option (Grid 12) := box7225_4_gram40_leftRows.map Grid.ofRows
private theorem box7225_4_gram40_left_eq : splitChild? row7225Orientation.signs box7225_4_gram40_run0 0 0 0 5 (115041465429007) false = box7225_4_gram40_left := by decide +kernel

private def box7225_4_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_4_gram40_run0 0 0 0 5 (115041465429007) true).map Grid.toRows)
private def box7225_4_gram40_right : Option (Grid 12) := box7225_4_gram40_rightRows.map Grid.ofRows
private theorem box7225_4_gram40_right_eq : splitChild? row7225Orientation.signs box7225_4_gram40_run0 0 0 0 5 (115041465429007) true = box7225_4_gram40_right := by decide +kernel

private def box7225_4_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_4_gram40_left.bind (run row7225Orientation.signs 1 0x5130))).map Grid.toRows)
private def box7225_4_gram41_run0 : Option (Grid 12) := box7225_4_gram41_run0Rows.map Grid.ofRows
private theorem box7225_4_gram41_run0_eq : (box7225_4_gram40_left.bind (run row7225Orientation.signs 1 0x5130)) = box7225_4_gram41_run0 := by decide +kernel

private theorem box7225_4_gram41_run : box7225_4_gram40_left.bind (run row7225Orientation.signs 1 0x5130) = box7225_4_gram41_run0 :=
  box7225_4_gram41_run0_eq

def box7225_4_gram41 : Tree 12 := .close 1 0x5130
private theorem box7225_4_gram41_checked : box7225_4_gram41.checkToFrom row7225Orientation.signs (fun _ => false) box7225_4_gram40_left = true :=
  Tree.checkToFrom_close_eq box7225_4_gram41_run (by decide +kernel)

private def box7225_4_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_4_gram40_right.bind (run row7225Orientation.signs 32 0xb154b5a3b4a354a3ba73b5737563b45354a1432142a02130b365b165b1a4a154b5a3ba73b573b163a063a653a253a153605351326032425132514051403165212170513043103210b365b57375637261725140516521517021707250b37670637653a052605265215120))).map Grid.toRows)
private def box7225_4_gram42_run0 : Option (Grid 12) := box7225_4_gram42_run0Rows.map Grid.ofRows
private theorem box7225_4_gram42_run0_eq : (box7225_4_gram40_right.bind (run row7225Orientation.signs 32 0xb154b5a3b4a354a3ba73b5737563b45354a1432142a02130b365b165b1a4a154b5a3ba73b573b163a063a653a253a153605351326032425132514051403165212170513043103210b365b57375637261725140516521517021707250b37670637653a052605265215120)) = box7225_4_gram42_run0 := by decide +kernel

private def box7225_4_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_4_gram42_run0.bind (run row7225Orientation.signs 21 0xb154b5a3b4a354a3ba73b5737563b45354a1432142a02130b365b165b1a4a154b5a3ba73b573b163a063))).map Grid.toRows)
private def box7225_4_gram42_run32 : Option (Grid 12) := box7225_4_gram42_run32Rows.map Grid.ofRows
private theorem box7225_4_gram42_run32_eq : (box7225_4_gram42_run0.bind (run row7225Orientation.signs 21 0xb154b5a3b4a354a3ba73b5737563b45354a1432142a02130b365b165b1a4a154b5a3ba73b573b163a063)) = box7225_4_gram42_run32 := by decide +kernel

private theorem box7225_4_gram42_run : box7225_4_gram40_right.bind (run row7225Orientation.signs 53 0xb154b5a3b4a354a3ba73b5737563b45354a1432142a02130b365b165b1a4a154b5a3ba73b573b163a063a653a253a153605351326032425132514051403165212170513043103210b365b57375637261725140516521517021707250b37670637653a052605265215120) = box7225_4_gram42_run32 :=
  run_from_eq row7225Orientation.signs 32 21 0xb154b5a3b4a354a3ba73b5737563b45354a1432142a02130b365b165b1a4a154b5a3ba73b573b163a063a653a253a153605351326032425132514051403165212170513043103210b365b57375637261725140516521517021707250b37670637653a052605265215120 box7225_4_gram42_run0_eq (box7225_4_gram42_run32_eq)

def box7225_4_gram42 : Tree 12 := .close 53 0xb154b5a3b4a354a3ba73b5737563b45354a1432142a02130b365b165b1a4a154b5a3ba73b573b163a063a653a253a153605351326032425132514051403165212170513043103210b365b57375637261725140516521517021707250b37670637653a052605265215120
private theorem box7225_4_gram42_checked : box7225_4_gram42.checkToFrom row7225Orientation.signs (fun _ => false) box7225_4_gram40_right = true :=
  Tree.checkToFrom_close_eq box7225_4_gram42_run (by decide +kernel)

def box7225_4_gram40 : Tree 12 := .split 14 0x513232102170326172512170513272513210513221707251517075a3 0 5 (115041465429007) box7225_4_gram41 box7225_4_gram42
private theorem box7225_4_gram40_checked : box7225_4_gram40.checkToFrom row7225Orientation.signs (fun _ => false) box7225_4_gram38_right = true :=
  Tree.checkToFrom_split_eq box7225_4_gram40_run box7225_4_gram40_left_eq box7225_4_gram40_right_eq box7225_4_gram41_checked box7225_4_gram42_checked

def box7225_4_gram38 : Tree 12 := .split 6 0xa6856521517075a351835163 3 10 (-40842915935237) box7225_4_gram39 box7225_4_gram40
private theorem box7225_4_gram38_checked : box7225_4_gram38.checkToFrom row7225Orientation.signs (fun _ => false) box7225_4_gram37_left = true :=
  Tree.checkToFrom_split_eq box7225_4_gram38_run box7225_4_gram38_left_eq box7225_4_gram38_right_eq box7225_4_gram39_checked box7225_4_gram40_checked

private def box7225_4_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_4_gram37_right.bind (run row7225Orientation.signs 4 0x5132325151305183))).map Grid.toRows)
private def box7225_4_gram43_run0 : Option (Grid 12) := box7225_4_gram43_run0Rows.map Grid.ofRows
private theorem box7225_4_gram43_run0_eq : (box7225_4_gram37_right.bind (run row7225Orientation.signs 4 0x5132325151305183)) = box7225_4_gram43_run0 := by decide +kernel

private theorem box7225_4_gram43_run : box7225_4_gram37_right.bind (run row7225Orientation.signs 4 0x5132325151305183) = box7225_4_gram43_run0 :=
  box7225_4_gram43_run0_eq

def box7225_4_gram43 : Tree 12 := .close 4 0x5132325151305183
private theorem box7225_4_gram43_checked : box7225_4_gram43.checkToFrom row7225Orientation.signs (fun _ => false) box7225_4_gram37_right = true :=
  Tree.checkToFrom_close_eq box7225_4_gram43_run (by decide +kernel)

def box7225_4_gram37 : Tree 12 := .split 0 0x0 3 5 (-41371205271069) box7225_4_gram38 box7225_4_gram43
private theorem box7225_4_gram37_checked : box7225_4_gram37.checkToFrom row7225Orientation.signs (fun _ => false) box7225_4_gram36_left = true :=
  Tree.checkToFrom_split_eq box7225_4_gram37_run box7225_4_gram37_left_eq box7225_4_gram37_right_eq box7225_4_gram38_checked box7225_4_gram43_checked

private def box7225_4_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_4_gram36_right.bind (run row7225Orientation.signs 32 0xb571b54175215160b450723021303210b19854a6b165b06591a4b5a340a3b0738163a063a653536250626452603254a142a1ba71b571725140317521652142a0b87043703260516061302130321064b996b8a6b7b08676a5a285a865b365a3658265b165a165a065b5a375a3a1838163a063ba53a853a653a253b1725362506260329671726172514031652197807680b870b570437032605160873071306130213075203210a6b7b08691769076a285a865b365b5a375a37063ba53536250626032967182617261725165219780b8702130321096b8a6b7b586b086b365ba53904140316521b380b8704370917021303210b187b586b086a68590414031652197807680b870437021703260516087306130a073907380637063b06260525120))).map Grid.toRows)
private def box7225_4_gram44_run0 : Option (Grid 12) := box7225_4_gram44_run0Rows.map Grid.ofRows
private theorem box7225_4_gram44_run0_eq : (box7225_4_gram36_right.bind (run row7225Orientation.signs 32 0xb571b54175215160b450723021303210b19854a6b165b06591a4b5a340a3b0738163a063a653536250626452603254a142a1ba71b571725140317521652142a0b87043703260516061302130321064b996b8a6b7b08676a5a285a865b365a3658265b165a165a065b5a375a3a1838163a063ba53a853a653a253b1725362506260329671726172514031652197807680b870b570437032605160873071306130213075203210a6b7b08691769076a285a865b365b5a375a37063ba53536250626032967182617261725165219780b8702130321096b8a6b7b586b086b365ba53904140316521b380b8704370917021303210b187b586b086a68590414031652197807680b870437021703260516087306130a073907380637063b06260525120)) = box7225_4_gram44_run0 := by decide +kernel

private def box7225_4_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_4_gram44_run0.bind (run row7225Orientation.signs 32 0xb571b54175215160b450723021303210b19854a6b165b06591a4b5a340a3b0738163a063a653536250626452603254a142a1ba71b571725140317521652142a0b87043703260516061302130321064b996b8a6b7b08676a5a285a865b365a3658265b165a165a065b5a375a3a1838163a063ba53a853a653a253b1725362506260329671726172514031652197807680b870b570437032605160873071306130213075203210a6b7b08691769076a285a865b365b5a375a37063ba53536250626032967182617261725165219780b8702130321096b8a6b7b586b086b365ba53))).map Grid.toRows)
private def box7225_4_gram44_run32 : Option (Grid 12) := box7225_4_gram44_run32Rows.map Grid.ofRows
private theorem box7225_4_gram44_run32_eq : (box7225_4_gram44_run0.bind (run row7225Orientation.signs 32 0xb571b54175215160b450723021303210b19854a6b165b06591a4b5a340a3b0738163a063a653536250626452603254a142a1ba71b571725140317521652142a0b87043703260516061302130321064b996b8a6b7b08676a5a285a865b365a3658265b165a165a065b5a375a3a1838163a063ba53a853a653a253b1725362506260329671726172514031652197807680b870b570437032605160873071306130213075203210a6b7b08691769076a285a865b365b5a375a37063ba53536250626032967182617261725165219780b8702130321096b8a6b7b586b086b365ba53)) = box7225_4_gram44_run32 := by decide +kernel

private def box7225_4_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_4_gram44_run32.bind (run row7225Orientation.signs 32 0xb571b54175215160b450723021303210b19854a6b165b06591a4b5a340a3b0738163a063a653536250626452603254a142a1ba71b571725140317521652142a0b87043703260516061302130321064b996b8a6b7b08676a5a285a865b365a3658265b165a165a065b5a375a3a1838163a063ba53a853a653a253b1725362506260329671726172514031652197807680b870b570437032605160873071306130))).map Grid.toRows)
private def box7225_4_gram44_run64 : Option (Grid 12) := box7225_4_gram44_run64Rows.map Grid.ofRows
private theorem box7225_4_gram44_run64_eq : (box7225_4_gram44_run32.bind (run row7225Orientation.signs 32 0xb571b54175215160b450723021303210b19854a6b165b06591a4b5a340a3b0738163a063a653536250626452603254a142a1ba71b571725140317521652142a0b87043703260516061302130321064b996b8a6b7b08676a5a285a865b365a3658265b165a165a065b5a375a3a1838163a063ba53a853a653a253b1725362506260329671726172514031652197807680b870b570437032605160873071306130)) = box7225_4_gram44_run64 := by decide +kernel

private def box7225_4_gram44_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_4_gram44_run64.bind (run row7225Orientation.signs 32 0xb571b54175215160b450723021303210b19854a6b165b06591a4b5a340a3b0738163a063a653536250626452603254a142a1ba71b571725140317521652142a0b87043703260516061302130321064b996b8a6b7b08676a5a285a865b365a365))).map Grid.toRows)
private def box7225_4_gram44_run96 : Option (Grid 12) := box7225_4_gram44_run96Rows.map Grid.ofRows
private theorem box7225_4_gram44_run96_eq : (box7225_4_gram44_run64.bind (run row7225Orientation.signs 32 0xb571b54175215160b450723021303210b19854a6b165b06591a4b5a340a3b0738163a063a653536250626452603254a142a1ba71b571725140317521652142a0b87043703260516061302130321064b996b8a6b7b08676a5a285a865b365a365)) = box7225_4_gram44_run96 := by decide +kernel

private def box7225_4_gram44_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_4_gram44_run96.bind (run row7225Orientation.signs 16 0xb571b54175215160b450723021303210b19854a6b165b06591a4b5a340a3b073))).map Grid.toRows)
private def box7225_4_gram44_run128 : Option (Grid 12) := box7225_4_gram44_run128Rows.map Grid.ofRows
private theorem box7225_4_gram44_run128_eq : (box7225_4_gram44_run96.bind (run row7225Orientation.signs 16 0xb571b54175215160b450723021303210b19854a6b165b06591a4b5a340a3b073)) = box7225_4_gram44_run128 := by decide +kernel

private theorem box7225_4_gram44_run : box7225_4_gram36_right.bind (run row7225Orientation.signs 144 0xb571b54175215160b450723021303210b19854a6b165b06591a4b5a340a3b0738163a063a653536250626452603254a142a1ba71b571725140317521652142a0b87043703260516061302130321064b996b8a6b7b08676a5a285a865b365a3658265b165a165a065b5a375a3a1838163a063ba53a853a653a253b1725362506260329671726172514031652197807680b870b570437032605160873071306130213075203210a6b7b08691769076a285a865b365b5a375a37063ba53536250626032967182617261725165219780b8702130321096b8a6b7b586b086b365ba53904140316521b380b8704370917021303210b187b586b086a68590414031652197807680b870437021703260516087306130a073907380637063b06260525120) = box7225_4_gram44_run128 :=
  run_from_eq row7225Orientation.signs 32 112 0xb571b54175215160b450723021303210b19854a6b165b06591a4b5a340a3b0738163a063a653536250626452603254a142a1ba71b571725140317521652142a0b87043703260516061302130321064b996b8a6b7b08676a5a285a865b365a3658265b165a165a065b5a375a3a1838163a063ba53a853a653a253b1725362506260329671726172514031652197807680b870b570437032605160873071306130213075203210a6b7b08691769076a285a865b365b5a375a37063ba53536250626032967182617261725165219780b8702130321096b8a6b7b586b086b365ba53904140316521b380b8704370917021303210b187b586b086a68590414031652197807680b870437021703260516087306130a073907380637063b06260525120 box7225_4_gram44_run0_eq (run_from_eq row7225Orientation.signs 32 80 0xb571b54175215160b450723021303210b19854a6b165b06591a4b5a340a3b0738163a063a653536250626452603254a142a1ba71b571725140317521652142a0b87043703260516061302130321064b996b8a6b7b08676a5a285a865b365a3658265b165a165a065b5a375a3a1838163a063ba53a853a653a253b1725362506260329671726172514031652197807680b870b570437032605160873071306130213075203210a6b7b08691769076a285a865b365b5a375a37063ba53536250626032967182617261725165219780b8702130321096b8a6b7b586b086b365ba53 box7225_4_gram44_run32_eq (run_from_eq row7225Orientation.signs 32 48 0xb571b54175215160b450723021303210b19854a6b165b06591a4b5a340a3b0738163a063a653536250626452603254a142a1ba71b571725140317521652142a0b87043703260516061302130321064b996b8a6b7b08676a5a285a865b365a3658265b165a165a065b5a375a3a1838163a063ba53a853a653a253b1725362506260329671726172514031652197807680b870b570437032605160873071306130 box7225_4_gram44_run64_eq (run_from_eq row7225Orientation.signs 32 16 0xb571b54175215160b450723021303210b19854a6b165b06591a4b5a340a3b0738163a063a653536250626452603254a142a1ba71b571725140317521652142a0b87043703260516061302130321064b996b8a6b7b08676a5a285a865b365a365 box7225_4_gram44_run96_eq (box7225_4_gram44_run128_eq))))

def box7225_4_gram44 : Tree 12 := .close 144 0xb571b54175215160b450723021303210b19854a6b165b06591a4b5a340a3b0738163a063a653536250626452603254a142a1ba71b571725140317521652142a0b87043703260516061302130321064b996b8a6b7b08676a5a285a865b365a3658265b165a165a065b5a375a3a1838163a063ba53a853a653a253b1725362506260329671726172514031652197807680b870b570437032605160873071306130213075203210a6b7b08691769076a285a865b365b5a375a37063ba53536250626032967182617261725165219780b8702130321096b8a6b7b586b086b365ba53904140316521b380b8704370917021303210b187b586b086a68590414031652197807680b870437021703260516087306130a073907380637063b06260525120
private theorem box7225_4_gram44_checked : box7225_4_gram44.checkToFrom row7225Orientation.signs (fun _ => false) box7225_4_gram36_right = true :=
  Tree.checkToFrom_close_eq box7225_4_gram44_run (by decide +kernel)

def box7225_4_gram36 : Tree 12 := .split 2 0x75a3a853 0 5 (134468770529227) box7225_4_gram37 box7225_4_gram44
private theorem box7225_4_gram36_checked : box7225_4_gram36.checkToFrom row7225Orientation.signs (fun _ => false) box7225_4_gram34_right = true :=
  Tree.checkToFrom_split_eq box7225_4_gram36_run box7225_4_gram36_left_eq box7225_4_gram36_right_eq box7225_4_gram37_checked box7225_4_gram44_checked

def box7225_4_gram34 : Tree 12 := .split 0 0x0 3 10 (-63780891942564) box7225_4_gram35 box7225_4_gram36
private theorem box7225_4_gram34_checked : box7225_4_gram34.checkToFrom row7225Orientation.signs (fun _ => false) box7225_4_gram12_right = true :=
  Tree.checkToFrom_split_eq box7225_4_gram34_run box7225_4_gram34_left_eq box7225_4_gram34_right_eq box7225_4_gram35_checked box7225_4_gram36_checked

def box7225_4_gram12 : Tree 12 := .split 9 0x752151868265652151866521518660525120 3 5 (-64837470614227) box7225_4_gram13 box7225_4_gram34
private theorem box7225_4_gram12_checked : box7225_4_gram12.checkToFrom row7225Orientation.signs (fun _ => false) box7225_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box7225_4_gram12_run box7225_4_gram12_left_eq box7225_4_gram12_right_eq box7225_4_gram13_checked box7225_4_gram34_checked

def box7225_4_gram4 : Tree 12 := .split 0 0x0 0 5 (95614160328788) box7225_4_gram5 box7225_4_gram12
theorem box7225_4_gram4_checked : box7225_4_gram4.checkToFrom row7225Orientation.signs (fun _ => false) box7225_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box7225_4_gram4_run box7225_4_gram4_left_eq box7225_4_gram4_right_eq box7225_4_gram5_checked box7225_4_gram12_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
