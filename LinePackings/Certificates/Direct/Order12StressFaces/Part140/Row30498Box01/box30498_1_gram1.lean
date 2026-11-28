module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box01.Bounds

/-! # Gram checks for row 30498 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram0_left.bind (run row30498Orientation.signs 3 0xb2a6a082a572))).map Grid.toRows)
private def box30498_1_gram1_run0 : Option (Grid 12) := box30498_1_gram1_run0Rows.map Grid.ofRows
private theorem box30498_1_gram1_run0_eq : (box30498_1_gram0_left.bind (run row30498Orientation.signs 3 0xb2a6a082a572)) = box30498_1_gram1_run0 := by decide +kernel

private theorem box30498_1_gram1_run : box30498_1_gram0_left.bind (run row30498Orientation.signs 3 0xb2a6a082a572) = box30498_1_gram1_run0 :=
  box30498_1_gram1_run0_eq

private def box30498_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_1_gram1_run0 0 0 5 10 (82113814793138) false).map Grid.toRows)
private def box30498_1_gram1_left : Option (Grid 12) := box30498_1_gram1_leftRows.map Grid.ofRows
private theorem box30498_1_gram1_left_eq : splitChild? row30498Orientation.signs box30498_1_gram1_run0 0 0 5 10 (82113814793138) false = box30498_1_gram1_left := by decide +kernel

private def box30498_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_1_gram1_run0 0 0 5 10 (82113814793138) true).map Grid.toRows)
private def box30498_1_gram1_right : Option (Grid 12) := box30498_1_gram1_rightRows.map Grid.ofRows
private theorem box30498_1_gram1_right_eq : splitChild? row30498Orientation.signs box30498_1_gram1_run0 0 0 5 10 (82113814793138) true = box30498_1_gram1_right := by decide +kernel

private def box30498_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram1_left.bind (run row30498Orientation.signs 2 0x32a7a382))).map Grid.toRows)
private def box30498_1_gram2_run0 : Option (Grid 12) := box30498_1_gram2_run0Rows.map Grid.ofRows
private theorem box30498_1_gram2_run0_eq : (box30498_1_gram1_left.bind (run row30498Orientation.signs 2 0x32a7a382)) = box30498_1_gram2_run0 := by decide +kernel

private theorem box30498_1_gram2_run : box30498_1_gram1_left.bind (run row30498Orientation.signs 2 0x32a7a382) = box30498_1_gram2_run0 :=
  box30498_1_gram2_run0_eq

private def box30498_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_1_gram2_run0 0 0 5 10 (48397274511389) false).map Grid.toRows)
private def box30498_1_gram2_left : Option (Grid 12) := box30498_1_gram2_leftRows.map Grid.ofRows
private theorem box30498_1_gram2_left_eq : splitChild? row30498Orientation.signs box30498_1_gram2_run0 0 0 5 10 (48397274511389) false = box30498_1_gram2_left := by decide +kernel

private def box30498_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_1_gram2_run0 0 0 5 10 (48397274511389) true).map Grid.toRows)
private def box30498_1_gram2_right : Option (Grid 12) := box30498_1_gram2_rightRows.map Grid.ofRows
private theorem box30498_1_gram2_right_eq : splitChild? row30498Orientation.signs box30498_1_gram2_run0 0 0 5 10 (48397274511389) true = box30498_1_gram2_right := by decide +kernel

private def box30498_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram2_left.bind (run row30498Orientation.signs 14 0x65a0a072a28050a8a072a280a072a280a072a280b7a5b2a5a0727032))).map Grid.toRows)
private def box30498_1_gram3_run0 : Option (Grid 12) := box30498_1_gram3_run0Rows.map Grid.ofRows
private theorem box30498_1_gram3_run0_eq : (box30498_1_gram2_left.bind (run row30498Orientation.signs 14 0x65a0a072a28050a8a072a280a072a280a072a280b7a5b2a5a0727032)) = box30498_1_gram3_run0 := by decide +kernel

private theorem box30498_1_gram3_run : box30498_1_gram2_left.bind (run row30498Orientation.signs 14 0x65a0a072a28050a8a072a280a072a280a072a280b7a5b2a5a0727032) = box30498_1_gram3_run0 :=
  box30498_1_gram3_run0_eq

private def box30498_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_1_gram3_run0 0 0 2 10 (-135173809822783) false).map Grid.toRows)
private def box30498_1_gram3_left : Option (Grid 12) := box30498_1_gram3_leftRows.map Grid.ofRows
private theorem box30498_1_gram3_left_eq : splitChild? row30498Orientation.signs box30498_1_gram3_run0 0 0 2 10 (-135173809822783) false = box30498_1_gram3_left := by decide +kernel

private def box30498_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_1_gram3_run0 0 0 2 10 (-135173809822783) true).map Grid.toRows)
private def box30498_1_gram3_right : Option (Grid 12) := box30498_1_gram3_rightRows.map Grid.ofRows
private theorem box30498_1_gram3_right_eq : splitChild? row30498Orientation.signs box30498_1_gram3_run0 0 0 2 10 (-135173809822783) true = box30498_1_gram3_right := by decide +kernel

private def box30498_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram3_left.bind (run row30498Orientation.signs 3 0x732032a7a382))).map Grid.toRows)
private def box30498_1_gram4_run0 : Option (Grid 12) := box30498_1_gram4_run0Rows.map Grid.ofRows
private theorem box30498_1_gram4_run0_eq : (box30498_1_gram3_left.bind (run row30498Orientation.signs 3 0x732032a7a382)) = box30498_1_gram4_run0 := by decide +kernel

private theorem box30498_1_gram4_run : box30498_1_gram3_left.bind (run row30498Orientation.signs 3 0x732032a7a382) = box30498_1_gram4_run0 :=
  box30498_1_gram4_run0_eq

def box30498_1_gram4 : Tree 12 := .close 3 0x732032a7a382
private theorem box30498_1_gram4_checked : box30498_1_gram4.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box30498_1_gram4_run (by decide +kernel)

private def box30498_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram3_right.bind (run row30498Orientation.signs 32 0xb79497b1b471b7417120b49774a5b475917421537032547132a0712053a832a774a5a3827032547132a0a320712032a7a382703232a032a7a382b762756232a0215050a876a265a250a2a072))).map Grid.toRows)
private def box30498_1_gram5_run0 : Option (Grid 12) := box30498_1_gram5_run0Rows.map Grid.ofRows
private theorem box30498_1_gram5_run0_eq : (box30498_1_gram3_right.bind (run row30498Orientation.signs 32 0xb79497b1b471b7417120b49774a5b475917421537032547132a0712053a832a774a5a3827032547132a0a320712032a7a382703232a032a7a382b762756232a0215050a876a265a250a2a072)) = box30498_1_gram5_run0 := by decide +kernel

private def box30498_1_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram5_run0.bind (run row30498Orientation.signs 6 0xb79497b1b471b7417120b497))).map Grid.toRows)
private def box30498_1_gram5_run32 : Option (Grid 12) := box30498_1_gram5_run32Rows.map Grid.ofRows
private theorem box30498_1_gram5_run32_eq : (box30498_1_gram5_run0.bind (run row30498Orientation.signs 6 0xb79497b1b471b7417120b497)) = box30498_1_gram5_run32 := by decide +kernel

private theorem box30498_1_gram5_run : box30498_1_gram3_right.bind (run row30498Orientation.signs 38 0xb79497b1b471b7417120b49774a5b475917421537032547132a0712053a832a774a5a3827032547132a0a320712032a7a382703232a032a7a382b762756232a0215050a876a265a250a2a072) = box30498_1_gram5_run32 :=
  run_from_eq row30498Orientation.signs 32 6 0xb79497b1b471b7417120b49774a5b475917421537032547132a0712053a832a774a5a3827032547132a0a320712032a7a382703232a032a7a382b762756232a0215050a876a265a250a2a072 box30498_1_gram5_run0_eq (box30498_1_gram5_run32_eq)

def box30498_1_gram5 : Tree 12 := .close 38 0xb79497b1b471b7417120b49774a5b475917421537032547132a0712053a832a774a5a3827032547132a0a320712032a7a382703232a032a7a382b762756232a0215050a876a265a250a2a072
private theorem box30498_1_gram5_checked : box30498_1_gram5.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_gram3_right = true :=
  Tree.checkToFrom_close_eq box30498_1_gram5_run (by decide +kernel)

def box30498_1_gram3 : Tree 12 := .split 14 0x65a0a072a28050a8a072a280a072a280a072a280b7a5b2a5a0727032 2 10 (-135173809822783) box30498_1_gram4 box30498_1_gram5
private theorem box30498_1_gram3_checked : box30498_1_gram3.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box30498_1_gram3_run box30498_1_gram3_left_eq box30498_1_gram3_right_eq box30498_1_gram4_checked box30498_1_gram5_checked

private def box30498_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram2_right.bind (run row30498Orientation.signs 7 0x32a7a072a280b7a5b2a5a0727032))).map Grid.toRows)
private def box30498_1_gram6_run0 : Option (Grid 12) := box30498_1_gram6_run0Rows.map Grid.ofRows
private theorem box30498_1_gram6_run0_eq : (box30498_1_gram2_right.bind (run row30498Orientation.signs 7 0x32a7a072a280b7a5b2a5a0727032)) = box30498_1_gram6_run0 := by decide +kernel

private theorem box30498_1_gram6_run : box30498_1_gram2_right.bind (run row30498Orientation.signs 7 0x32a7a072a280b7a5b2a5a0727032) = box30498_1_gram6_run0 :=
  box30498_1_gram6_run0_eq

private def box30498_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_1_gram6_run0 0 0 2 10 (-135173809822783) false).map Grid.toRows)
private def box30498_1_gram6_left : Option (Grid 12) := box30498_1_gram6_leftRows.map Grid.ofRows
private theorem box30498_1_gram6_left_eq : splitChild? row30498Orientation.signs box30498_1_gram6_run0 0 0 2 10 (-135173809822783) false = box30498_1_gram6_left := by decide +kernel

private def box30498_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_1_gram6_run0 0 0 2 10 (-135173809822783) true).map Grid.toRows)
private def box30498_1_gram6_right : Option (Grid 12) := box30498_1_gram6_rightRows.map Grid.ofRows
private theorem box30498_1_gram6_right_eq : splitChild? row30498Orientation.signs box30498_1_gram6_run0 0 0 2 10 (-135173809822783) true = box30498_1_gram6_right := by decide +kernel

private def box30498_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram6_left.bind (run row30498Orientation.signs 4 0x732032a7a382a320))).map Grid.toRows)
private def box30498_1_gram7_run0 : Option (Grid 12) := box30498_1_gram7_run0Rows.map Grid.ofRows
private theorem box30498_1_gram7_run0_eq : (box30498_1_gram6_left.bind (run row30498Orientation.signs 4 0x732032a7a382a320)) = box30498_1_gram7_run0 := by decide +kernel

private theorem box30498_1_gram7_run : box30498_1_gram6_left.bind (run row30498Orientation.signs 4 0x732032a7a382a320) = box30498_1_gram7_run0 :=
  box30498_1_gram7_run0_eq

def box30498_1_gram7 : Tree 12 := .close 4 0x732032a7a382a320
private theorem box30498_1_gram7_checked : box30498_1_gram7.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box30498_1_gram7_run (by decide +kernel)

private def box30498_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram6_right.bind (run row30498Orientation.signs 21 0xa510a1b4a154547171205497217571b47032712095b732a7b497a382b762703232a076a250a2a072ba62))).map Grid.toRows)
private def box30498_1_gram8_run0 : Option (Grid 12) := box30498_1_gram8_run0Rows.map Grid.ofRows
private theorem box30498_1_gram8_run0_eq : (box30498_1_gram6_right.bind (run row30498Orientation.signs 21 0xa510a1b4a154547171205497217571b47032712095b732a7b497a382b762703232a076a250a2a072ba62)) = box30498_1_gram8_run0 := by decide +kernel

private theorem box30498_1_gram8_run : box30498_1_gram6_right.bind (run row30498Orientation.signs 21 0xa510a1b4a154547171205497217571b47032712095b732a7b497a382b762703232a076a250a2a072ba62) = box30498_1_gram8_run0 :=
  box30498_1_gram8_run0_eq

def box30498_1_gram8 : Tree 12 := .close 21 0xa510a1b4a154547171205497217571b47032712095b732a7b497a382b762703232a076a250a2a072ba62
private theorem box30498_1_gram8_checked : box30498_1_gram8.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_gram6_right = true :=
  Tree.checkToFrom_close_eq box30498_1_gram8_run (by decide +kernel)

def box30498_1_gram6 : Tree 12 := .split 7 0x32a7a072a280b7a5b2a5a0727032 2 10 (-135173809822783) box30498_1_gram7 box30498_1_gram8
private theorem box30498_1_gram6_checked : box30498_1_gram6.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box30498_1_gram6_run box30498_1_gram6_left_eq box30498_1_gram6_right_eq box30498_1_gram7_checked box30498_1_gram8_checked

def box30498_1_gram2 : Tree 12 := .split 2 0x32a7a382 5 10 (48397274511389) box30498_1_gram3 box30498_1_gram6
private theorem box30498_1_gram2_checked : box30498_1_gram2.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box30498_1_gram2_run box30498_1_gram2_left_eq box30498_1_gram2_right_eq box30498_1_gram3_checked box30498_1_gram6_checked

private def box30498_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram1_right.bind (run row30498Orientation.signs 18 0x504140ba54b7b497b7a5b762b052405176a250a2a072ba62703232a7a2b6b2a5a382ba52))).map Grid.toRows)
private def box30498_1_gram9_run0 : Option (Grid 12) := box30498_1_gram9_run0Rows.map Grid.ofRows
private theorem box30498_1_gram9_run0_eq : (box30498_1_gram1_right.bind (run row30498Orientation.signs 18 0x504140ba54b7b497b7a5b762b052405176a250a2a072ba62703232a7a2b6b2a5a382ba52)) = box30498_1_gram9_run0 := by decide +kernel

private theorem box30498_1_gram9_run : box30498_1_gram1_right.bind (run row30498Orientation.signs 18 0x504140ba54b7b497b7a5b762b052405176a250a2a072ba62703232a7a2b6b2a5a382ba52) = box30498_1_gram9_run0 :=
  box30498_1_gram9_run0_eq

def box30498_1_gram9 : Tree 12 := .close 18 0x504140ba54b7b497b7a5b762b052405176a250a2a072ba62703232a7a2b6b2a5a382ba52
private theorem box30498_1_gram9_checked : box30498_1_gram9.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box30498_1_gram9_run (by decide +kernel)

def box30498_1_gram1 : Tree 12 := .split 3 0xb2a6a082a572 5 10 (82113814793138) box30498_1_gram2 box30498_1_gram9
theorem box30498_1_gram1_checked : box30498_1_gram1.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box30498_1_gram1_run box30498_1_gram1_left_eq box30498_1_gram1_right_eq box30498_1_gram2_checked box30498_1_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
