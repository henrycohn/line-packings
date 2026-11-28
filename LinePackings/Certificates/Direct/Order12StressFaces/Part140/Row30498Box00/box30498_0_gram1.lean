module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box00.Bounds

/-! # Gram checks for row 30498 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram0_left.bind (run row30498Orientation.signs 13 0xa072a280a072a280a072a280a072703232a7b2a6a382a082a572))).map Grid.toRows)
private def box30498_0_gram1_run0 : Option (Grid 12) := box30498_0_gram1_run0Rows.map Grid.ofRows
private theorem box30498_0_gram1_run0_eq : (box30498_0_gram0_left.bind (run row30498Orientation.signs 13 0xa072a280a072a280a072a280a072703232a7b2a6a382a082a572)) = box30498_0_gram1_run0 := by decide +kernel

private theorem box30498_0_gram1_run : box30498_0_gram0_left.bind (run row30498Orientation.signs 13 0xa072a280a072a280a072a280a072703232a7b2a6a382a082a572) = box30498_0_gram1_run0 :=
  box30498_0_gram1_run0_eq

private def box30498_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_0_gram1_run0 0 0 5 10 (82219221017798) false).map Grid.toRows)
private def box30498_0_gram1_left : Option (Grid 12) := box30498_0_gram1_leftRows.map Grid.ofRows
private theorem box30498_0_gram1_left_eq : splitChild? row30498Orientation.signs box30498_0_gram1_run0 0 0 5 10 (82219221017798) false = box30498_0_gram1_left := by decide +kernel

private def box30498_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_0_gram1_run0 0 0 5 10 (82219221017798) true).map Grid.toRows)
private def box30498_0_gram1_right : Option (Grid 12) := box30498_0_gram1_rightRows.map Grid.ofRows
private theorem box30498_0_gram1_right_eq : splitChild? row30498Orientation.signs box30498_0_gram1_run0 0 0 5 10 (82219221017798) true = box30498_0_gram1_right := by decide +kernel

private theorem box30498_0_gram2_run : box30498_0_gram1_left.bind (run row30498Orientation.signs 0 0x0) = box30498_0_gram1_left :=
  run_from_zero row30498Orientation.signs 0 box30498_0_gram1_left

private def box30498_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_0_gram1_left 0 0 5 10 (47914549545854) false).map Grid.toRows)
private def box30498_0_gram2_left : Option (Grid 12) := box30498_0_gram2_leftRows.map Grid.ofRows
private theorem box30498_0_gram2_left_eq : splitChild? row30498Orientation.signs box30498_0_gram1_left 0 0 5 10 (47914549545854) false = box30498_0_gram2_left := by decide +kernel

private def box30498_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_0_gram1_left 0 0 5 10 (47914549545854) true).map Grid.toRows)
private def box30498_0_gram2_right : Option (Grid 12) := box30498_0_gram2_rightRows.map Grid.ofRows
private theorem box30498_0_gram2_right_eq : splitChild? row30498Orientation.signs box30498_0_gram1_left 0 0 5 10 (47914549545854) true = box30498_0_gram2_right := by decide +kernel

private def box30498_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram2_left.bind (run row30498Orientation.signs 9 0x65a050a8a072a280a072a280b2a5a072a280))).map Grid.toRows)
private def box30498_0_gram3_run0 : Option (Grid 12) := box30498_0_gram3_run0Rows.map Grid.ofRows
private theorem box30498_0_gram3_run0_eq : (box30498_0_gram2_left.bind (run row30498Orientation.signs 9 0x65a050a8a072a280a072a280b2a5a072a280)) = box30498_0_gram3_run0 := by decide +kernel

private theorem box30498_0_gram3_run : box30498_0_gram2_left.bind (run row30498Orientation.signs 9 0x65a050a8a072a280a072a280b2a5a072a280) = box30498_0_gram3_run0 :=
  box30498_0_gram3_run0_eq

private def box30498_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_0_gram3_run0 0 0 2 10 (-136337510743933) false).map Grid.toRows)
private def box30498_0_gram3_left : Option (Grid 12) := box30498_0_gram3_leftRows.map Grid.ofRows
private theorem box30498_0_gram3_left_eq : splitChild? row30498Orientation.signs box30498_0_gram3_run0 0 0 2 10 (-136337510743933) false = box30498_0_gram3_left := by decide +kernel

private def box30498_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_0_gram3_run0 0 0 2 10 (-136337510743933) true).map Grid.toRows)
private def box30498_0_gram3_right : Option (Grid 12) := box30498_0_gram3_rightRows.map Grid.ofRows
private theorem box30498_0_gram3_right_eq : splitChild? row30498Orientation.signs box30498_0_gram3_run0 0 0 2 10 (-136337510743933) true = box30498_0_gram3_right := by decide +kernel

private def box30498_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram3_left.bind (run row30498Orientation.signs 3 0x732032a7a382))).map Grid.toRows)
private def box30498_0_gram4_run0 : Option (Grid 12) := box30498_0_gram4_run0Rows.map Grid.ofRows
private theorem box30498_0_gram4_run0_eq : (box30498_0_gram3_left.bind (run row30498Orientation.signs 3 0x732032a7a382)) = box30498_0_gram4_run0 := by decide +kernel

private theorem box30498_0_gram4_run : box30498_0_gram3_left.bind (run row30498Orientation.signs 3 0x732032a7a382) = box30498_0_gram4_run0 :=
  box30498_0_gram4_run0_eq

def box30498_0_gram4 : Tree 12 := .close 3 0x732032a7a382
private theorem box30498_0_gram4_checked : box30498_0_gram4.checkToFrom row30498Orientation.signs (fun _ => false) box30498_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box30498_0_gram4_run (by decide +kernel)

private def box30498_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram3_right.bind (run row30498Orientation.signs 32 0x53a832a774a52153a3827032547132a0a320712032a774a52153a382547132a0712053a8a082703254a182a0a32032a7a175a38232a07120703232a7a3826072b762756232a0215050a876a265a250a2a072))).map Grid.toRows)
private def box30498_0_gram5_run0 : Option (Grid 12) := box30498_0_gram5_run0Rows.map Grid.ofRows
private theorem box30498_0_gram5_run0_eq : (box30498_0_gram3_right.bind (run row30498Orientation.signs 32 0x53a832a774a52153a3827032547132a0a320712032a774a52153a382547132a0712053a8a082703254a182a0a32032a7a175a38232a07120703232a7a3826072b762756232a0215050a876a265a250a2a072)) = box30498_0_gram5_run0 := by decide +kernel

private def box30498_0_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram5_run0.bind (run row30498Orientation.signs 9 0x53a832a774a52153a3827032547132a0a320))).map Grid.toRows)
private def box30498_0_gram5_run32 : Option (Grid 12) := box30498_0_gram5_run32Rows.map Grid.ofRows
private theorem box30498_0_gram5_run32_eq : (box30498_0_gram5_run0.bind (run row30498Orientation.signs 9 0x53a832a774a52153a3827032547132a0a320)) = box30498_0_gram5_run32 := by decide +kernel

private theorem box30498_0_gram5_run : box30498_0_gram3_right.bind (run row30498Orientation.signs 41 0x53a832a774a52153a3827032547132a0a320712032a774a52153a382547132a0712053a8a082703254a182a0a32032a7a175a38232a07120703232a7a3826072b762756232a0215050a876a265a250a2a072) = box30498_0_gram5_run32 :=
  run_from_eq row30498Orientation.signs 32 9 0x53a832a774a52153a3827032547132a0a320712032a774a52153a382547132a0712053a8a082703254a182a0a32032a7a175a38232a07120703232a7a3826072b762756232a0215050a876a265a250a2a072 box30498_0_gram5_run0_eq (box30498_0_gram5_run32_eq)

private def box30498_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_0_gram5_run32 0 0 5 10 (30762213809882) false).map Grid.toRows)
private def box30498_0_gram5_left : Option (Grid 12) := box30498_0_gram5_leftRows.map Grid.ofRows
private theorem box30498_0_gram5_left_eq : splitChild? row30498Orientation.signs box30498_0_gram5_run32 0 0 5 10 (30762213809882) false = box30498_0_gram5_left := by decide +kernel

private def box30498_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_0_gram5_run32 0 0 5 10 (30762213809882) true).map Grid.toRows)
private def box30498_0_gram5_right : Option (Grid 12) := box30498_0_gram5_rightRows.map Grid.ofRows
private theorem box30498_0_gram5_right_eq : splitChild? row30498Orientation.signs box30498_0_gram5_run32 0 0 5 10 (30762213809882) true = box30498_0_gram5_right := by decide +kernel

private def box30498_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram5_left.bind (run row30498Orientation.signs 21 0xba74ba54b791b4715471b741712054b791b7b497b7a574a571a59174a154215375627032547165a07120))).map Grid.toRows)
private def box30498_0_gram6_run0 : Option (Grid 12) := box30498_0_gram6_run0Rows.map Grid.ofRows
private theorem box30498_0_gram6_run0_eq : (box30498_0_gram5_left.bind (run row30498Orientation.signs 21 0xba74ba54b791b4715471b741712054b791b7b497b7a574a571a59174a154215375627032547165a07120)) = box30498_0_gram6_run0 := by decide +kernel

private theorem box30498_0_gram6_run : box30498_0_gram5_left.bind (run row30498Orientation.signs 21 0xba74ba54b791b4715471b741712054b791b7b497b7a574a571a59174a154215375627032547165a07120) = box30498_0_gram6_run0 :=
  box30498_0_gram6_run0_eq

def box30498_0_gram6 : Tree 12 := .close 21 0xba74ba54b791b4715471b741712054b791b7b497b7a574a571a59174a154215375627032547165a07120
private theorem box30498_0_gram6_checked : box30498_0_gram6.checkToFrom row30498Orientation.signs (fun _ => false) box30498_0_gram5_left = true :=
  Tree.checkToFrom_close_eq box30498_0_gram6_run (by decide +kernel)

private def box30498_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram5_right.bind (run row30498Orientation.signs 8 0xb794b791b471b741b497b7a574a59174))).map Grid.toRows)
private def box30498_0_gram7_run0 : Option (Grid 12) := box30498_0_gram7_run0Rows.map Grid.ofRows
private theorem box30498_0_gram7_run0_eq : (box30498_0_gram5_right.bind (run row30498Orientation.signs 8 0xb794b791b471b741b497b7a574a59174)) = box30498_0_gram7_run0 := by decide +kernel

private theorem box30498_0_gram7_run : box30498_0_gram5_right.bind (run row30498Orientation.signs 8 0xb794b791b471b741b497b7a574a59174) = box30498_0_gram7_run0 :=
  box30498_0_gram7_run0_eq

def box30498_0_gram7 : Tree 12 := .close 8 0xb794b791b471b741b497b7a574a59174
private theorem box30498_0_gram7_checked : box30498_0_gram7.checkToFrom row30498Orientation.signs (fun _ => false) box30498_0_gram5_right = true :=
  Tree.checkToFrom_close_eq box30498_0_gram7_run (by decide +kernel)

def box30498_0_gram5 : Tree 12 := .split 41 0x53a832a774a52153a3827032547132a0a320712032a774a52153a382547132a0712053a8a082703254a182a0a32032a7a175a38232a07120703232a7a3826072b762756232a0215050a876a265a250a2a072 5 10 (30762213809882) box30498_0_gram6 box30498_0_gram7
private theorem box30498_0_gram5_checked : box30498_0_gram5.checkToFrom row30498Orientation.signs (fun _ => false) box30498_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box30498_0_gram5_run box30498_0_gram5_left_eq box30498_0_gram5_right_eq box30498_0_gram6_checked box30498_0_gram7_checked

def box30498_0_gram3 : Tree 12 := .split 9 0x65a050a8a072a280a072a280b2a5a072a280 2 10 (-136337510743933) box30498_0_gram4 box30498_0_gram5
private theorem box30498_0_gram3_checked : box30498_0_gram3.checkToFrom row30498Orientation.signs (fun _ => false) box30498_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box30498_0_gram3_run box30498_0_gram3_left_eq box30498_0_gram3_right_eq box30498_0_gram4_checked box30498_0_gram5_checked

private def box30498_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram2_right.bind (run row30498Orientation.signs 3 0x32a7b7a5b2a5))).map Grid.toRows)
private def box30498_0_gram8_run0 : Option (Grid 12) := box30498_0_gram8_run0Rows.map Grid.ofRows
private theorem box30498_0_gram8_run0_eq : (box30498_0_gram2_right.bind (run row30498Orientation.signs 3 0x32a7b7a5b2a5)) = box30498_0_gram8_run0 := by decide +kernel

private theorem box30498_0_gram8_run : box30498_0_gram2_right.bind (run row30498Orientation.signs 3 0x32a7b7a5b2a5) = box30498_0_gram8_run0 :=
  box30498_0_gram8_run0_eq

private def box30498_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_0_gram8_run0 0 0 2 10 (-136337510743933) false).map Grid.toRows)
private def box30498_0_gram8_left : Option (Grid 12) := box30498_0_gram8_leftRows.map Grid.ofRows
private theorem box30498_0_gram8_left_eq : splitChild? row30498Orientation.signs box30498_0_gram8_run0 0 0 2 10 (-136337510743933) false = box30498_0_gram8_left := by decide +kernel

private def box30498_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_0_gram8_run0 0 0 2 10 (-136337510743933) true).map Grid.toRows)
private def box30498_0_gram8_right : Option (Grid 12) := box30498_0_gram8_rightRows.map Grid.ofRows
private theorem box30498_0_gram8_right_eq : splitChild? row30498Orientation.signs box30498_0_gram8_run0 0 0 2 10 (-136337510743933) true = box30498_0_gram8_right := by decide +kernel

private def box30498_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram8_left.bind (run row30498Orientation.signs 3 0x732032a7a382))).map Grid.toRows)
private def box30498_0_gram9_run0 : Option (Grid 12) := box30498_0_gram9_run0Rows.map Grid.ofRows
private theorem box30498_0_gram9_run0_eq : (box30498_0_gram8_left.bind (run row30498Orientation.signs 3 0x732032a7a382)) = box30498_0_gram9_run0 := by decide +kernel

private theorem box30498_0_gram9_run : box30498_0_gram8_left.bind (run row30498Orientation.signs 3 0x732032a7a382) = box30498_0_gram9_run0 :=
  box30498_0_gram9_run0_eq

def box30498_0_gram9 : Tree 12 := .close 3 0x732032a7a382
private theorem box30498_0_gram9_checked : box30498_0_gram9.checkToFrom row30498Orientation.signs (fun _ => false) box30498_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box30498_0_gram9_run (by decide +kernel)

private def box30498_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram8_right.bind (run row30498Orientation.signs 19 0xa510a1b4a154547171205497217571b4712095b7b4972153b762703232a076a250a2a072ba62))).map Grid.toRows)
private def box30498_0_gram10_run0 : Option (Grid 12) := box30498_0_gram10_run0Rows.map Grid.ofRows
private theorem box30498_0_gram10_run0_eq : (box30498_0_gram8_right.bind (run row30498Orientation.signs 19 0xa510a1b4a154547171205497217571b4712095b7b4972153b762703232a076a250a2a072ba62)) = box30498_0_gram10_run0 := by decide +kernel

private theorem box30498_0_gram10_run : box30498_0_gram8_right.bind (run row30498Orientation.signs 19 0xa510a1b4a154547171205497217571b4712095b7b4972153b762703232a076a250a2a072ba62) = box30498_0_gram10_run0 :=
  box30498_0_gram10_run0_eq

def box30498_0_gram10 : Tree 12 := .close 19 0xa510a1b4a154547171205497217571b4712095b7b4972153b762703232a076a250a2a072ba62
private theorem box30498_0_gram10_checked : box30498_0_gram10.checkToFrom row30498Orientation.signs (fun _ => false) box30498_0_gram8_right = true :=
  Tree.checkToFrom_close_eq box30498_0_gram10_run (by decide +kernel)

def box30498_0_gram8 : Tree 12 := .split 3 0x32a7b7a5b2a5 2 10 (-136337510743933) box30498_0_gram9 box30498_0_gram10
private theorem box30498_0_gram8_checked : box30498_0_gram8.checkToFrom row30498Orientation.signs (fun _ => false) box30498_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box30498_0_gram8_run box30498_0_gram8_left_eq box30498_0_gram8_right_eq box30498_0_gram9_checked box30498_0_gram10_checked

def box30498_0_gram2 : Tree 12 := .split 0 0x0 5 10 (47914549545854) box30498_0_gram3 box30498_0_gram8
private theorem box30498_0_gram2_checked : box30498_0_gram2.checkToFrom row30498Orientation.signs (fun _ => false) box30498_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box30498_0_gram2_run box30498_0_gram2_left_eq box30498_0_gram2_right_eq box30498_0_gram3_checked box30498_0_gram8_checked

private def box30498_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram1_right.bind (run row30498Orientation.signs 25 0xa052504140ba54b7b497b762b052504140ba54b7b49776a250a2a072ba62b762b052a2b6b7a576a5b2a576a250a2ba52a280))).map Grid.toRows)
private def box30498_0_gram11_run0 : Option (Grid 12) := box30498_0_gram11_run0Rows.map Grid.ofRows
private theorem box30498_0_gram11_run0_eq : (box30498_0_gram1_right.bind (run row30498Orientation.signs 25 0xa052504140ba54b7b497b762b052504140ba54b7b49776a250a2a072ba62b762b052a2b6b7a576a5b2a576a250a2ba52a280)) = box30498_0_gram11_run0 := by decide +kernel

private theorem box30498_0_gram11_run : box30498_0_gram1_right.bind (run row30498Orientation.signs 25 0xa052504140ba54b7b497b762b052504140ba54b7b49776a250a2a072ba62b762b052a2b6b7a576a5b2a576a250a2ba52a280) = box30498_0_gram11_run0 :=
  box30498_0_gram11_run0_eq

def box30498_0_gram11 : Tree 12 := .close 25 0xa052504140ba54b7b497b762b052504140ba54b7b49776a250a2a072ba62b762b052a2b6b7a576a5b2a576a250a2ba52a280
private theorem box30498_0_gram11_checked : box30498_0_gram11.checkToFrom row30498Orientation.signs (fun _ => false) box30498_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box30498_0_gram11_run (by decide +kernel)

def box30498_0_gram1 : Tree 12 := .split 13 0xa072a280a072a280a072a280a072703232a7b2a6a382a082a572 5 10 (82219221017798) box30498_0_gram2 box30498_0_gram11
theorem box30498_0_gram1_checked : box30498_0_gram1.checkToFrom row30498Orientation.signs (fun _ => false) box30498_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box30498_0_gram1_run box30498_0_gram1_left_eq box30498_0_gram1_right_eq box30498_0_gram2_checked box30498_0_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
