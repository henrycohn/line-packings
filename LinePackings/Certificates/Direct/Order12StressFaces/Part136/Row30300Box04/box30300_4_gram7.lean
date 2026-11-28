module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box04.Bounds

/-! # Gram checks for row 30300 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30300_4_gram7_run : box30300_4_gram6_left.bind (run row30300Orientation.signs 0 0x0) = box30300_4_gram6_left :=
  run_from_zero row30300Orientation.signs 0 box30300_4_gram6_left

private def box30300_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram6_left 0 0 4 5 (88303735957384) false).map Grid.toRows)
private def box30300_4_gram7_left : Option (Grid 12) := box30300_4_gram7_leftRows.map Grid.ofRows
private theorem box30300_4_gram7_left_eq : splitChild? row30300Orientation.signs box30300_4_gram6_left 0 0 4 5 (88303735957384) false = box30300_4_gram7_left := by decide +kernel

private def box30300_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram6_left 0 0 4 5 (88303735957384) true).map Grid.toRows)
private def box30300_4_gram7_right : Option (Grid 12) := box30300_4_gram7_rightRows.map Grid.ofRows
private theorem box30300_4_gram7_right_eq : splitChild? row30300Orientation.signs box30300_4_gram6_left 0 0 4 5 (88303735957384) true = box30300_4_gram7_right := by decide +kernel

private def box30300_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram7_left.bind (run row30300Orientation.signs 11 0x312061949654215496515386b19421948564a2549154))).map Grid.toRows)
private def box30300_4_gram8_run0 : Option (Grid 12) := box30300_4_gram8_run0Rows.map Grid.ofRows
private theorem box30300_4_gram8_run0_eq : (box30300_4_gram7_left.bind (run row30300Orientation.signs 11 0x312061949654215496515386b19421948564a2549154)) = box30300_4_gram8_run0 := by decide +kernel

private theorem box30300_4_gram8_run : box30300_4_gram7_left.bind (run row30300Orientation.signs 11 0x312061949654215496515386b19421948564a2549154) = box30300_4_gram8_run0 :=
  box30300_4_gram8_run0_eq

private def box30300_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram8_run0 0 0 5 6 (39787037921996) false).map Grid.toRows)
private def box30300_4_gram8_left : Option (Grid 12) := box30300_4_gram8_leftRows.map Grid.ofRows
private theorem box30300_4_gram8_left_eq : splitChild? row30300Orientation.signs box30300_4_gram8_run0 0 0 5 6 (39787037921996) false = box30300_4_gram8_left := by decide +kernel

private def box30300_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram8_run0 0 0 5 6 (39787037921996) true).map Grid.toRows)
private def box30300_4_gram8_right : Option (Grid 12) := box30300_4_gram8_rightRows.map Grid.ofRows
private theorem box30300_4_gram8_right_eq : splitChild? row30300Orientation.signs box30300_4_gram8_run0 0 0 5 6 (39787037921996) true = box30300_4_gram8_right := by decide +kernel

private def box30300_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram8_left.bind (run row30300Orientation.signs 30 0x91656594619496b39342321093b8b3a792a5a9549342ba61213043a8b19831a6a465a3654365a265a1658165a96498648564a65496545362a6525361))).map Grid.toRows)
private def box30300_4_gram9_run0 : Option (Grid 12) := box30300_4_gram9_run0Rows.map Grid.ofRows
private theorem box30300_4_gram9_run0_eq : (box30300_4_gram8_left.bind (run row30300Orientation.signs 30 0x91656594619496b39342321093b8b3a792a5a9549342ba61213043a8b19831a6a465a3654365a265a1658165a96498648564a65496545362a6525361)) = box30300_4_gram9_run0 := by decide +kernel

private theorem box30300_4_gram9_run : box30300_4_gram8_left.bind (run row30300Orientation.signs 30 0x91656594619496b39342321093b8b3a792a5a9549342ba61213043a8b19831a6a465a3654365a265a1658165a96498648564a65496545362a6525361) = box30300_4_gram9_run0 :=
  box30300_4_gram9_run0_eq

def box30300_4_gram9 : Tree 12 := .close 30 0x91656594619496b39342321093b8b3a792a5a9549342ba61213043a8b19831a6a465a3654365a265a1658165a96498648564a65496545362a6525361
private theorem box30300_4_gram9_checked : box30300_4_gram9.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram8_left = true :=
  Tree.checkToFrom_close_eq box30300_4_gram9_run (by decide +kernel)

private def box30300_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram8_right.bind (run row30300Orientation.signs 32 0xb194b463b163b43263b1b198b3a7ba95b49581b3ba73b563b263b163b3a7a3654365a954ba61b3615361321053a631a6a165a964a654a361312053a8b198a685816521656194986485649654))).map Grid.toRows)
private def box30300_4_gram10_run0 : Option (Grid 12) := box30300_4_gram10_run0Rows.map Grid.ofRows
private theorem box30300_4_gram10_run0_eq : (box30300_4_gram8_right.bind (run row30300Orientation.signs 32 0xb194b463b163b43263b1b198b3a7ba95b49581b3ba73b563b263b163b3a7a3654365a954ba61b3615361321053a631a6a165a964a654a361312053a8b198a685816521656194986485649654)) = box30300_4_gram10_run0 := by decide +kernel

private def box30300_4_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram10_run0.bind (run row30300Orientation.signs 6 0xb194b463b163b43263b1b198))).map Grid.toRows)
private def box30300_4_gram10_run32 : Option (Grid 12) := box30300_4_gram10_run32Rows.map Grid.ofRows
private theorem box30300_4_gram10_run32_eq : (box30300_4_gram10_run0.bind (run row30300Orientation.signs 6 0xb194b463b163b43263b1b198)) = box30300_4_gram10_run32 := by decide +kernel

private theorem box30300_4_gram10_run : box30300_4_gram8_right.bind (run row30300Orientation.signs 38 0xb194b463b163b43263b1b198b3a7ba95b49581b3ba73b563b263b163b3a7a3654365a954ba61b3615361321053a631a6a165a964a654a361312053a8b198a685816521656194986485649654) = box30300_4_gram10_run32 :=
  run_from_eq row30300Orientation.signs 32 6 0xb194b463b163b43263b1b198b3a7ba95b49581b3ba73b563b263b163b3a7a3654365a954ba61b3615361321053a631a6a165a964a654a361312053a8b198a685816521656194986485649654 box30300_4_gram10_run0_eq (box30300_4_gram10_run32_eq)

def box30300_4_gram10 : Tree 12 := .close 38 0xb194b463b163b43263b1b198b3a7ba95b49581b3ba73b563b263b163b3a7a3654365a954ba61b3615361321053a631a6a165a964a654a361312053a8b198a685816521656194986485649654
private theorem box30300_4_gram10_checked : box30300_4_gram10.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box30300_4_gram10_run (by decide +kernel)

def box30300_4_gram8 : Tree 12 := .split 11 0x312061949654215496515386b19421948564a2549154 5 6 (39787037921996) box30300_4_gram9 box30300_4_gram10
private theorem box30300_4_gram8_checked : box30300_4_gram8.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram7_left = true :=
  Tree.checkToFrom_split_eq box30300_4_gram8_run box30300_4_gram8_left_eq box30300_4_gram8_right_eq box30300_4_gram9_checked box30300_4_gram10_checked

private def box30300_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram7_right.bind (run row30300Orientation.signs 6 0x21549651a941b19421949154))).map Grid.toRows)
private def box30300_4_gram11_run0 : Option (Grid 12) := box30300_4_gram11_run0Rows.map Grid.ofRows
private theorem box30300_4_gram11_run0_eq : (box30300_4_gram7_right.bind (run row30300Orientation.signs 6 0x21549651a941b19421949154)) = box30300_4_gram11_run0 := by decide +kernel

private theorem box30300_4_gram11_run : box30300_4_gram7_right.bind (run row30300Orientation.signs 6 0x21549651a941b19421949154) = box30300_4_gram11_run0 :=
  box30300_4_gram11_run0_eq

private def box30300_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram11_run0 0 0 5 6 (39787037921996) false).map Grid.toRows)
private def box30300_4_gram11_left : Option (Grid 12) := box30300_4_gram11_leftRows.map Grid.ofRows
private theorem box30300_4_gram11_left_eq : splitChild? row30300Orientation.signs box30300_4_gram11_run0 0 0 5 6 (39787037921996) false = box30300_4_gram11_left := by decide +kernel

private def box30300_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram11_run0 0 0 5 6 (39787037921996) true).map Grid.toRows)
private def box30300_4_gram11_right : Option (Grid 12) := box30300_4_gram11_rightRows.map Grid.ofRows
private theorem box30300_4_gram11_right_eq : splitChild? row30300Orientation.signs box30300_4_gram11_run0 0 0 5 6 (39787037921996) true = box30300_4_gram11_right := by decide +kernel

private def box30300_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram11_left.bind (run row30300Orientation.signs 18 0x4286829090515061506260323210b19831655386a6858265816561949864856496545362))).map Grid.toRows)
private def box30300_4_gram12_run0 : Option (Grid 12) := box30300_4_gram12_run0Rows.map Grid.ofRows
private theorem box30300_4_gram12_run0_eq : (box30300_4_gram11_left.bind (run row30300Orientation.signs 18 0x4286829090515061506260323210b19831655386a6858265816561949864856496545362)) = box30300_4_gram12_run0 := by decide +kernel

private theorem box30300_4_gram12_run : box30300_4_gram11_left.bind (run row30300Orientation.signs 18 0x4286829090515061506260323210b19831655386a6858265816561949864856496545362) = box30300_4_gram12_run0 :=
  box30300_4_gram12_run0_eq

private def box30300_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram12_run0 0 0 4 5 (100036868628963) false).map Grid.toRows)
private def box30300_4_gram12_left : Option (Grid 12) := box30300_4_gram12_leftRows.map Grid.ofRows
private theorem box30300_4_gram12_left_eq : splitChild? row30300Orientation.signs box30300_4_gram12_run0 0 0 4 5 (100036868628963) false = box30300_4_gram12_left := by decide +kernel

private def box30300_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram12_run0 0 0 4 5 (100036868628963) true).map Grid.toRows)
private def box30300_4_gram12_right : Option (Grid 12) := box30300_4_gram12_rightRows.map Grid.ofRows
private theorem box30300_4_gram12_right_eq : splitChild? row30300Orientation.signs box30300_4_gram12_run0 0 0 4 5 (100036868628963) true = box30300_4_gram12_right := by decide +kernel

private def box30300_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram12_left.bind (run row30300Orientation.signs 18 0xb3a7ba73ba61b361a3613120b198b3a7a365a165819461949864a6549654915421545320))).map Grid.toRows)
private def box30300_4_gram13_run0 : Option (Grid 12) := box30300_4_gram13_run0Rows.map Grid.ofRows
private theorem box30300_4_gram13_run0_eq : (box30300_4_gram12_left.bind (run row30300Orientation.signs 18 0xb3a7ba73ba61b361a3613120b198b3a7a365a165819461949864a6549654915421545320)) = box30300_4_gram13_run0 := by decide +kernel

private theorem box30300_4_gram13_run : box30300_4_gram12_left.bind (run row30300Orientation.signs 18 0xb3a7ba73ba61b361a3613120b198b3a7a365a165819461949864a6549654915421545320) = box30300_4_gram13_run0 :=
  box30300_4_gram13_run0_eq

def box30300_4_gram13 : Tree 12 := .close 18 0xb3a7ba73ba61b361a3613120b198b3a7a365a165819461949864a6549654915421545320
private theorem box30300_4_gram13_checked : box30300_4_gram13.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram12_left = true :=
  Tree.checkToFrom_close_eq box30300_4_gram13_run (by decide +kernel)

private def box30300_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram12_right.bind (run row30300Orientation.signs 24 0xa3b7b365a365ba615361312053a8b598b198a195a685a365316581946194a96498648564a654965491542154b5615320))).map Grid.toRows)
private def box30300_4_gram14_run0 : Option (Grid 12) := box30300_4_gram14_run0Rows.map Grid.ofRows
private theorem box30300_4_gram14_run0_eq : (box30300_4_gram12_right.bind (run row30300Orientation.signs 24 0xa3b7b365a365ba615361312053a8b598b198a195a685a365316581946194a96498648564a654965491542154b5615320)) = box30300_4_gram14_run0 := by decide +kernel

private theorem box30300_4_gram14_run : box30300_4_gram12_right.bind (run row30300Orientation.signs 24 0xa3b7b365a365ba615361312053a8b598b198a195a685a365316581946194a96498648564a654965491542154b5615320) = box30300_4_gram14_run0 :=
  box30300_4_gram14_run0_eq

def box30300_4_gram14 : Tree 12 := .close 24 0xa3b7b365a365ba615361312053a8b598b198a195a685a365316581946194a96498648564a654965491542154b5615320
private theorem box30300_4_gram14_checked : box30300_4_gram14.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram12_right = true :=
  Tree.checkToFrom_close_eq box30300_4_gram14_run (by decide +kernel)

def box30300_4_gram12 : Tree 12 := .split 18 0x4286829090515061506260323210b19831655386a6858265816561949864856496545362 4 5 (100036868628963) box30300_4_gram13 box30300_4_gram14
private theorem box30300_4_gram12_checked : box30300_4_gram12.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram11_left = true :=
  Tree.checkToFrom_split_eq box30300_4_gram12_run box30300_4_gram12_left_eq box30300_4_gram12_right_eq box30300_4_gram13_checked box30300_4_gram14_checked

private def box30300_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram11_right.bind (run row30300Orientation.signs 19 0x60323210b3a73165b0625062603253a8b561a3613120b298a685826521656194986485649654))).map Grid.toRows)
private def box30300_4_gram15_run0 : Option (Grid 12) := box30300_4_gram15_run0Rows.map Grid.ofRows
private theorem box30300_4_gram15_run0_eq : (box30300_4_gram11_right.bind (run row30300Orientation.signs 19 0x60323210b3a73165b0625062603253a8b561a3613120b298a685826521656194986485649654)) = box30300_4_gram15_run0 := by decide +kernel

private theorem box30300_4_gram15_run : box30300_4_gram11_right.bind (run row30300Orientation.signs 19 0x60323210b3a73165b0625062603253a8b561a3613120b298a685826521656194986485649654) = box30300_4_gram15_run0 :=
  box30300_4_gram15_run0_eq

private def box30300_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram15_run0 0 0 4 5 (100036868628963) false).map Grid.toRows)
private def box30300_4_gram15_left : Option (Grid 12) := box30300_4_gram15_leftRows.map Grid.ofRows
private theorem box30300_4_gram15_left_eq : splitChild? row30300Orientation.signs box30300_4_gram15_run0 0 0 4 5 (100036868628963) false = box30300_4_gram15_left := by decide +kernel

private def box30300_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram15_run0 0 0 4 5 (100036868628963) true).map Grid.toRows)
private def box30300_4_gram15_right : Option (Grid 12) := box30300_4_gram15_rightRows.map Grid.ofRows
private theorem box30300_4_gram15_right_eq : splitChild? row30300Orientation.signs box30300_4_gram15_run0 0 0 4 5 (100036868628963) true = box30300_4_gram15_right := by decide +kernel

private def box30300_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram15_left.bind (run row30300Orientation.signs 16 0x53a8a3b7ba61b361a36153613120b198a6858165216561949864856496549154))).map Grid.toRows)
private def box30300_4_gram16_run0 : Option (Grid 12) := box30300_4_gram16_run0Rows.map Grid.ofRows
private theorem box30300_4_gram16_run0_eq : (box30300_4_gram15_left.bind (run row30300Orientation.signs 16 0x53a8a3b7ba61b361a36153613120b198a6858165216561949864856496549154)) = box30300_4_gram16_run0 := by decide +kernel

private theorem box30300_4_gram16_run : box30300_4_gram15_left.bind (run row30300Orientation.signs 16 0x53a8a3b7ba61b361a36153613120b198a6858165216561949864856496549154) = box30300_4_gram16_run0 :=
  box30300_4_gram16_run0_eq

def box30300_4_gram16 : Tree 12 := .close 16 0x53a8a3b7ba61b361a36153613120b198a6858165216561949864856496549154
private theorem box30300_4_gram16_checked : box30300_4_gram16.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram15_left = true :=
  Tree.checkToFrom_close_eq box30300_4_gram16_run (by decide +kernel)

private def box30300_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram15_right.bind (run row30300Orientation.signs 32 0xba313120a3b7b3a7a195b365b16521656194ba73ba61a3615361a941a631b130b598b3a7a195b3653165b0659864a954b054ba7360526032b361a361536150619651a9413120321053a8b598b198b496a195a6858165316521658194619498648564a954965491544051))).map Grid.toRows)
private def box30300_4_gram17_run0 : Option (Grid 12) := box30300_4_gram17_run0Rows.map Grid.ofRows
private theorem box30300_4_gram17_run0_eq : (box30300_4_gram15_right.bind (run row30300Orientation.signs 32 0xba313120a3b7b3a7a195b365b16521656194ba73ba61a3615361a941a631b130b598b3a7a195b3653165b0659864a954b054ba7360526032b361a361536150619651a9413120321053a8b598b198b496a195a6858165316521658194619498648564a954965491544051)) = box30300_4_gram17_run0 := by decide +kernel

private def box30300_4_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram17_run0.bind (run row30300Orientation.signs 21 0xba313120a3b7b3a7a195b365b16521656194ba73ba61a3615361a941a631b130b598b3a7a195b3653165))).map Grid.toRows)
private def box30300_4_gram17_run32 : Option (Grid 12) := box30300_4_gram17_run32Rows.map Grid.ofRows
private theorem box30300_4_gram17_run32_eq : (box30300_4_gram17_run0.bind (run row30300Orientation.signs 21 0xba313120a3b7b3a7a195b365b16521656194ba73ba61a3615361a941a631b130b598b3a7a195b3653165)) = box30300_4_gram17_run32 := by decide +kernel

private theorem box30300_4_gram17_run : box30300_4_gram15_right.bind (run row30300Orientation.signs 53 0xba313120a3b7b3a7a195b365b16521656194ba73ba61a3615361a941a631b130b598b3a7a195b3653165b0659864a954b054ba7360526032b361a361536150619651a9413120321053a8b598b198b496a195a6858165316521658194619498648564a954965491544051) = box30300_4_gram17_run32 :=
  run_from_eq row30300Orientation.signs 32 21 0xba313120a3b7b3a7a195b365b16521656194ba73ba61a3615361a941a631b130b598b3a7a195b3653165b0659864a954b054ba7360526032b361a361536150619651a9413120321053a8b598b198b496a195a6858165316521658194619498648564a954965491544051 box30300_4_gram17_run0_eq (box30300_4_gram17_run32_eq)

def box30300_4_gram17 : Tree 12 := .close 53 0xba313120a3b7b3a7a195b365b16521656194ba73ba61a3615361a941a631b130b598b3a7a195b3653165b0659864a954b054ba7360526032b361a361536150619651a9413120321053a8b598b198b496a195a6858165316521658194619498648564a954965491544051
private theorem box30300_4_gram17_checked : box30300_4_gram17.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram15_right = true :=
  Tree.checkToFrom_close_eq box30300_4_gram17_run (by decide +kernel)

def box30300_4_gram15 : Tree 12 := .split 19 0x60323210b3a73165b0625062603253a8b561a3613120b298a685826521656194986485649654 4 5 (100036868628963) box30300_4_gram16 box30300_4_gram17
private theorem box30300_4_gram15_checked : box30300_4_gram15.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram11_right = true :=
  Tree.checkToFrom_split_eq box30300_4_gram15_run box30300_4_gram15_left_eq box30300_4_gram15_right_eq box30300_4_gram16_checked box30300_4_gram17_checked

def box30300_4_gram11 : Tree 12 := .split 6 0x21549651a941b19421949154 5 6 (39787037921996) box30300_4_gram12 box30300_4_gram15
private theorem box30300_4_gram11_checked : box30300_4_gram11.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram7_right = true :=
  Tree.checkToFrom_split_eq box30300_4_gram11_run box30300_4_gram11_left_eq box30300_4_gram11_right_eq box30300_4_gram12_checked box30300_4_gram15_checked

def box30300_4_gram7 : Tree 12 := .split 0 0x0 4 5 (88303735957384) box30300_4_gram8 box30300_4_gram11
theorem box30300_4_gram7_checked : box30300_4_gram7.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram6_left = true :=
  Tree.checkToFrom_split_eq box30300_4_gram7_run box30300_4_gram7_left_eq box30300_4_gram7_right_eq box30300_4_gram8_checked box30300_4_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
