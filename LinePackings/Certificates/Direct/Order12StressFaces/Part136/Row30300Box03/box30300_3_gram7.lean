module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box03.Bounds

/-! # Gram checks for row 30300 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30300_3_gram7_run : box30300_3_gram6_left.bind (run row30300Orientation.signs 0 0x0) = box30300_3_gram6_left :=
  run_from_zero row30300Orientation.signs 0 box30300_3_gram6_left

private def box30300_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram6_left 0 0 4 5 (87492275760242) false).map Grid.toRows)
private def box30300_3_gram7_left : Option (Grid 12) := box30300_3_gram7_leftRows.map Grid.ofRows
private theorem box30300_3_gram7_left_eq : splitChild? row30300Orientation.signs box30300_3_gram6_left 0 0 4 5 (87492275760242) false = box30300_3_gram7_left := by decide +kernel

private def box30300_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram6_left 0 0 4 5 (87492275760242) true).map Grid.toRows)
private def box30300_3_gram7_right : Option (Grid 12) := box30300_3_gram7_rightRows.map Grid.ofRows
private theorem box30300_3_gram7_right_eq : splitChild? row30300Orientation.signs box30300_3_gram6_left 0 0 4 5 (87492275760242) true = box30300_3_gram7_right := by decide +kernel

private def box30300_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram7_left.bind (run row30300Orientation.signs 12 0x3120619496542154a65296515386b19421948564a2549154))).map Grid.toRows)
private def box30300_3_gram8_run0 : Option (Grid 12) := box30300_3_gram8_run0Rows.map Grid.ofRows
private theorem box30300_3_gram8_run0_eq : (box30300_3_gram7_left.bind (run row30300Orientation.signs 12 0x3120619496542154a65296515386b19421948564a2549154)) = box30300_3_gram8_run0 := by decide +kernel

private theorem box30300_3_gram8_run : box30300_3_gram7_left.bind (run row30300Orientation.signs 12 0x3120619496542154a65296515386b19421948564a2549154) = box30300_3_gram8_run0 :=
  box30300_3_gram8_run0_eq

private def box30300_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram8_run0 0 0 5 6 (38932632380941) false).map Grid.toRows)
private def box30300_3_gram8_left : Option (Grid 12) := box30300_3_gram8_leftRows.map Grid.ofRows
private theorem box30300_3_gram8_left_eq : splitChild? row30300Orientation.signs box30300_3_gram8_run0 0 0 5 6 (38932632380941) false = box30300_3_gram8_left := by decide +kernel

private def box30300_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram8_run0 0 0 5 6 (38932632380941) true).map Grid.toRows)
private def box30300_3_gram8_right : Option (Grid 12) := box30300_3_gram8_rightRows.map Grid.ofRows
private theorem box30300_3_gram8_right_eq : splitChild? row30300Orientation.signs box30300_3_gram8_run0 0 0 5 6 (38932632380941) true = box30300_3_gram8_right := by decide +kernel

private def box30300_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram8_left.bind (run row30300Orientation.signs 27 0x96b39342321093b8b3a792a5a964a9549342ba61213043a8b19831a6a465a3654365a265a1658165a9648564a65496545362a6525361))).map Grid.toRows)
private def box30300_3_gram9_run0 : Option (Grid 12) := box30300_3_gram9_run0Rows.map Grid.ofRows
private theorem box30300_3_gram9_run0_eq : (box30300_3_gram8_left.bind (run row30300Orientation.signs 27 0x96b39342321093b8b3a792a5a964a9549342ba61213043a8b19831a6a465a3654365a265a1658165a9648564a65496545362a6525361)) = box30300_3_gram9_run0 := by decide +kernel

private theorem box30300_3_gram9_run : box30300_3_gram8_left.bind (run row30300Orientation.signs 27 0x96b39342321093b8b3a792a5a964a9549342ba61213043a8b19831a6a465a3654365a265a1658165a9648564a65496545362a6525361) = box30300_3_gram9_run0 :=
  box30300_3_gram9_run0_eq

def box30300_3_gram9 : Tree 12 := .close 27 0x96b39342321093b8b3a792a5a964a9549342ba61213043a8b19831a6a465a3654365a265a1658165a9648564a65496545362a6525361
private theorem box30300_3_gram9_checked : box30300_3_gram9.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram8_left = true :=
  Tree.checkToFrom_close_eq box30300_3_gram9_run (by decide +kernel)

private def box30300_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram8_right.bind (run row30300Orientation.signs 22 0xa3b7ba95a365b563b361b3a753a6a365ba6153613120b19831a6a165816521656194a96498648564a6549654))).map Grid.toRows)
private def box30300_3_gram10_run0 : Option (Grid 12) := box30300_3_gram10_run0Rows.map Grid.ofRows
private theorem box30300_3_gram10_run0_eq : (box30300_3_gram8_right.bind (run row30300Orientation.signs 22 0xa3b7ba95a365b563b361b3a753a6a365ba6153613120b19831a6a165816521656194a96498648564a6549654)) = box30300_3_gram10_run0 := by decide +kernel

private theorem box30300_3_gram10_run : box30300_3_gram8_right.bind (run row30300Orientation.signs 22 0xa3b7ba95a365b563b361b3a753a6a365ba6153613120b19831a6a165816521656194a96498648564a6549654) = box30300_3_gram10_run0 :=
  box30300_3_gram10_run0_eq

def box30300_3_gram10 : Tree 12 := .close 22 0xa3b7ba95a365b563b361b3a753a6a365ba6153613120b19831a6a165816521656194a96498648564a6549654
private theorem box30300_3_gram10_checked : box30300_3_gram10.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram8_right = true :=
  Tree.checkToFrom_close_eq box30300_3_gram10_run (by decide +kernel)

def box30300_3_gram8 : Tree 12 := .split 12 0x3120619496542154a65296515386b19421948564a2549154 5 6 (38932632380941) box30300_3_gram9 box30300_3_gram10
private theorem box30300_3_gram8_checked : box30300_3_gram8.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram7_left = true :=
  Tree.checkToFrom_split_eq box30300_3_gram8_run box30300_3_gram8_left_eq box30300_3_gram8_right_eq box30300_3_gram9_checked box30300_3_gram10_checked

private def box30300_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram7_right.bind (run row30300Orientation.signs 6 0x619496549651b19421949154))).map Grid.toRows)
private def box30300_3_gram11_run0 : Option (Grid 12) := box30300_3_gram11_run0Rows.map Grid.ofRows
private theorem box30300_3_gram11_run0_eq : (box30300_3_gram7_right.bind (run row30300Orientation.signs 6 0x619496549651b19421949154)) = box30300_3_gram11_run0 := by decide +kernel

private theorem box30300_3_gram11_run : box30300_3_gram7_right.bind (run row30300Orientation.signs 6 0x619496549651b19421949154) = box30300_3_gram11_run0 :=
  box30300_3_gram11_run0_eq

private def box30300_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram11_run0 0 0 5 6 (38932632380941) false).map Grid.toRows)
private def box30300_3_gram11_left : Option (Grid 12) := box30300_3_gram11_leftRows.map Grid.ofRows
private theorem box30300_3_gram11_left_eq : splitChild? row30300Orientation.signs box30300_3_gram11_run0 0 0 5 6 (38932632380941) false = box30300_3_gram11_left := by decide +kernel

private def box30300_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram11_run0 0 0 5 6 (38932632380941) true).map Grid.toRows)
private def box30300_3_gram11_right : Option (Grid 12) := box30300_3_gram11_rightRows.map Grid.ofRows
private theorem box30300_3_gram11_right_eq : splitChild? row30300Orientation.signs box30300_3_gram11_run0 0 0 5 6 (38932632380941) true = box30300_3_gram11_right := by decide +kernel

private def box30300_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram11_left.bind (run row30300Orientation.signs 10 0xb198a941a165a65453615386a685816585645362))).map Grid.toRows)
private def box30300_3_gram12_run0 : Option (Grid 12) := box30300_3_gram12_run0Rows.map Grid.ofRows
private theorem box30300_3_gram12_run0_eq : (box30300_3_gram11_left.bind (run row30300Orientation.signs 10 0xb198a941a165a65453615386a685816585645362)) = box30300_3_gram12_run0 := by decide +kernel

private theorem box30300_3_gram12_run : box30300_3_gram11_left.bind (run row30300Orientation.signs 10 0xb198a941a165a65453615386a685816585645362) = box30300_3_gram12_run0 :=
  box30300_3_gram12_run0_eq

private def box30300_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram12_run0 0 0 4 5 (99269610860842) false).map Grid.toRows)
private def box30300_3_gram12_left : Option (Grid 12) := box30300_3_gram12_leftRows.map Grid.ofRows
private theorem box30300_3_gram12_left_eq : splitChild? row30300Orientation.signs box30300_3_gram12_run0 0 0 4 5 (99269610860842) false = box30300_3_gram12_left := by decide +kernel

private def box30300_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram12_run0 0 0 4 5 (99269610860842) true).map Grid.toRows)
private def box30300_3_gram12_right : Option (Grid 12) := box30300_3_gram12_rightRows.map Grid.ofRows
private theorem box30300_3_gram12_right_eq : splitChild? row30300Orientation.signs box30300_3_gram12_run0 0 0 4 5 (99269610860842) true = box30300_3_gram12_right := by decide +kernel

private def box30300_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram12_left.bind (run row30300Orientation.signs 17 0xb3a7ba73ba61b361a3613120b198b3a731a6a365819461949864a654965491542154))).map Grid.toRows)
private def box30300_3_gram13_run0 : Option (Grid 12) := box30300_3_gram13_run0Rows.map Grid.ofRows
private theorem box30300_3_gram13_run0_eq : (box30300_3_gram12_left.bind (run row30300Orientation.signs 17 0xb3a7ba73ba61b361a3613120b198b3a731a6a365819461949864a654965491542154)) = box30300_3_gram13_run0 := by decide +kernel

private theorem box30300_3_gram13_run : box30300_3_gram12_left.bind (run row30300Orientation.signs 17 0xb3a7ba73ba61b361a3613120b198b3a731a6a365819461949864a654965491542154) = box30300_3_gram13_run0 :=
  box30300_3_gram13_run0_eq

def box30300_3_gram13 : Tree 12 := .close 17 0xb3a7ba73ba61b361a3613120b198b3a731a6a365819461949864a654965491542154
private theorem box30300_3_gram13_checked : box30300_3_gram13.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram12_left = true :=
  Tree.checkToFrom_close_eq box30300_3_gram13_run (by decide +kernel)

private def box30300_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram12_right.bind (run row30300Orientation.signs 26 0xb3a7b365ba73ba61b361a3615361312053a8b598b198b3a731a6a195a685a36581946194a96498648564a954965491542154b561))).map Grid.toRows)
private def box30300_3_gram14_run0 : Option (Grid 12) := box30300_3_gram14_run0Rows.map Grid.ofRows
private theorem box30300_3_gram14_run0_eq : (box30300_3_gram12_right.bind (run row30300Orientation.signs 26 0xb3a7b365ba73ba61b361a3615361312053a8b598b198b3a731a6a195a685a36581946194a96498648564a954965491542154b561)) = box30300_3_gram14_run0 := by decide +kernel

private theorem box30300_3_gram14_run : box30300_3_gram12_right.bind (run row30300Orientation.signs 26 0xb3a7b365ba73ba61b361a3615361312053a8b598b198b3a731a6a195a685a36581946194a96498648564a954965491542154b561) = box30300_3_gram14_run0 :=
  box30300_3_gram14_run0_eq

def box30300_3_gram14 : Tree 12 := .close 26 0xb3a7b365ba73ba61b361a3615361312053a8b598b198b3a731a6a195a685a36581946194a96498648564a954965491542154b561
private theorem box30300_3_gram14_checked : box30300_3_gram14.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram12_right = true :=
  Tree.checkToFrom_close_eq box30300_3_gram14_run (by decide +kernel)

def box30300_3_gram12 : Tree 12 := .split 10 0xb198a941a165a65453615386a685816585645362 4 5 (99269610860842) box30300_3_gram13 box30300_3_gram14
private theorem box30300_3_gram12_checked : box30300_3_gram12.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram11_left = true :=
  Tree.checkToFrom_split_eq box30300_3_gram12_run box30300_3_gram12_left_eq box30300_3_gram12_right_eq box30300_3_gram13_checked box30300_3_gram14_checked

private def box30300_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram11_right.bind (run row30300Orientation.signs 14 0x53a8b0625062a3613120b298a685826521656194986485649654b561))).map Grid.toRows)
private def box30300_3_gram15_run0 : Option (Grid 12) := box30300_3_gram15_run0Rows.map Grid.ofRows
private theorem box30300_3_gram15_run0_eq : (box30300_3_gram11_right.bind (run row30300Orientation.signs 14 0x53a8b0625062a3613120b298a685826521656194986485649654b561)) = box30300_3_gram15_run0 := by decide +kernel

private theorem box30300_3_gram15_run : box30300_3_gram11_right.bind (run row30300Orientation.signs 14 0x53a8b0625062a3613120b298a685826521656194986485649654b561) = box30300_3_gram15_run0 :=
  box30300_3_gram15_run0_eq

private def box30300_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram15_run0 0 0 4 5 (99269610860842) false).map Grid.toRows)
private def box30300_3_gram15_left : Option (Grid 12) := box30300_3_gram15_leftRows.map Grid.ofRows
private theorem box30300_3_gram15_left_eq : splitChild? row30300Orientation.signs box30300_3_gram15_run0 0 0 4 5 (99269610860842) false = box30300_3_gram15_left := by decide +kernel

private def box30300_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram15_run0 0 0 4 5 (99269610860842) true).map Grid.toRows)
private def box30300_3_gram15_right : Option (Grid 12) := box30300_3_gram15_rightRows.map Grid.ofRows
private theorem box30300_3_gram15_right_eq : splitChild? row30300Orientation.signs box30300_3_gram15_run0 0 0 4 5 (99269610860842) true = box30300_3_gram15_right := by decide +kernel

private def box30300_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram15_left.bind (run row30300Orientation.signs 16 0xa3b7a365ba61b3615361312053a8b198a6858165316521656194856496549154))).map Grid.toRows)
private def box30300_3_gram16_run0 : Option (Grid 12) := box30300_3_gram16_run0Rows.map Grid.ofRows
private theorem box30300_3_gram16_run0_eq : (box30300_3_gram15_left.bind (run row30300Orientation.signs 16 0xa3b7a365ba61b3615361312053a8b198a6858165316521656194856496549154)) = box30300_3_gram16_run0 := by decide +kernel

private theorem box30300_3_gram16_run : box30300_3_gram15_left.bind (run row30300Orientation.signs 16 0xa3b7a365ba61b3615361312053a8b198a6858165316521656194856496549154) = box30300_3_gram16_run0 :=
  box30300_3_gram16_run0_eq

def box30300_3_gram16 : Tree 12 := .close 16 0xa3b7a365ba61b3615361312053a8b198a6858165316521656194856496549154
private theorem box30300_3_gram16_checked : box30300_3_gram16.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram15_left = true :=
  Tree.checkToFrom_close_eq box30300_3_gram16_run (by decide +kernel)

private def box30300_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram15_right.bind (run row30300Orientation.signs 32 0xb3a7b365ba73ba61a361b130b3a7a1956385b3653165b065a954b054ba736052b361a36153615061a941312053a8b598b198b496a6858165316521658194619498648564965491544051))).map Grid.toRows)
private def box30300_3_gram17_run0 : Option (Grid 12) := box30300_3_gram17_run0Rows.map Grid.ofRows
private theorem box30300_3_gram17_run0_eq : (box30300_3_gram15_right.bind (run row30300Orientation.signs 32 0xb3a7b365ba73ba61a361b130b3a7a1956385b3653165b065a954b054ba736052b361a36153615061a941312053a8b598b198b496a6858165316521658194619498648564965491544051)) = box30300_3_gram17_run0 := by decide +kernel

private def box30300_3_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram17_run0.bind (run row30300Orientation.signs 5 0xb3a7b365ba73ba61a361))).map Grid.toRows)
private def box30300_3_gram17_run32 : Option (Grid 12) := box30300_3_gram17_run32Rows.map Grid.ofRows
private theorem box30300_3_gram17_run32_eq : (box30300_3_gram17_run0.bind (run row30300Orientation.signs 5 0xb3a7b365ba73ba61a361)) = box30300_3_gram17_run32 := by decide +kernel

private theorem box30300_3_gram17_run : box30300_3_gram15_right.bind (run row30300Orientation.signs 37 0xb3a7b365ba73ba61a361b130b3a7a1956385b3653165b065a954b054ba736052b361a36153615061a941312053a8b598b198b496a6858165316521658194619498648564965491544051) = box30300_3_gram17_run32 :=
  run_from_eq row30300Orientation.signs 32 5 0xb3a7b365ba73ba61a361b130b3a7a1956385b3653165b065a954b054ba736052b361a36153615061a941312053a8b598b198b496a6858165316521658194619498648564965491544051 box30300_3_gram17_run0_eq (box30300_3_gram17_run32_eq)

def box30300_3_gram17 : Tree 12 := .close 37 0xb3a7b365ba73ba61a361b130b3a7a1956385b3653165b065a954b054ba736052b361a36153615061a941312053a8b598b198b496a6858165316521658194619498648564965491544051
private theorem box30300_3_gram17_checked : box30300_3_gram17.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram15_right = true :=
  Tree.checkToFrom_close_eq box30300_3_gram17_run (by decide +kernel)

def box30300_3_gram15 : Tree 12 := .split 14 0x53a8b0625062a3613120b298a685826521656194986485649654b561 4 5 (99269610860842) box30300_3_gram16 box30300_3_gram17
private theorem box30300_3_gram15_checked : box30300_3_gram15.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram11_right = true :=
  Tree.checkToFrom_split_eq box30300_3_gram15_run box30300_3_gram15_left_eq box30300_3_gram15_right_eq box30300_3_gram16_checked box30300_3_gram17_checked

def box30300_3_gram11 : Tree 12 := .split 6 0x619496549651b19421949154 5 6 (38932632380941) box30300_3_gram12 box30300_3_gram15
private theorem box30300_3_gram11_checked : box30300_3_gram11.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram7_right = true :=
  Tree.checkToFrom_split_eq box30300_3_gram11_run box30300_3_gram11_left_eq box30300_3_gram11_right_eq box30300_3_gram12_checked box30300_3_gram15_checked

def box30300_3_gram7 : Tree 12 := .split 0 0x0 4 5 (87492275760242) box30300_3_gram8 box30300_3_gram11
theorem box30300_3_gram7_checked : box30300_3_gram7.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram6_left = true :=
  Tree.checkToFrom_split_eq box30300_3_gram7_run box30300_3_gram7_left_eq box30300_3_gram7_right_eq box30300_3_gram8_checked box30300_3_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
