module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box05.Bounds

/-! # Gram checks for row 30300 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30300_5_gram7_run : box30300_5_gram6_left.bind (run row30300Orientation.signs 0 0x0) = box30300_5_gram6_left :=
  run_from_zero row30300Orientation.signs 0 box30300_5_gram6_left

private def box30300_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram6_left 0 0 4 5 (89116408366095) false).map Grid.toRows)
private def box30300_5_gram7_left : Option (Grid 12) := box30300_5_gram7_leftRows.map Grid.ofRows
private theorem box30300_5_gram7_left_eq : splitChild? row30300Orientation.signs box30300_5_gram6_left 0 0 4 5 (89116408366095) false = box30300_5_gram7_left := by decide +kernel

private def box30300_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram6_left 0 0 4 5 (89116408366095) true).map Grid.toRows)
private def box30300_5_gram7_right : Option (Grid 12) := box30300_5_gram7_rightRows.map Grid.ofRows
private theorem box30300_5_gram7_right_eq : splitChild? row30300Orientation.signs box30300_5_gram6_left 0 0 4 5 (89116408366095) true = box30300_5_gram7_right := by decide +kernel

private def box30300_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram7_left.bind (run row30300Orientation.signs 9 0xa36161949654a6529651b1942194a2549154))).map Grid.toRows)
private def box30300_5_gram8_run0 : Option (Grid 12) := box30300_5_gram8_run0Rows.map Grid.ofRows
private theorem box30300_5_gram8_run0_eq : (box30300_5_gram7_left.bind (run row30300Orientation.signs 9 0xa36161949654a6529651b1942194a2549154)) = box30300_5_gram8_run0 := by decide +kernel

private theorem box30300_5_gram8_run : box30300_5_gram7_left.bind (run row30300Orientation.signs 9 0xa36161949654a6529651b1942194a2549154) = box30300_5_gram8_run0 :=
  box30300_5_gram8_run0_eq

private def box30300_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram8_run0 0 0 5 6 (40641725694742) false).map Grid.toRows)
private def box30300_5_gram8_left : Option (Grid 12) := box30300_5_gram8_leftRows.map Grid.ofRows
private theorem box30300_5_gram8_left_eq : splitChild? row30300Orientation.signs box30300_5_gram8_run0 0 0 5 6 (40641725694742) false = box30300_5_gram8_left := by decide +kernel

private def box30300_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram8_run0 0 0 5 6 (40641725694742) true).map Grid.toRows)
private def box30300_5_gram8_right : Option (Grid 12) := box30300_5_gram8_rightRows.map Grid.ofRows
private theorem box30300_5_gram8_right_eq : splitChild? row30300Orientation.signs box30300_5_gram8_run0 0 0 5 6 (40641725694742) true = box30300_5_gram8_right := by decide +kernel

private def box30300_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram8_left.bind (run row30300Orientation.signs 32 0x96b393423210b3a793b6ba95b563ba61536121303120b198b3a792a5a3654365a165316561a48194a9542154ba615361b19853a631a693864286a465a2658265a1658165a96498648564a65496545362a652))).map Grid.toRows)
private def box30300_5_gram9_run0 : Option (Grid 12) := box30300_5_gram9_run0Rows.map Grid.ofRows
private theorem box30300_5_gram9_run0_eq : (box30300_5_gram8_left.bind (run row30300Orientation.signs 32 0x96b393423210b3a793b6ba95b563ba61536121303120b198b3a792a5a3654365a165316561a48194a9542154ba615361b19853a631a693864286a465a2658265a1658165a96498648564a65496545362a652)) = box30300_5_gram9_run0 := by decide +kernel

private def box30300_5_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram9_run0.bind (run row30300Orientation.signs 9 0x96b393423210b3a793b6ba95b563ba615361))).map Grid.toRows)
private def box30300_5_gram9_run32 : Option (Grid 12) := box30300_5_gram9_run32Rows.map Grid.ofRows
private theorem box30300_5_gram9_run32_eq : (box30300_5_gram9_run0.bind (run row30300Orientation.signs 9 0x96b393423210b3a793b6ba95b563ba615361)) = box30300_5_gram9_run32 := by decide +kernel

private theorem box30300_5_gram9_run : box30300_5_gram8_left.bind (run row30300Orientation.signs 41 0x96b393423210b3a793b6ba95b563ba61536121303120b198b3a792a5a3654365a165316561a48194a9542154ba615361b19853a631a693864286a465a2658265a1658165a96498648564a65496545362a652) = box30300_5_gram9_run32 :=
  run_from_eq row30300Orientation.signs 32 9 0x96b393423210b3a793b6ba95b563ba61536121303120b198b3a792a5a3654365a165316561a48194a9542154ba615361b19853a631a693864286a465a2658265a1658165a96498648564a65496545362a652 box30300_5_gram9_run0_eq (box30300_5_gram9_run32_eq)

def box30300_5_gram9 : Tree 12 := .close 41 0x96b393423210b3a793b6ba95b563ba61536121303120b198b3a792a5a3654365a165316561a48194a9542154ba615361b19853a631a693864286a465a2658265a1658165a96498648564a65496545362a652
private theorem box30300_5_gram9_checked : box30300_5_gram9.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box30300_5_gram9_run (by decide +kernel)

private def box30300_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram8_right.bind (run row30300Orientation.signs 32 0xb195b594b483b563b16363b153a8a3b7b3a7ba73ba61b361b163b3a7a36543653165ba61536153a631a6a165a654312053a8b198b496a685816521656194986485649654))).map Grid.toRows)
private def box30300_5_gram10_run0 : Option (Grid 12) := box30300_5_gram10_run0Rows.map Grid.ofRows
private theorem box30300_5_gram10_run0_eq : (box30300_5_gram8_right.bind (run row30300Orientation.signs 32 0xb195b594b483b563b16363b153a8a3b7b3a7ba73ba61b361b163b3a7a36543653165ba61536153a631a6a165a654312053a8b198b496a685816521656194986485649654)) = box30300_5_gram10_run0 := by decide +kernel

private def box30300_5_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram10_run0.bind (run row30300Orientation.signs 2 0xb195b594))).map Grid.toRows)
private def box30300_5_gram10_run32 : Option (Grid 12) := box30300_5_gram10_run32Rows.map Grid.ofRows
private theorem box30300_5_gram10_run32_eq : (box30300_5_gram10_run0.bind (run row30300Orientation.signs 2 0xb195b594)) = box30300_5_gram10_run32 := by decide +kernel

private theorem box30300_5_gram10_run : box30300_5_gram8_right.bind (run row30300Orientation.signs 34 0xb195b594b483b563b16363b153a8a3b7b3a7ba73ba61b361b163b3a7a36543653165ba61536153a631a6a165a654312053a8b198b496a685816521656194986485649654) = box30300_5_gram10_run32 :=
  run_from_eq row30300Orientation.signs 32 2 0xb195b594b483b563b16363b153a8a3b7b3a7ba73ba61b361b163b3a7a36543653165ba61536153a631a6a165a654312053a8b198b496a685816521656194986485649654 box30300_5_gram10_run0_eq (box30300_5_gram10_run32_eq)

def box30300_5_gram10 : Tree 12 := .close 34 0xb195b594b483b563b16363b153a8a3b7b3a7ba73ba61b361b163b3a7a36543653165ba61536153a631a6a165a654312053a8b198b496a685816521656194986485649654
private theorem box30300_5_gram10_checked : box30300_5_gram10.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box30300_5_gram10_run (by decide +kernel)

def box30300_5_gram8 : Tree 12 := .split 9 0xa36161949654a6529651b1942194a2549154 5 6 (40641725694742) box30300_5_gram9 box30300_5_gram10
private theorem box30300_5_gram8_checked : box30300_5_gram8.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram7_left = true :=
  Tree.checkToFrom_split_eq box30300_5_gram8_run box30300_5_gram8_left_eq box30300_5_gram8_right_eq box30300_5_gram9_checked box30300_5_gram10_checked

private def box30300_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram7_right.bind (run row30300Orientation.signs 3 0xb19496519154))).map Grid.toRows)
private def box30300_5_gram11_run0 : Option (Grid 12) := box30300_5_gram11_run0Rows.map Grid.ofRows
private theorem box30300_5_gram11_run0_eq : (box30300_5_gram7_right.bind (run row30300Orientation.signs 3 0xb19496519154)) = box30300_5_gram11_run0 := by decide +kernel

private theorem box30300_5_gram11_run : box30300_5_gram7_right.bind (run row30300Orientation.signs 3 0xb19496519154) = box30300_5_gram11_run0 :=
  box30300_5_gram11_run0_eq

private def box30300_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram11_run0 0 0 5 6 (40641725694742) false).map Grid.toRows)
private def box30300_5_gram11_left : Option (Grid 12) := box30300_5_gram11_leftRows.map Grid.ofRows
private theorem box30300_5_gram11_left_eq : splitChild? row30300Orientation.signs box30300_5_gram11_run0 0 0 5 6 (40641725694742) false = box30300_5_gram11_left := by decide +kernel

private def box30300_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram11_run0 0 0 5 6 (40641725694742) true).map Grid.toRows)
private def box30300_5_gram11_right : Option (Grid 12) := box30300_5_gram11_rightRows.map Grid.ofRows
private theorem box30300_5_gram11_right_eq : splitChild? row30300Orientation.signs box30300_5_gram11_run0 0 0 5 6 (40641725694742) true = box30300_5_gram11_right := by decide +kernel

private def box30300_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram11_left.bind (run row30300Orientation.signs 18 0xb198428682909051215050613165504240515386a6858265816561948564965453625062))).map Grid.toRows)
private def box30300_5_gram12_run0 : Option (Grid 12) := box30300_5_gram12_run0Rows.map Grid.ofRows
private theorem box30300_5_gram12_run0_eq : (box30300_5_gram11_left.bind (run row30300Orientation.signs 18 0xb198428682909051215050613165504240515386a6858265816561948564965453625062)) = box30300_5_gram12_run0 := by decide +kernel

private theorem box30300_5_gram12_run : box30300_5_gram11_left.bind (run row30300Orientation.signs 18 0xb198428682909051215050613165504240515386a6858265816561948564965453625062) = box30300_5_gram12_run0 :=
  box30300_5_gram12_run0_eq

private def box30300_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram12_run0 0 0 4 5 (100805217387496) false).map Grid.toRows)
private def box30300_5_gram12_left : Option (Grid 12) := box30300_5_gram12_leftRows.map Grid.ofRows
private theorem box30300_5_gram12_left_eq : splitChild? row30300Orientation.signs box30300_5_gram12_run0 0 0 4 5 (100805217387496) false = box30300_5_gram12_left := by decide +kernel

private def box30300_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram12_run0 0 0 4 5 (100805217387496) true).map Grid.toRows)
private def box30300_5_gram12_right : Option (Grid 12) := box30300_5_gram12_rightRows.map Grid.ofRows
private theorem box30300_5_gram12_right_eq : splitChild? row30300Orientation.signs box30300_5_gram12_run0 0 0 4 5 (100805217387496) true = box30300_5_gram12_right := by decide +kernel

private def box30300_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram12_left.bind (run row30300Orientation.signs 14 0xa3b7ba61b361a3613120b198a165819461949864a654965491542154))).map Grid.toRows)
private def box30300_5_gram13_run0 : Option (Grid 12) := box30300_5_gram13_run0Rows.map Grid.ofRows
private theorem box30300_5_gram13_run0_eq : (box30300_5_gram12_left.bind (run row30300Orientation.signs 14 0xa3b7ba61b361a3613120b198a165819461949864a654965491542154)) = box30300_5_gram13_run0 := by decide +kernel

private theorem box30300_5_gram13_run : box30300_5_gram12_left.bind (run row30300Orientation.signs 14 0xa3b7ba61b361a3613120b198a165819461949864a654965491542154) = box30300_5_gram13_run0 :=
  box30300_5_gram13_run0_eq

def box30300_5_gram13 : Tree 12 := .close 14 0xa3b7ba61b361a3613120b198a165819461949864a654965491542154
private theorem box30300_5_gram13_checked : box30300_5_gram13.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram12_left = true :=
  Tree.checkToFrom_close_eq box30300_5_gram13_run (by decide +kernel)

private def box30300_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram12_right.bind (run row30300Orientation.signs 28 0x5320321053a8a3b7b365a365ba615361506121303120b598b198a685a16531658194619498648564a6549654915421546032b56153203210))).map Grid.toRows)
private def box30300_5_gram14_run0 : Option (Grid 12) := box30300_5_gram14_run0Rows.map Grid.ofRows
private theorem box30300_5_gram14_run0_eq : (box30300_5_gram12_right.bind (run row30300Orientation.signs 28 0x5320321053a8a3b7b365a365ba615361506121303120b598b198a685a16531658194619498648564a6549654915421546032b56153203210)) = box30300_5_gram14_run0 := by decide +kernel

private theorem box30300_5_gram14_run : box30300_5_gram12_right.bind (run row30300Orientation.signs 28 0x5320321053a8a3b7b365a365ba615361506121303120b598b198a685a16531658194619498648564a6549654915421546032b56153203210) = box30300_5_gram14_run0 :=
  box30300_5_gram14_run0_eq

def box30300_5_gram14 : Tree 12 := .close 28 0x5320321053a8a3b7b365a365ba615361506121303120b598b198a685a16531658194619498648564a6549654915421546032b56153203210
private theorem box30300_5_gram14_checked : box30300_5_gram14.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram12_right = true :=
  Tree.checkToFrom_close_eq box30300_5_gram14_run (by decide +kernel)

def box30300_5_gram12 : Tree 12 := .split 18 0xb198428682909051215050613165504240515386a6858265816561948564965453625062 4 5 (100805217387496) box30300_5_gram13 box30300_5_gram14
private theorem box30300_5_gram12_checked : box30300_5_gram12.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram11_left = true :=
  Tree.checkToFrom_split_eq box30300_5_gram12_run box30300_5_gram12_left_eq box30300_5_gram12_right_eq box30300_5_gram13_checked box30300_5_gram14_checked

private def box30300_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram11_right.bind (run row30300Orientation.signs 23 0x536153a8b3a73165a361312053a8216521542194b0626052b561a3615061b1985386a68542658165619485649654))).map Grid.toRows)
private def box30300_5_gram15_run0 : Option (Grid 12) := box30300_5_gram15_run0Rows.map Grid.ofRows
private theorem box30300_5_gram15_run0_eq : (box30300_5_gram11_right.bind (run row30300Orientation.signs 23 0x536153a8b3a73165a361312053a8216521542194b0626052b561a3615061b1985386a68542658165619485649654)) = box30300_5_gram15_run0 := by decide +kernel

private theorem box30300_5_gram15_run : box30300_5_gram11_right.bind (run row30300Orientation.signs 23 0x536153a8b3a73165a361312053a8216521542194b0626052b561a3615061b1985386a68542658165619485649654) = box30300_5_gram15_run0 :=
  box30300_5_gram15_run0_eq

private def box30300_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram15_run0 0 0 4 5 (100805217387496) false).map Grid.toRows)
private def box30300_5_gram15_left : Option (Grid 12) := box30300_5_gram15_leftRows.map Grid.ofRows
private theorem box30300_5_gram15_left_eq : splitChild? row30300Orientation.signs box30300_5_gram15_run0 0 0 4 5 (100805217387496) false = box30300_5_gram15_left := by decide +kernel

private def box30300_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram15_run0 0 0 4 5 (100805217387496) true).map Grid.toRows)
private def box30300_5_gram15_right : Option (Grid 12) := box30300_5_gram15_rightRows.map Grid.ofRows
private theorem box30300_5_gram15_right_eq : splitChild? row30300Orientation.signs box30300_5_gram15_run0 0 0 4 5 (100805217387496) true = box30300_5_gram15_right := by decide +kernel

private def box30300_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram15_left.bind (run row30300Orientation.signs 32 0xb195b563b163653263a1321053a8a3b7b3a7a195b3653165a964a954ba73ba61b361a3615361a941312053a8b598b198a685816531652165819461949864856496549154))).map Grid.toRows)
private def box30300_5_gram16_run0 : Option (Grid 12) := box30300_5_gram16_run0Rows.map Grid.ofRows
private theorem box30300_5_gram16_run0_eq : (box30300_5_gram15_left.bind (run row30300Orientation.signs 32 0xb195b563b163653263a1321053a8a3b7b3a7a195b3653165a964a954ba73ba61b361a3615361a941312053a8b598b198a685816531652165819461949864856496549154)) = box30300_5_gram16_run0 := by decide +kernel

private def box30300_5_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram16_run0.bind (run row30300Orientation.signs 2 0xb195b563))).map Grid.toRows)
private def box30300_5_gram16_run32 : Option (Grid 12) := box30300_5_gram16_run32Rows.map Grid.ofRows
private theorem box30300_5_gram16_run32_eq : (box30300_5_gram16_run0.bind (run row30300Orientation.signs 2 0xb195b563)) = box30300_5_gram16_run32 := by decide +kernel

private theorem box30300_5_gram16_run : box30300_5_gram15_left.bind (run row30300Orientation.signs 34 0xb195b563b163653263a1321053a8a3b7b3a7a195b3653165a964a954ba73ba61b361a3615361a941312053a8b598b198a685816531652165819461949864856496549154) = box30300_5_gram16_run32 :=
  run_from_eq row30300Orientation.signs 32 2 0xb195b563b163653263a1321053a8a3b7b3a7a195b3653165a964a954ba73ba61b361a3615361a941312053a8b598b198a685816531652165819461949864856496549154 box30300_5_gram16_run0_eq (box30300_5_gram16_run32_eq)

def box30300_5_gram16 : Tree 12 := .close 34 0xb195b563b163653263a1321053a8a3b7b3a7a195b3653165a964a954ba73ba61b361a3615361a941312053a8b598b198a685816531652165819461949864856496549154
private theorem box30300_5_gram16_checked : box30300_5_gram16.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram15_left = true :=
  Tree.checkToFrom_close_eq box30300_5_gram16_run (by decide +kernel)

private def box30300_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram15_right.bind (run row30300Orientation.signs 32 0x97b697a5758376a1a6815361a980713087b976b990b875a87098319587a3819380939783a073a361936187b990b8709893b7b3a7a195319587a380939783ba739732a6b1a361a0619051a94187b993b7b3a787a3ba739732a6b1a361936193b7b3a7a195b365a361a9419780723031203210a195b1653165216581946194986487a3ba737063809260529042a3615061965190514051a941b598b3a7a195b365619498648164a954ba73a07350626032a361536150619651a94131203210b598b3a7a195b365a3653165216561942194a96498649254b0546032506196513120321053a8b598b4969386a68582654265316521656194219498648564a654965491544051))).map Grid.toRows)
private def box30300_5_gram17_run0 : Option (Grid 12) := box30300_5_gram17_run0Rows.map Grid.ofRows
private theorem box30300_5_gram17_run0_eq : (box30300_5_gram15_right.bind (run row30300Orientation.signs 32 0x97b697a5758376a1a6815361a980713087b976b990b875a87098319587a3819380939783a073a361936187b990b8709893b7b3a7a195319587a380939783ba739732a6b1a361a0619051a94187b993b7b3a787a3ba739732a6b1a361936193b7b3a7a195b365a361a9419780723031203210a195b1653165216581946194986487a3ba737063809260529042a3615061965190514051a941b598b3a7a195b365619498648164a954ba73a07350626032a361536150619651a94131203210b598b3a7a195b365a3653165216561942194a96498649254b0546032506196513120321053a8b598b4969386a68582654265316521656194219498648564a654965491544051)) = box30300_5_gram17_run0 := by decide +kernel

private def box30300_5_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram17_run0.bind (run row30300Orientation.signs 32 0x97b697a5758376a1a6815361a980713087b976b990b875a87098319587a3819380939783a073a361936187b990b8709893b7b3a7a195319587a380939783ba739732a6b1a361a0619051a94187b993b7b3a787a3ba739732a6b1a361936193b7b3a7a195b365a361a9419780723031203210a195b1653165216581946194986487a3ba737063809260529042a3615061965190514051a941b598b3a7a195b365619498648164a954ba73a07350626032a361536150619651a94131203210b598b3a7a195))).map Grid.toRows)
private def box30300_5_gram17_run32 : Option (Grid 12) := box30300_5_gram17_run32Rows.map Grid.ofRows
private theorem box30300_5_gram17_run32_eq : (box30300_5_gram17_run0.bind (run row30300Orientation.signs 32 0x97b697a5758376a1a6815361a980713087b976b990b875a87098319587a3819380939783a073a361936187b990b8709893b7b3a7a195319587a380939783ba739732a6b1a361a0619051a94187b993b7b3a787a3ba739732a6b1a361936193b7b3a7a195b365a361a9419780723031203210a195b1653165216581946194986487a3ba737063809260529042a3615061965190514051a941b598b3a7a195b365619498648164a954ba73a07350626032a361536150619651a94131203210b598b3a7a195)) = box30300_5_gram17_run32 := by decide +kernel

private def box30300_5_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram17_run32.bind (run row30300Orientation.signs 32 0x97b697a5758376a1a6815361a980713087b976b990b875a87098319587a3819380939783a073a361936187b990b8709893b7b3a7a195319587a380939783ba739732a6b1a361a0619051a94187b993b7b3a787a3ba739732a6b1a361936193b7b3a7a195b365a361a9419780723031203210a195b1653165216581946194986487a3ba73))).map Grid.toRows)
private def box30300_5_gram17_run64 : Option (Grid 12) := box30300_5_gram17_run64Rows.map Grid.ofRows
private theorem box30300_5_gram17_run64_eq : (box30300_5_gram17_run32.bind (run row30300Orientation.signs 32 0x97b697a5758376a1a6815361a980713087b976b990b875a87098319587a3819380939783a073a361936187b990b8709893b7b3a7a195319587a380939783ba739732a6b1a361a0619051a94187b993b7b3a787a3ba739732a6b1a361936193b7b3a7a195b365a361a9419780723031203210a195b1653165216581946194986487a3ba73)) = box30300_5_gram17_run64 := by decide +kernel

private def box30300_5_gram17_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram17_run64.bind (run row30300Orientation.signs 32 0x97b697a5758376a1a6815361a980713087b976b990b875a87098319587a3819380939783a073a361936187b990b8709893b7b3a7a195319587a380939783ba739732a6b1))).map Grid.toRows)
private def box30300_5_gram17_run96 : Option (Grid 12) := box30300_5_gram17_run96Rows.map Grid.ofRows
private theorem box30300_5_gram17_run96_eq : (box30300_5_gram17_run64.bind (run row30300Orientation.signs 32 0x97b697a5758376a1a6815361a980713087b976b990b875a87098319587a3819380939783a073a361936187b990b8709893b7b3a7a195319587a380939783ba739732a6b1)) = box30300_5_gram17_run96 := by decide +kernel

private def box30300_5_gram17_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram17_run96.bind (run row30300Orientation.signs 2 0x97b697a5))).map Grid.toRows)
private def box30300_5_gram17_run128 : Option (Grid 12) := box30300_5_gram17_run128Rows.map Grid.ofRows
private theorem box30300_5_gram17_run128_eq : (box30300_5_gram17_run96.bind (run row30300Orientation.signs 2 0x97b697a5)) = box30300_5_gram17_run128 := by decide +kernel

private theorem box30300_5_gram17_run : box30300_5_gram15_right.bind (run row30300Orientation.signs 130 0x97b697a5758376a1a6815361a980713087b976b990b875a87098319587a3819380939783a073a361936187b990b8709893b7b3a7a195319587a380939783ba739732a6b1a361a0619051a94187b993b7b3a787a3ba739732a6b1a361936193b7b3a7a195b365a361a9419780723031203210a195b1653165216581946194986487a3ba737063809260529042a3615061965190514051a941b598b3a7a195b365619498648164a954ba73a07350626032a361536150619651a94131203210b598b3a7a195b365a3653165216561942194a96498649254b0546032506196513120321053a8b598b4969386a68582654265316521656194219498648564a654965491544051) = box30300_5_gram17_run128 :=
  run_from_eq row30300Orientation.signs 32 98 0x97b697a5758376a1a6815361a980713087b976b990b875a87098319587a3819380939783a073a361936187b990b8709893b7b3a7a195319587a380939783ba739732a6b1a361a0619051a94187b993b7b3a787a3ba739732a6b1a361936193b7b3a7a195b365a361a9419780723031203210a195b1653165216581946194986487a3ba737063809260529042a3615061965190514051a941b598b3a7a195b365619498648164a954ba73a07350626032a361536150619651a94131203210b598b3a7a195b365a3653165216561942194a96498649254b0546032506196513120321053a8b598b4969386a68582654265316521656194219498648564a654965491544051 box30300_5_gram17_run0_eq (run_from_eq row30300Orientation.signs 32 66 0x97b697a5758376a1a6815361a980713087b976b990b875a87098319587a3819380939783a073a361936187b990b8709893b7b3a7a195319587a380939783ba739732a6b1a361a0619051a94187b993b7b3a787a3ba739732a6b1a361936193b7b3a7a195b365a361a9419780723031203210a195b1653165216581946194986487a3ba737063809260529042a3615061965190514051a941b598b3a7a195b365619498648164a954ba73a07350626032a361536150619651a94131203210b598b3a7a195 box30300_5_gram17_run32_eq (run_from_eq row30300Orientation.signs 32 34 0x97b697a5758376a1a6815361a980713087b976b990b875a87098319587a3819380939783a073a361936187b990b8709893b7b3a7a195319587a380939783ba739732a6b1a361a0619051a94187b993b7b3a787a3ba739732a6b1a361936193b7b3a7a195b365a361a9419780723031203210a195b1653165216581946194986487a3ba73 box30300_5_gram17_run64_eq (run_from_eq row30300Orientation.signs 32 2 0x97b697a5758376a1a6815361a980713087b976b990b875a87098319587a3819380939783a073a361936187b990b8709893b7b3a7a195319587a380939783ba739732a6b1 box30300_5_gram17_run96_eq (box30300_5_gram17_run128_eq))))

def box30300_5_gram17 : Tree 12 := .close 130 0x97b697a5758376a1a6815361a980713087b976b990b875a87098319587a3819380939783a073a361936187b990b8709893b7b3a7a195319587a380939783ba739732a6b1a361a0619051a94187b993b7b3a787a3ba739732a6b1a361936193b7b3a7a195b365a361a9419780723031203210a195b1653165216581946194986487a3ba737063809260529042a3615061965190514051a941b598b3a7a195b365619498648164a954ba73a07350626032a361536150619651a94131203210b598b3a7a195b365a3653165216561942194a96498649254b0546032506196513120321053a8b598b4969386a68582654265316521656194219498648564a654965491544051
private theorem box30300_5_gram17_checked : box30300_5_gram17.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram15_right = true :=
  Tree.checkToFrom_close_eq box30300_5_gram17_run (by decide +kernel)

def box30300_5_gram15 : Tree 12 := .split 23 0x536153a8b3a73165a361312053a8216521542194b0626052b561a3615061b1985386a68542658165619485649654 4 5 (100805217387496) box30300_5_gram16 box30300_5_gram17
private theorem box30300_5_gram15_checked : box30300_5_gram15.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram11_right = true :=
  Tree.checkToFrom_split_eq box30300_5_gram15_run box30300_5_gram15_left_eq box30300_5_gram15_right_eq box30300_5_gram16_checked box30300_5_gram17_checked

def box30300_5_gram11 : Tree 12 := .split 3 0xb19496519154 5 6 (40641725694742) box30300_5_gram12 box30300_5_gram15
private theorem box30300_5_gram11_checked : box30300_5_gram11.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram7_right = true :=
  Tree.checkToFrom_split_eq box30300_5_gram11_run box30300_5_gram11_left_eq box30300_5_gram11_right_eq box30300_5_gram12_checked box30300_5_gram15_checked

def box30300_5_gram7 : Tree 12 := .split 0 0x0 4 5 (89116408366095) box30300_5_gram8 box30300_5_gram11
theorem box30300_5_gram7_checked : box30300_5_gram7.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram6_left = true :=
  Tree.checkToFrom_split_eq box30300_5_gram7_run box30300_5_gram7_left_eq box30300_5_gram7_right_eq box30300_5_gram8_checked box30300_5_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
