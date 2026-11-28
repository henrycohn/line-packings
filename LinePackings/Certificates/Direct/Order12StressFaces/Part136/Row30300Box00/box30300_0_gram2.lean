module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box00.Bounds

/-! # Gram checks for row 30300 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30300_0_gram2_run : box30300_0_gram1_left.bind (run row30300Orientation.signs 0 0x0) = box30300_0_gram1_left :=
  run_from_zero row30300Orientation.signs 0 box30300_0_gram1_left

private def box30300_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram1_left 0 0 4 5 (61246738316794) false).map Grid.toRows)
private def box30300_0_gram2_left : Option (Grid 12) := box30300_0_gram2_leftRows.map Grid.ofRows
private theorem box30300_0_gram2_left_eq : splitChild? row30300Orientation.signs box30300_0_gram1_left 0 0 4 5 (61246738316794) false = box30300_0_gram2_left := by decide +kernel

private def box30300_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram1_left 0 0 4 5 (61246738316794) true).map Grid.toRows)
private def box30300_0_gram2_right : Option (Grid 12) := box30300_0_gram2_rightRows.map Grid.ofRows
private theorem box30300_0_gram2_right_eq : splitChild? row30300Orientation.signs box30300_0_gram1_left 0 0 4 5 (61246738316794) true = box30300_0_gram2_right := by decide +kernel

private def box30300_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram2_left.bind (run row30300Orientation.signs 14 0x2154549191545491915454919154a6525491a94121948564a2549154))).map Grid.toRows)
private def box30300_0_gram3_run0 : Option (Grid 12) := box30300_0_gram3_run0Rows.map Grid.ofRows
private theorem box30300_0_gram3_run0_eq : (box30300_0_gram2_left.bind (run row30300Orientation.signs 14 0x2154549191545491915454919154a6525491a94121948564a2549154)) = box30300_0_gram3_run0 := by decide +kernel

private theorem box30300_0_gram3_run : box30300_0_gram2_left.bind (run row30300Orientation.signs 14 0x2154549191545491915454919154a6525491a94121948564a2549154) = box30300_0_gram3_run0 :=
  box30300_0_gram3_run0_eq

private def box30300_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram3_run0 0 0 5 6 (59132926461447) false).map Grid.toRows)
private def box30300_0_gram3_left : Option (Grid 12) := box30300_0_gram3_leftRows.map Grid.ofRows
private theorem box30300_0_gram3_left_eq : splitChild? row30300Orientation.signs box30300_0_gram3_run0 0 0 5 6 (59132926461447) false = box30300_0_gram3_left := by decide +kernel

private def box30300_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram3_run0 0 0 5 6 (59132926461447) true).map Grid.toRows)
private def box30300_0_gram3_right : Option (Grid 12) := box30300_0_gram3_rightRows.map Grid.ofRows
private theorem box30300_0_gram3_right_eq : splitChild? row30300Orientation.signs box30300_0_gram3_run0 0 0 5 6 (59132926461447) true = box30300_0_gram3_right := by decide +kernel

private def box30300_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram3_left.bind (run row30300Orientation.signs 16 0xba73ba61b361a361b198b3a76194ba649864a65496548154a652a36196513120))).map Grid.toRows)
private def box30300_0_gram4_run0 : Option (Grid 12) := box30300_0_gram4_run0Rows.map Grid.ofRows
private theorem box30300_0_gram4_run0_eq : (box30300_0_gram3_left.bind (run row30300Orientation.signs 16 0xba73ba61b361a361b198b3a76194ba649864a65496548154a652a36196513120)) = box30300_0_gram4_run0 := by decide +kernel

private theorem box30300_0_gram4_run : box30300_0_gram3_left.bind (run row30300Orientation.signs 16 0xba73ba61b361a361b198b3a76194ba649864a65496548154a652a36196513120) = box30300_0_gram4_run0 :=
  box30300_0_gram4_run0_eq

def box30300_0_gram4 : Tree 12 := .close 16 0xba73ba61b361a361b198b3a76194ba649864a65496548154a652a36196513120
private theorem box30300_0_gram4_checked : box30300_0_gram4.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box30300_0_gram4_run (by decide +kernel)

private def box30300_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram3_right.bind (run row30300Orientation.signs 18 0xa653a36253626352a6326532321053a831a6a19561948564a954a6549654a36196513120))).map Grid.toRows)
private def box30300_0_gram5_run0 : Option (Grid 12) := box30300_0_gram5_run0Rows.map Grid.ofRows
private theorem box30300_0_gram5_run0_eq : (box30300_0_gram3_right.bind (run row30300Orientation.signs 18 0xa653a36253626352a6326532321053a831a6a19561948564a954a6549654a36196513120)) = box30300_0_gram5_run0 := by decide +kernel

private theorem box30300_0_gram5_run : box30300_0_gram3_right.bind (run row30300Orientation.signs 18 0xa653a36253626352a6326532321053a831a6a19561948564a954a6549654a36196513120) = box30300_0_gram5_run0 :=
  box30300_0_gram5_run0_eq

def box30300_0_gram5 : Tree 12 := .close 18 0xa653a36253626352a6326532321053a831a6a19561948564a954a6549654a36196513120
private theorem box30300_0_gram5_checked : box30300_0_gram5.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram3_right = true :=
  Tree.checkToFrom_close_eq box30300_0_gram5_run (by decide +kernel)

def box30300_0_gram3 : Tree 12 := .split 14 0x2154549191545491915454919154a6525491a94121948564a2549154 5 6 (59132926461447) box30300_0_gram4 box30300_0_gram5
private theorem box30300_0_gram3_checked : box30300_0_gram3.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box30300_0_gram3_run box30300_0_gram3_left_eq box30300_0_gram3_right_eq box30300_0_gram4_checked box30300_0_gram5_checked

private def box30300_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram2_right.bind (run row30300Orientation.signs 2 0x21949154))).map Grid.toRows)
private def box30300_0_gram6_run0 : Option (Grid 12) := box30300_0_gram6_run0Rows.map Grid.ofRows
private theorem box30300_0_gram6_run0_eq : (box30300_0_gram2_right.bind (run row30300Orientation.signs 2 0x21949154)) = box30300_0_gram6_run0 := by decide +kernel

private theorem box30300_0_gram6_run : box30300_0_gram2_right.bind (run row30300Orientation.signs 2 0x21949154) = box30300_0_gram6_run0 :=
  box30300_0_gram6_run0_eq

private def box30300_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram6_run0 0 0 5 6 (59132926461447) false).map Grid.toRows)
private def box30300_0_gram6_left : Option (Grid 12) := box30300_0_gram6_leftRows.map Grid.ofRows
private theorem box30300_0_gram6_left_eq : splitChild? row30300Orientation.signs box30300_0_gram6_run0 0 0 5 6 (59132926461447) false = box30300_0_gram6_left := by decide +kernel

private def box30300_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram6_run0 0 0 5 6 (59132926461447) true).map Grid.toRows)
private def box30300_0_gram6_right : Option (Grid 12) := box30300_0_gram6_rightRows.map Grid.ofRows
private theorem box30300_0_gram6_right_eq : splitChild? row30300Orientation.signs box30300_0_gram6_run0 0 0 5 6 (59132926461447) true = box30300_0_gram6_right := by decide +kernel

private theorem box30300_0_gram7_run : box30300_0_gram6_left.bind (run row30300Orientation.signs 0 0x0) = box30300_0_gram6_left :=
  run_from_zero row30300Orientation.signs 0 box30300_0_gram6_left

private def box30300_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram6_left 0 0 4 5 (85065168438236) false).map Grid.toRows)
private def box30300_0_gram7_left : Option (Grid 12) := box30300_0_gram7_leftRows.map Grid.ofRows
private theorem box30300_0_gram7_left_eq : splitChild? row30300Orientation.signs box30300_0_gram6_left 0 0 4 5 (85065168438236) false = box30300_0_gram7_left := by decide +kernel

private def box30300_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram6_left 0 0 4 5 (85065168438236) true).map Grid.toRows)
private def box30300_0_gram7_right : Option (Grid 12) := box30300_0_gram7_rightRows.map Grid.ofRows
private theorem box30300_0_gram7_right_eq : splitChild? row30300Orientation.signs box30300_0_gram6_left 0 0 4 5 (85065168438236) true = box30300_0_gram7_right := by decide +kernel

private def box30300_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram7_left.bind (run row30300Orientation.signs 9 0xa652965153a85386b19421948564a2549154))).map Grid.toRows)
private def box30300_0_gram8_run0 : Option (Grid 12) := box30300_0_gram8_run0Rows.map Grid.ofRows
private theorem box30300_0_gram8_run0_eq : (box30300_0_gram7_left.bind (run row30300Orientation.signs 9 0xa652965153a85386b19421948564a2549154)) = box30300_0_gram8_run0 := by decide +kernel

private theorem box30300_0_gram8_run : box30300_0_gram7_left.bind (run row30300Orientation.signs 9 0xa652965153a85386b19421948564a2549154) = box30300_0_gram8_run0 :=
  box30300_0_gram8_run0_eq

private def box30300_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram8_run0 0 0 5 6 (36371402267678) false).map Grid.toRows)
private def box30300_0_gram8_left : Option (Grid 12) := box30300_0_gram8_leftRows.map Grid.ofRows
private theorem box30300_0_gram8_left_eq : splitChild? row30300Orientation.signs box30300_0_gram8_run0 0 0 5 6 (36371402267678) false = box30300_0_gram8_left := by decide +kernel

private def box30300_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram8_run0 0 0 5 6 (36371402267678) true).map Grid.toRows)
private def box30300_0_gram8_right : Option (Grid 12) := box30300_0_gram8_rightRows.map Grid.ofRows
private theorem box30300_0_gram8_right_eq : splitChild? row30300Orientation.signs box30300_0_gram8_run0 0 0 5 6 (36371402267678) true = box30300_0_gram8_right := by decide +kernel

private def box30300_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram8_left.bind (run row30300Orientation.signs 29 0xa3b7b39696a59384a964986496549342ba61a361321043a8b19854a643a631a696a592a5a465a365a265a1658165216561a4a964a65496545361))).map Grid.toRows)
private def box30300_0_gram9_run0 : Option (Grid 12) := box30300_0_gram9_run0Rows.map Grid.ofRows
private theorem box30300_0_gram9_run0_eq : (box30300_0_gram8_left.bind (run row30300Orientation.signs 29 0xa3b7b39696a59384a964986496549342ba61a361321043a8b19854a643a631a696a592a5a465a365a265a1658165216561a4a964a65496545361)) = box30300_0_gram9_run0 := by decide +kernel

private theorem box30300_0_gram9_run : box30300_0_gram8_left.bind (run row30300Orientation.signs 29 0xa3b7b39696a59384a964986496549342ba61a361321043a8b19854a643a631a696a592a5a465a365a265a1658165216561a4a964a65496545361) = box30300_0_gram9_run0 :=
  box30300_0_gram9_run0_eq

def box30300_0_gram9 : Tree 12 := .close 29 0xa3b7b39696a59384a964986496549342ba61a361321043a8b19854a643a631a696a592a5a465a365a265a1658165216561a4a964a65496545361
private theorem box30300_0_gram9_checked : box30300_0_gram9.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box30300_0_gram9_run (by decide +kernel)

private def box30300_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram8_right.bind (run row30300Orientation.signs 14 0xa3b7ba61b361a3613120b19831a6a1658165216561949864a6549654))).map Grid.toRows)
private def box30300_0_gram10_run0 : Option (Grid 12) := box30300_0_gram10_run0Rows.map Grid.ofRows
private theorem box30300_0_gram10_run0_eq : (box30300_0_gram8_right.bind (run row30300Orientation.signs 14 0xa3b7ba61b361a3613120b19831a6a1658165216561949864a6549654)) = box30300_0_gram10_run0 := by decide +kernel

private theorem box30300_0_gram10_run : box30300_0_gram8_right.bind (run row30300Orientation.signs 14 0xa3b7ba61b361a3613120b19831a6a1658165216561949864a6549654) = box30300_0_gram10_run0 :=
  box30300_0_gram10_run0_eq

def box30300_0_gram10 : Tree 12 := .close 14 0xa3b7ba61b361a3613120b19831a6a1658165216561949864a6549654
private theorem box30300_0_gram10_checked : box30300_0_gram10.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram8_right = true :=
  Tree.checkToFrom_close_eq box30300_0_gram10_run (by decide +kernel)

def box30300_0_gram8 : Tree 12 := .split 9 0xa652965153a85386b19421948564a2549154 5 6 (36371402267678) box30300_0_gram9 box30300_0_gram10
private theorem box30300_0_gram8_checked : box30300_0_gram8.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram7_left = true :=
  Tree.checkToFrom_split_eq box30300_0_gram8_run box30300_0_gram8_left_eq box30300_0_gram8_right_eq box30300_0_gram9_checked box30300_0_gram10_checked

private def box30300_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram7_right.bind (run row30300Orientation.signs 27 0x5062603232103165a954a94153a8a195a361a941a1953165a94153a8a19561949654a3619651a94131205386b1948564a25491542154))).map Grid.toRows)
private def box30300_0_gram11_run0 : Option (Grid 12) := box30300_0_gram11_run0Rows.map Grid.ofRows
private theorem box30300_0_gram11_run0_eq : (box30300_0_gram7_right.bind (run row30300Orientation.signs 27 0x5062603232103165a954a94153a8a195a361a941a1953165a94153a8a19561949654a3619651a94131205386b1948564a25491542154)) = box30300_0_gram11_run0 := by decide +kernel

private theorem box30300_0_gram11_run : box30300_0_gram7_right.bind (run row30300Orientation.signs 27 0x5062603232103165a954a94153a8a195a361a941a1953165a94153a8a19561949654a3619651a94131205386b1948564a25491542154) = box30300_0_gram11_run0 :=
  box30300_0_gram11_run0_eq

private def box30300_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram11_run0 0 0 5 6 (36371402267678) false).map Grid.toRows)
private def box30300_0_gram11_left : Option (Grid 12) := box30300_0_gram11_leftRows.map Grid.ofRows
private theorem box30300_0_gram11_left_eq : splitChild? row30300Orientation.signs box30300_0_gram11_run0 0 0 5 6 (36371402267678) false = box30300_0_gram11_left := by decide +kernel

private def box30300_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram11_run0 0 0 5 6 (36371402267678) true).map Grid.toRows)
private def box30300_0_gram11_right : Option (Grid 12) := box30300_0_gram11_rightRows.map Grid.ofRows
private theorem box30300_0_gram11_right_eq : splitChild? row30300Orientation.signs box30300_0_gram11_run0 0 0 5 6 (36371402267678) true = box30300_0_gram11_right := by decide +kernel

private def box30300_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram11_left.bind (run row30300Orientation.signs 32 0xa3b7ba95a365b563b362b23053203210b098b3a78092ba6150619051213090b8b198b09853a6a365a16531658194a6548092506260329051321053a892a5a685a365a2658265816531652165a9649864856496545362b0625062a6526052536150616051))).map Grid.toRows)
private def box30300_0_gram12_run0 : Option (Grid 12) := box30300_0_gram12_run0Rows.map Grid.ofRows
private theorem box30300_0_gram12_run0_eq : (box30300_0_gram11_left.bind (run row30300Orientation.signs 32 0xa3b7ba95a365b563b362b23053203210b098b3a78092ba6150619051213090b8b198b09853a6a365a16531658194a6548092506260329051321053a892a5a685a365a2658265816531652165a9649864856496545362b0625062a6526052536150616051)) = box30300_0_gram12_run0 := by decide +kernel

private def box30300_0_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram12_run0.bind (run row30300Orientation.signs 18 0xa3b7ba95a365b563b362b23053203210b098b3a78092ba6150619051213090b8b198b098))).map Grid.toRows)
private def box30300_0_gram12_run32 : Option (Grid 12) := box30300_0_gram12_run32Rows.map Grid.ofRows
private theorem box30300_0_gram12_run32_eq : (box30300_0_gram12_run0.bind (run row30300Orientation.signs 18 0xa3b7ba95a365b563b362b23053203210b098b3a78092ba6150619051213090b8b198b098)) = box30300_0_gram12_run32 := by decide +kernel

private theorem box30300_0_gram12_run : box30300_0_gram11_left.bind (run row30300Orientation.signs 50 0xa3b7ba95a365b563b362b23053203210b098b3a78092ba6150619051213090b8b198b09853a6a365a16531658194a6548092506260329051321053a892a5a685a365a2658265816531652165a9649864856496545362b0625062a6526052536150616051) = box30300_0_gram12_run32 :=
  run_from_eq row30300Orientation.signs 32 18 0xa3b7ba95a365b563b362b23053203210b098b3a78092ba6150619051213090b8b198b09853a6a365a16531658194a6548092506260329051321053a892a5a685a365a2658265816531652165a9649864856496545362b0625062a6526052536150616051 box30300_0_gram12_run0_eq (box30300_0_gram12_run32_eq)

def box30300_0_gram12 : Tree 12 := .close 50 0xa3b7ba95a365b563b362b23053203210b098b3a78092ba6150619051213090b8b198b09853a6a365a16531658194a6548092506260329051321053a892a5a685a365a2658265816531652165a9649864856496545362b0625062a6526052536150616051
private theorem box30300_0_gram12_checked : box30300_0_gram12.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram11_left = true :=
  Tree.checkToFrom_close_eq box30300_0_gram12_run (by decide +kernel)

private def box30300_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram11_right.bind (run row30300Orientation.signs 3 0xa361a6858564))).map Grid.toRows)
private def box30300_0_gram13_run0 : Option (Grid 12) := box30300_0_gram13_run0Rows.map Grid.ofRows
private theorem box30300_0_gram13_run0_eq : (box30300_0_gram11_right.bind (run row30300Orientation.signs 3 0xa361a6858564)) = box30300_0_gram13_run0 := by decide +kernel

private theorem box30300_0_gram13_run : box30300_0_gram11_right.bind (run row30300Orientation.signs 3 0xa361a6858564) = box30300_0_gram13_run0 :=
  box30300_0_gram13_run0_eq

private def box30300_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram13_run0 0 0 4 5 (96974383498957) false).map Grid.toRows)
private def box30300_0_gram13_left : Option (Grid 12) := box30300_0_gram13_leftRows.map Grid.ofRows
private theorem box30300_0_gram13_left_eq : splitChild? row30300Orientation.signs box30300_0_gram13_run0 0 0 4 5 (96974383498957) false = box30300_0_gram13_left := by decide +kernel

private def box30300_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram13_run0 0 0 4 5 (96974383498957) true).map Grid.toRows)
private def box30300_0_gram13_right : Option (Grid 12) := box30300_0_gram13_rightRows.map Grid.ofRows
private theorem box30300_0_gram13_right_eq : splitChild? row30300Orientation.signs box30300_0_gram13_run0 0 0 4 5 (96974383498957) true = box30300_0_gram13_right := by decide +kernel

private def box30300_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram13_left.bind (run row30300Orientation.signs 14 0x805485a3a3615361312053a831a6a165216561948564a65496549154))).map Grid.toRows)
private def box30300_0_gram14_run0 : Option (Grid 12) := box30300_0_gram14_run0Rows.map Grid.ofRows
private theorem box30300_0_gram14_run0_eq : (box30300_0_gram13_left.bind (run row30300Orientation.signs 14 0x805485a3a3615361312053a831a6a165216561948564a65496549154)) = box30300_0_gram14_run0 := by decide +kernel

private theorem box30300_0_gram14_run : box30300_0_gram13_left.bind (run row30300Orientation.signs 14 0x805485a3a3615361312053a831a6a165216561948564a65496549154) = box30300_0_gram14_run0 :=
  box30300_0_gram14_run0_eq

def box30300_0_gram14 : Tree 12 := .close 14 0x805485a3a3615361312053a831a6a165216561948564a65496549154
private theorem box30300_0_gram14_checked : box30300_0_gram14.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram13_left = true :=
  Tree.checkToFrom_close_eq box30300_0_gram14_run (by decide +kernel)

private def box30300_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram13_right.bind (run row30300Orientation.signs 16 0x85a3a3615361a631312053a831a6a195a68521656194a9648564a65496549154))).map Grid.toRows)
private def box30300_0_gram15_run0 : Option (Grid 12) := box30300_0_gram15_run0Rows.map Grid.ofRows
private theorem box30300_0_gram15_run0_eq : (box30300_0_gram13_right.bind (run row30300Orientation.signs 16 0x85a3a3615361a631312053a831a6a195a68521656194a9648564a65496549154)) = box30300_0_gram15_run0 := by decide +kernel

private theorem box30300_0_gram15_run : box30300_0_gram13_right.bind (run row30300Orientation.signs 16 0x85a3a3615361a631312053a831a6a195a68521656194a9648564a65496549154) = box30300_0_gram15_run0 :=
  box30300_0_gram15_run0_eq

def box30300_0_gram15 : Tree 12 := .close 16 0x85a3a3615361a631312053a831a6a195a68521656194a9648564a65496549154
private theorem box30300_0_gram15_checked : box30300_0_gram15.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram13_right = true :=
  Tree.checkToFrom_close_eq box30300_0_gram15_run (by decide +kernel)

def box30300_0_gram13 : Tree 12 := .split 3 0xa361a6858564 4 5 (96974383498957) box30300_0_gram14 box30300_0_gram15
private theorem box30300_0_gram13_checked : box30300_0_gram13.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram11_right = true :=
  Tree.checkToFrom_split_eq box30300_0_gram13_run box30300_0_gram13_left_eq box30300_0_gram13_right_eq box30300_0_gram14_checked box30300_0_gram15_checked

def box30300_0_gram11 : Tree 12 := .split 27 0x5062603232103165a954a94153a8a195a361a941a1953165a94153a8a19561949654a3619651a94131205386b1948564a25491542154 5 6 (36371402267678) box30300_0_gram12 box30300_0_gram13
private theorem box30300_0_gram11_checked : box30300_0_gram11.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram7_right = true :=
  Tree.checkToFrom_split_eq box30300_0_gram11_run box30300_0_gram11_left_eq box30300_0_gram11_right_eq box30300_0_gram12_checked box30300_0_gram13_checked

def box30300_0_gram7 : Tree 12 := .split 0 0x0 4 5 (85065168438236) box30300_0_gram8 box30300_0_gram11
private theorem box30300_0_gram7_checked : box30300_0_gram7.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram6_left = true :=
  Tree.checkToFrom_split_eq box30300_0_gram7_run box30300_0_gram7_left_eq box30300_0_gram7_right_eq box30300_0_gram8_checked box30300_0_gram11_checked

private def box30300_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram6_right.bind (run row30300Orientation.signs 1 0xb194))).map Grid.toRows)
private def box30300_0_gram16_run0 : Option (Grid 12) := box30300_0_gram16_run0Rows.map Grid.ofRows
private theorem box30300_0_gram16_run0_eq : (box30300_0_gram6_right.bind (run row30300Orientation.signs 1 0xb194)) = box30300_0_gram16_run0 := by decide +kernel

private theorem box30300_0_gram16_run : box30300_0_gram6_right.bind (run row30300Orientation.signs 1 0xb194) = box30300_0_gram16_run0 :=
  box30300_0_gram16_run0_eq

private def box30300_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram16_run0 0 0 4 5 (85065168438236) false).map Grid.toRows)
private def box30300_0_gram16_left : Option (Grid 12) := box30300_0_gram16_leftRows.map Grid.ofRows
private theorem box30300_0_gram16_left_eq : splitChild? row30300Orientation.signs box30300_0_gram16_run0 0 0 4 5 (85065168438236) false = box30300_0_gram16_left := by decide +kernel

private def box30300_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram16_run0 0 0 4 5 (85065168438236) true).map Grid.toRows)
private def box30300_0_gram16_right : Option (Grid 12) := box30300_0_gram16_rightRows.map Grid.ofRows
private theorem box30300_0_gram16_right_eq : splitChild? row30300Orientation.signs box30300_0_gram16_run0 0 0 4 5 (85065168438236) true = box30300_0_gram16_right := by decide +kernel

private def box30300_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram16_left.bind (run row30300Orientation.signs 1 0x9154))).map Grid.toRows)
private def box30300_0_gram17_run0 : Option (Grid 12) := box30300_0_gram17_run0Rows.map Grid.ofRows
private theorem box30300_0_gram17_run0_eq : (box30300_0_gram16_left.bind (run row30300Orientation.signs 1 0x9154)) = box30300_0_gram17_run0 := by decide +kernel

private theorem box30300_0_gram17_run : box30300_0_gram16_left.bind (run row30300Orientation.signs 1 0x9154) = box30300_0_gram17_run0 :=
  box30300_0_gram17_run0_eq

private def box30300_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram17_run0 0 0 5 6 (81894450655215) false).map Grid.toRows)
private def box30300_0_gram17_left : Option (Grid 12) := box30300_0_gram17_leftRows.map Grid.ofRows
private theorem box30300_0_gram17_left_eq : splitChild? row30300Orientation.signs box30300_0_gram17_run0 0 0 5 6 (81894450655215) false = box30300_0_gram17_left := by decide +kernel

private def box30300_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram17_run0 0 0 5 6 (81894450655215) true).map Grid.toRows)
private def box30300_0_gram17_right : Option (Grid 12) := box30300_0_gram17_rightRows.map Grid.ofRows
private theorem box30300_0_gram17_right_eq : splitChild? row30300Orientation.signs box30300_0_gram17_run0 0 0 5 6 (81894450655215) true = box30300_0_gram17_right := by decide +kernel

private def box30300_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram17_left.bind (run row30300Orientation.signs 21 0xa65353626352321053a8a3b7ba61b361a361b19831a6a65481543120a685216561949864856496549651))).map Grid.toRows)
private def box30300_0_gram18_run0 : Option (Grid 12) := box30300_0_gram18_run0Rows.map Grid.ofRows
private theorem box30300_0_gram18_run0_eq : (box30300_0_gram17_left.bind (run row30300Orientation.signs 21 0xa65353626352321053a8a3b7ba61b361a361b19831a6a65481543120a685216561949864856496549651)) = box30300_0_gram18_run0 := by decide +kernel

private theorem box30300_0_gram18_run : box30300_0_gram17_left.bind (run row30300Orientation.signs 21 0xa65353626352321053a8a3b7ba61b361a361b19831a6a65481543120a685216561949864856496549651) = box30300_0_gram18_run0 :=
  box30300_0_gram18_run0_eq

def box30300_0_gram18 : Tree 12 := .close 21 0xa65353626352321053a8a3b7ba61b361a361b19831a6a65481543120a685216561949864856496549651
private theorem box30300_0_gram18_checked : box30300_0_gram18.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram17_left = true :=
  Tree.checkToFrom_close_eq box30300_0_gram18_run (by decide +kernel)

private def box30300_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram17_right.bind (run row30300Orientation.signs 6 0xa361a652a254312021656154))).map Grid.toRows)
private def box30300_0_gram19_run0 : Option (Grid 12) := box30300_0_gram19_run0Rows.map Grid.ofRows
private theorem box30300_0_gram19_run0_eq : (box30300_0_gram17_right.bind (run row30300Orientation.signs 6 0xa361a652a254312021656154)) = box30300_0_gram19_run0 := by decide +kernel

private theorem box30300_0_gram19_run : box30300_0_gram17_right.bind (run row30300Orientation.signs 6 0xa361a652a254312021656154) = box30300_0_gram19_run0 :=
  box30300_0_gram19_run0_eq

private def box30300_0_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram19_run0 0 0 4 5 (73155953377515) false).map Grid.toRows)
private def box30300_0_gram19_left : Option (Grid 12) := box30300_0_gram19_leftRows.map Grid.ofRows
private theorem box30300_0_gram19_left_eq : splitChild? row30300Orientation.signs box30300_0_gram19_run0 0 0 4 5 (73155953377515) false = box30300_0_gram19_left := by decide +kernel

private def box30300_0_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram19_run0 0 0 4 5 (73155953377515) true).map Grid.toRows)
private def box30300_0_gram19_right : Option (Grid 12) := box30300_0_gram19_rightRows.map Grid.ofRows
private theorem box30300_0_gram19_right_eq : splitChild? row30300Orientation.signs box30300_0_gram19_run0 0 0 4 5 (73155953377515) true = box30300_0_gram19_right := by decide +kernel

private def box30300_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram19_left.bind (run row30300Orientation.signs 20 0x538663a5a6856385856465838563536263525320321053a831a6a685216561948564965491542154))).map Grid.toRows)
private def box30300_0_gram20_run0 : Option (Grid 12) := box30300_0_gram20_run0Rows.map Grid.ofRows
private theorem box30300_0_gram20_run0_eq : (box30300_0_gram19_left.bind (run row30300Orientation.signs 20 0x538663a5a6856385856465838563536263525320321053a831a6a685216561948564965491542154)) = box30300_0_gram20_run0 := by decide +kernel

private theorem box30300_0_gram20_run : box30300_0_gram19_left.bind (run row30300Orientation.signs 20 0x538663a5a6856385856465838563536263525320321053a831a6a685216561948564965491542154) = box30300_0_gram20_run0 :=
  box30300_0_gram20_run0_eq

def box30300_0_gram20 : Tree 12 := .close 20 0x538663a5a6856385856465838563536263525320321053a831a6a685216561948564965491542154
private theorem box30300_0_gram20_checked : box30300_0_gram20.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram19_left = true :=
  Tree.checkToFrom_close_eq box30300_0_gram20_run (by decide +kernel)

private def box30300_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram19_right.bind (run row30300Orientation.signs 27 0xa263a653a253536263526532321053a83165216561949654a2545362a36196513120321053a831a6a685426521658564a65491546154))).map Grid.toRows)
private def box30300_0_gram21_run0 : Option (Grid 12) := box30300_0_gram21_run0Rows.map Grid.ofRows
private theorem box30300_0_gram21_run0_eq : (box30300_0_gram19_right.bind (run row30300Orientation.signs 27 0xa263a653a253536263526532321053a83165216561949654a2545362a36196513120321053a831a6a685426521658564a65491546154)) = box30300_0_gram21_run0 := by decide +kernel

private theorem box30300_0_gram21_run : box30300_0_gram19_right.bind (run row30300Orientation.signs 27 0xa263a653a253536263526532321053a83165216561949654a2545362a36196513120321053a831a6a685426521658564a65491546154) = box30300_0_gram21_run0 :=
  box30300_0_gram21_run0_eq

def box30300_0_gram21 : Tree 12 := .close 27 0xa263a653a253536263526532321053a83165216561949654a2545362a36196513120321053a831a6a685426521658564a65491546154
private theorem box30300_0_gram21_checked : box30300_0_gram21.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram19_right = true :=
  Tree.checkToFrom_close_eq box30300_0_gram21_run (by decide +kernel)

def box30300_0_gram19 : Tree 12 := .split 6 0xa361a652a254312021656154 4 5 (73155953377515) box30300_0_gram20 box30300_0_gram21
private theorem box30300_0_gram19_checked : box30300_0_gram19.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram17_right = true :=
  Tree.checkToFrom_split_eq box30300_0_gram19_run box30300_0_gram19_left_eq box30300_0_gram19_right_eq box30300_0_gram20_checked box30300_0_gram21_checked

def box30300_0_gram17 : Tree 12 := .split 1 0x9154 5 6 (81894450655215) box30300_0_gram18 box30300_0_gram19
private theorem box30300_0_gram17_checked : box30300_0_gram17.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram16_left = true :=
  Tree.checkToFrom_split_eq box30300_0_gram17_run box30300_0_gram17_left_eq box30300_0_gram17_right_eq box30300_0_gram18_checked box30300_0_gram19_checked

private def box30300_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram16_right.bind (run row30300Orientation.signs 10 0xa195a954a941a195a941a195a941a195a9419154))).map Grid.toRows)
private def box30300_0_gram22_run0 : Option (Grid 12) := box30300_0_gram22_run0Rows.map Grid.ofRows
private theorem box30300_0_gram22_run0_eq : (box30300_0_gram16_right.bind (run row30300Orientation.signs 10 0xa195a954a941a195a941a195a941a195a9419154)) = box30300_0_gram22_run0 := by decide +kernel

private theorem box30300_0_gram22_run : box30300_0_gram16_right.bind (run row30300Orientation.signs 10 0xa195a954a941a195a941a195a941a195a9419154) = box30300_0_gram22_run0 :=
  box30300_0_gram22_run0_eq

private def box30300_0_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram22_run0 0 0 5 6 (81894450655215) false).map Grid.toRows)
private def box30300_0_gram22_left : Option (Grid 12) := box30300_0_gram22_leftRows.map Grid.ofRows
private theorem box30300_0_gram22_left_eq : splitChild? row30300Orientation.signs box30300_0_gram22_run0 0 0 5 6 (81894450655215) false = box30300_0_gram22_left := by decide +kernel

private def box30300_0_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram22_run0 0 0 5 6 (81894450655215) true).map Grid.toRows)
private def box30300_0_gram22_right : Option (Grid 12) := box30300_0_gram22_rightRows.map Grid.ofRows
private theorem box30300_0_gram22_right_eq : splitChild? row30300Orientation.signs box30300_0_gram22_run0 0 0 5 6 (81894450655215) true = box30300_0_gram22_right := by decide +kernel

private def box30300_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram22_left.bind (run row30300Orientation.signs 5 0xa3619651312021656154))).map Grid.toRows)
private def box30300_0_gram23_run0 : Option (Grid 12) := box30300_0_gram23_run0Rows.map Grid.ofRows
private theorem box30300_0_gram23_run0_eq : (box30300_0_gram22_left.bind (run row30300Orientation.signs 5 0xa3619651312021656154)) = box30300_0_gram23_run0 := by decide +kernel

private theorem box30300_0_gram23_run : box30300_0_gram22_left.bind (run row30300Orientation.signs 5 0xa3619651312021656154) = box30300_0_gram23_run0 :=
  box30300_0_gram23_run0_eq

private def box30300_0_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram23_run0 0 0 4 5 (96974383498957) false).map Grid.toRows)
private def box30300_0_gram23_left : Option (Grid 12) := box30300_0_gram23_leftRows.map Grid.ofRows
private theorem box30300_0_gram23_left_eq : splitChild? row30300Orientation.signs box30300_0_gram23_run0 0 0 4 5 (96974383498957) false = box30300_0_gram23_left := by decide +kernel

private def box30300_0_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram23_run0 0 0 4 5 (96974383498957) true).map Grid.toRows)
private def box30300_0_gram23_right : Option (Grid 12) := box30300_0_gram23_rightRows.map Grid.ofRows
private theorem box30300_0_gram23_right_eq : splitChild? row30300Orientation.signs box30300_0_gram23_run0 0 0 4 5 (96974383498957) true = box30300_0_gram23_right := by decide +kernel

private def box30300_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram23_left.bind (run row30300Orientation.signs 15 0xa3b7ba61b361a3613120b19831a6a6858165216561949864856496549154))).map Grid.toRows)
private def box30300_0_gram24_run0 : Option (Grid 12) := box30300_0_gram24_run0Rows.map Grid.ofRows
private theorem box30300_0_gram24_run0_eq : (box30300_0_gram23_left.bind (run row30300Orientation.signs 15 0xa3b7ba61b361a3613120b19831a6a6858165216561949864856496549154)) = box30300_0_gram24_run0 := by decide +kernel

private theorem box30300_0_gram24_run : box30300_0_gram23_left.bind (run row30300Orientation.signs 15 0xa3b7ba61b361a3613120b19831a6a6858165216561949864856496549154) = box30300_0_gram24_run0 :=
  box30300_0_gram24_run0_eq

def box30300_0_gram24 : Tree 12 := .close 15 0xa3b7ba61b361a3613120b19831a6a6858165216561949864856496549154
private theorem box30300_0_gram24_checked : box30300_0_gram24.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram23_left = true :=
  Tree.checkToFrom_close_eq box30300_0_gram24_run (by decide +kernel)

private def box30300_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram23_right.bind (run row30300Orientation.signs 32 0xa685856485a3a683a653536263526532a361321063a83165a653536263523120321053a831652194a3615361a63153203120321053a831a6a195a685426521656194856496549154))).map Grid.toRows)
private def box30300_0_gram25_run0 : Option (Grid 12) := box30300_0_gram25_run0Rows.map Grid.ofRows
private theorem box30300_0_gram25_run0_eq : (box30300_0_gram23_right.bind (run row30300Orientation.signs 32 0xa685856485a3a683a653536263526532a361321063a83165a653536263523120321053a831652194a3615361a63153203120321053a831a6a195a685426521656194856496549154)) = box30300_0_gram25_run0 := by decide +kernel

private def box30300_0_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram25_run0.bind (run row30300Orientation.signs 4 0xa685856485a3a683))).map Grid.toRows)
private def box30300_0_gram25_run32 : Option (Grid 12) := box30300_0_gram25_run32Rows.map Grid.ofRows
private theorem box30300_0_gram25_run32_eq : (box30300_0_gram25_run0.bind (run row30300Orientation.signs 4 0xa685856485a3a683)) = box30300_0_gram25_run32 := by decide +kernel

private theorem box30300_0_gram25_run : box30300_0_gram23_right.bind (run row30300Orientation.signs 36 0xa685856485a3a683a653536263526532a361321063a83165a653536263523120321053a831652194a3615361a63153203120321053a831a6a195a685426521656194856496549154) = box30300_0_gram25_run32 :=
  run_from_eq row30300Orientation.signs 32 4 0xa685856485a3a683a653536263526532a361321063a83165a653536263523120321053a831652194a3615361a63153203120321053a831a6a195a685426521656194856496549154 box30300_0_gram25_run0_eq (box30300_0_gram25_run32_eq)

def box30300_0_gram25 : Tree 12 := .close 36 0xa685856485a3a683a653536263526532a361321063a83165a653536263523120321053a831652194a3615361a63153203120321053a831a6a195a685426521656194856496549154
private theorem box30300_0_gram25_checked : box30300_0_gram25.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram23_right = true :=
  Tree.checkToFrom_close_eq box30300_0_gram25_run (by decide +kernel)

def box30300_0_gram23 : Tree 12 := .split 5 0xa3619651312021656154 4 5 (96974383498957) box30300_0_gram24 box30300_0_gram25
private theorem box30300_0_gram23_checked : box30300_0_gram23.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram22_left = true :=
  Tree.checkToFrom_split_eq box30300_0_gram23_run box30300_0_gram23_left_eq box30300_0_gram23_right_eq box30300_0_gram24_checked box30300_0_gram25_checked

private def box30300_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram22_right.bind (run row30300Orientation.signs 3 0x3120b4652165))).map Grid.toRows)
private def box30300_0_gram26_run0 : Option (Grid 12) := box30300_0_gram26_run0Rows.map Grid.ofRows
private theorem box30300_0_gram26_run0_eq : (box30300_0_gram22_right.bind (run row30300Orientation.signs 3 0x3120b4652165)) = box30300_0_gram26_run0 := by decide +kernel

private theorem box30300_0_gram26_run : box30300_0_gram22_right.bind (run row30300Orientation.signs 3 0x3120b4652165) = box30300_0_gram26_run0 :=
  box30300_0_gram26_run0_eq

private def box30300_0_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram26_run0 0 0 4 5 (96974383498957) false).map Grid.toRows)
private def box30300_0_gram26_left : Option (Grid 12) := box30300_0_gram26_leftRows.map Grid.ofRows
private theorem box30300_0_gram26_left_eq : splitChild? row30300Orientation.signs box30300_0_gram26_run0 0 0 4 5 (96974383498957) false = box30300_0_gram26_left := by decide +kernel

private def box30300_0_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram26_run0 0 0 4 5 (96974383498957) true).map Grid.toRows)
private def box30300_0_gram26_right : Option (Grid 12) := box30300_0_gram26_rightRows.map Grid.ofRows
private theorem box30300_0_gram26_right_eq : splitChild? row30300Orientation.signs box30300_0_gram26_run0 0 0 4 5 (96974383498957) true = box30300_0_gram26_right := by decide +kernel

private def box30300_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram26_left.bind (run row30300Orientation.signs 10 0xa36193b8a254b3613120a1952165b19491546154))).map Grid.toRows)
private def box30300_0_gram27_run0 : Option (Grid 12) := box30300_0_gram27_run0Rows.map Grid.ofRows
private theorem box30300_0_gram27_run0_eq : (box30300_0_gram26_left.bind (run row30300Orientation.signs 10 0xa36193b8a254b3613120a1952165b19491546154)) = box30300_0_gram27_run0 := by decide +kernel

private theorem box30300_0_gram27_run : box30300_0_gram26_left.bind (run row30300Orientation.signs 10 0xa36193b8a254b3613120a1952165b19491546154) = box30300_0_gram27_run0 :=
  box30300_0_gram27_run0_eq

private def box30300_0_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram27_run0 0 0 5 6 (93275212752099) false).map Grid.toRows)
private def box30300_0_gram27_left : Option (Grid 12) := box30300_0_gram27_leftRows.map Grid.ofRows
private theorem box30300_0_gram27_left_eq : splitChild? row30300Orientation.signs box30300_0_gram27_run0 0 0 5 6 (93275212752099) false = box30300_0_gram27_left := by decide +kernel

private def box30300_0_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram27_run0 0 0 5 6 (93275212752099) true).map Grid.toRows)
private def box30300_0_gram27_right : Option (Grid 12) := box30300_0_gram27_rightRows.map Grid.ofRows
private theorem box30300_0_gram27_right_eq : splitChild? row30300Orientation.signs box30300_0_gram27_run0 0 0 5 6 (93275212752099) true = box30300_0_gram27_right := by decide +kernel

private def box30300_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram27_left.bind (run row30300Orientation.signs 17 0x86434382635243525361321053b853a831a6a685826542652165619485649654a652))).map Grid.toRows)
private def box30300_0_gram28_run0 : Option (Grid 12) := box30300_0_gram28_run0Rows.map Grid.ofRows
private theorem box30300_0_gram28_run0_eq : (box30300_0_gram27_left.bind (run row30300Orientation.signs 17 0x86434382635243525361321053b853a831a6a685826542652165619485649654a652)) = box30300_0_gram28_run0 := by decide +kernel

private theorem box30300_0_gram28_run : box30300_0_gram27_left.bind (run row30300Orientation.signs 17 0x86434382635243525361321053b853a831a6a685826542652165619485649654a652) = box30300_0_gram28_run0 :=
  box30300_0_gram28_run0_eq

def box30300_0_gram28 : Tree 12 := .close 17 0x86434382635243525361321053b853a831a6a685826542652165619485649654a652
private theorem box30300_0_gram28_checked : box30300_0_gram28.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram27_left = true :=
  Tree.checkToFrom_close_eq box30300_0_gram28_run (by decide +kernel)

private def box30300_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram27_right.bind (run row30300Orientation.signs 22 0xa28582658563a253a243438253626352321032653165536153989361312053a8826542652165856496546154))).map Grid.toRows)
private def box30300_0_gram29_run0 : Option (Grid 12) := box30300_0_gram29_run0Rows.map Grid.ofRows
private theorem box30300_0_gram29_run0_eq : (box30300_0_gram27_right.bind (run row30300Orientation.signs 22 0xa28582658563a253a243438253626352321032653165536153989361312053a8826542652165856496546154)) = box30300_0_gram29_run0 := by decide +kernel

private theorem box30300_0_gram29_run : box30300_0_gram27_right.bind (run row30300Orientation.signs 22 0xa28582658563a253a243438253626352321032653165536153989361312053a8826542652165856496546154) = box30300_0_gram29_run0 :=
  box30300_0_gram29_run0_eq

def box30300_0_gram29 : Tree 12 := .close 22 0xa28582658563a253a243438253626352321032653165536153989361312053a8826542652165856496546154
private theorem box30300_0_gram29_checked : box30300_0_gram29.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram27_right = true :=
  Tree.checkToFrom_close_eq box30300_0_gram29_run (by decide +kernel)

def box30300_0_gram27 : Tree 12 := .split 10 0xa36193b8a254b3613120a1952165b19491546154 5 6 (93275212752099) box30300_0_gram28 box30300_0_gram29
private theorem box30300_0_gram27_checked : box30300_0_gram27.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram26_left = true :=
  Tree.checkToFrom_split_eq box30300_0_gram27_run box30300_0_gram27_left_eq box30300_0_gram27_right_eq box30300_0_gram28_checked box30300_0_gram29_checked

private def box30300_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram26_right.bind (run row30300Orientation.signs 13 0xa195a941a195a6b1a94193b8a195b361a941a195b19496549154))).map Grid.toRows)
private def box30300_0_gram30_run0 : Option (Grid 12) := box30300_0_gram30_run0Rows.map Grid.ofRows
private theorem box30300_0_gram30_run0_eq : (box30300_0_gram26_right.bind (run row30300Orientation.signs 13 0xa195a941a195a6b1a94193b8a195b361a941a195b19496549154)) = box30300_0_gram30_run0 := by decide +kernel

private theorem box30300_0_gram30_run : box30300_0_gram26_right.bind (run row30300Orientation.signs 13 0xa195a941a195a6b1a94193b8a195b361a941a195b19496549154) = box30300_0_gram30_run0 :=
  box30300_0_gram30_run0_eq

private def box30300_0_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram30_run0 0 0 5 6 (93275212752099) false).map Grid.toRows)
private def box30300_0_gram30_left : Option (Grid 12) := box30300_0_gram30_leftRows.map Grid.ofRows
private theorem box30300_0_gram30_left_eq : splitChild? row30300Orientation.signs box30300_0_gram30_run0 0 0 5 6 (93275212752099) false = box30300_0_gram30_left := by decide +kernel

private def box30300_0_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram30_run0 0 0 5 6 (93275212752099) true).map Grid.toRows)
private def box30300_0_gram30_right : Option (Grid 12) := box30300_0_gram30_rightRows.map Grid.ofRows
private theorem box30300_0_gram30_right_eq : splitChild? row30300Orientation.signs box30300_0_gram30_run0 0 0 5 6 (93275212752099) true = box30300_0_gram30_right := by decide +kernel

private def box30300_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram30_left.bind (run row30300Orientation.signs 32 0x93b797a575b375635362934276a1321063a8b3a7b38531a4ba7343825362a652a342a2103210b38531a4a0434382a342a04240513210b5983165438253629842321031652194a254925443925042a6b153a1a3619361a05140515021312053a871a5a19582654265b165216585646154a361a941))).map Grid.toRows)
private def box30300_0_gram31_run0 : Option (Grid 12) := box30300_0_gram31_run0Rows.map Grid.ofRows
private theorem box30300_0_gram31_run0_eq : (box30300_0_gram30_left.bind (run row30300Orientation.signs 32 0x93b797a575b375635362934276a1321063a8b3a7b38531a4ba7343825362a652a342a2103210b38531a4a0434382a342a04240513210b5983165438253629842321031652194a254925443925042a6b153a1a3619361a05140515021312053a871a5a19582654265b165216585646154a361a941)) = box30300_0_gram31_run0 := by decide +kernel

private def box30300_0_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram31_run0.bind (run row30300Orientation.signs 26 0x93b797a575b375635362934276a1321063a8b3a7b38531a4ba7343825362a652a342a2103210b38531a4a0434382a342a0424051))).map Grid.toRows)
private def box30300_0_gram31_run32 : Option (Grid 12) := box30300_0_gram31_run32Rows.map Grid.ofRows
private theorem box30300_0_gram31_run32_eq : (box30300_0_gram31_run0.bind (run row30300Orientation.signs 26 0x93b797a575b375635362934276a1321063a8b3a7b38531a4ba7343825362a652a342a2103210b38531a4a0434382a342a0424051)) = box30300_0_gram31_run32 := by decide +kernel

private theorem box30300_0_gram31_run : box30300_0_gram30_left.bind (run row30300Orientation.signs 58 0x93b797a575b375635362934276a1321063a8b3a7b38531a4ba7343825362a652a342a2103210b38531a4a0434382a342a04240513210b5983165438253629842321031652194a254925443925042a6b153a1a3619361a05140515021312053a871a5a19582654265b165216585646154a361a941) = box30300_0_gram31_run32 :=
  run_from_eq row30300Orientation.signs 32 26 0x93b797a575b375635362934276a1321063a8b3a7b38531a4ba7343825362a652a342a2103210b38531a4a0434382a342a04240513210b5983165438253629842321031652194a254925443925042a6b153a1a3619361a05140515021312053a871a5a19582654265b165216585646154a361a941 box30300_0_gram31_run0_eq (box30300_0_gram31_run32_eq)

def box30300_0_gram31 : Tree 12 := .close 58 0x93b797a575b375635362934276a1321063a8b3a7b38531a4ba7343825362a652a342a2103210b38531a4a0434382a342a04240513210b5983165438253629842321031652194a254925443925042a6b153a1a3619361a05140515021312053a871a5a19582654265b165216585646154a361a941
private theorem box30300_0_gram31_checked : box30300_0_gram31.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram30_left = true :=
  Tree.checkToFrom_close_eq box30300_0_gram31_run (by decide +kernel)

private def box30300_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram30_right.bind (run row30300Orientation.signs 21 0x96b863a893a798644392a6b1ba61a3619361312097b52165b594b194618481548196b4658564a6549654))).map Grid.toRows)
private def box30300_0_gram32_run0 : Option (Grid 12) := box30300_0_gram32_run0Rows.map Grid.ofRows
private theorem box30300_0_gram32_run0_eq : (box30300_0_gram30_right.bind (run row30300Orientation.signs 21 0x96b863a893a798644392a6b1ba61a3619361312097b52165b594b194618481548196b4658564a6549654)) = box30300_0_gram32_run0 := by decide +kernel

private theorem box30300_0_gram32_run : box30300_0_gram30_right.bind (run row30300Orientation.signs 21 0x96b863a893a798644392a6b1ba61a3619361312097b52165b594b194618481548196b4658564a6549654) = box30300_0_gram32_run0 :=
  box30300_0_gram32_run0_eq

private def box30300_0_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram32_run0 0 0 4 5 (102928991029317) false).map Grid.toRows)
private def box30300_0_gram32_left : Option (Grid 12) := box30300_0_gram32_leftRows.map Grid.ofRows
private theorem box30300_0_gram32_left_eq : splitChild? row30300Orientation.signs box30300_0_gram32_run0 0 0 4 5 (102928991029317) false = box30300_0_gram32_left := by decide +kernel

private def box30300_0_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram32_run0 0 0 4 5 (102928991029317) true).map Grid.toRows)
private def box30300_0_gram32_right : Option (Grid 12) := box30300_0_gram32_rightRows.map Grid.ofRows
private theorem box30300_0_gram32_right_eq : splitChild? row30300Orientation.signs box30300_0_gram32_run0 0 0 4 5 (102928991029317) true = box30300_0_gram32_right := by decide +kernel

private def box30300_0_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram32_left.bind (run row30300Orientation.signs 30 0x93b7b3a793a5a395935443825362a9413210319693b7b3a797b5a195b361a361a941312075ba53a8a19582652165b594b19461848564965491548154))).map Grid.toRows)
private def box30300_0_gram33_run0 : Option (Grid 12) := box30300_0_gram33_run0Rows.map Grid.ofRows
private theorem box30300_0_gram33_run0_eq : (box30300_0_gram32_left.bind (run row30300Orientation.signs 30 0x93b7b3a793a5a395935443825362a9413210319693b7b3a797b5a195b361a361a941312075ba53a8a19582652165b594b19461848564965491548154)) = box30300_0_gram33_run0 := by decide +kernel

private theorem box30300_0_gram33_run : box30300_0_gram32_left.bind (run row30300Orientation.signs 30 0x93b7b3a793a5a395935443825362a9413210319693b7b3a797b5a195b361a361a941312075ba53a8a19582652165b594b19461848564965491548154) = box30300_0_gram33_run0 :=
  box30300_0_gram33_run0_eq

def box30300_0_gram33 : Tree 12 := .close 30 0x93b7b3a793a5a395935443825362a9413210319693b7b3a797b5a195b361a361a941312075ba53a8a19582652165b594b19461848564965491548154
private theorem box30300_0_gram33_checked : box30300_0_gram33.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram32_left = true :=
  Tree.checkToFrom_close_eq box30300_0_gram33_run (by decide +kernel)

private def box30300_0_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram32_right.bind (run row30300Orientation.signs 32 0x6391312063a83298319893b7b3a797b59285216575a431a4b5946184985481544382a6b1b361a3613120321075ba63a8b5983196a195b865b46574658265b1652165b594b19461942194618498648564a6549654925491548154))).map Grid.toRows)
private def box30300_0_gram34_run0 : Option (Grid 12) := box30300_0_gram34_run0Rows.map Grid.ofRows
private theorem box30300_0_gram34_run0_eq : (box30300_0_gram32_right.bind (run row30300Orientation.signs 32 0x6391312063a83298319893b7b3a797b59285216575a431a4b5946184985481544382a6b1b361a3613120321075ba63a8b5983196a195b865b46574658265b1652165b594b19461942194618498648564a6549654925491548154)) = box30300_0_gram34_run0 := by decide +kernel

private def box30300_0_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram34_run0.bind (run row30300Orientation.signs 13 0x6391312063a83298319893b7b3a797b59285216575a431a4b594))).map Grid.toRows)
private def box30300_0_gram34_run32 : Option (Grid 12) := box30300_0_gram34_run32Rows.map Grid.ofRows
private theorem box30300_0_gram34_run32_eq : (box30300_0_gram34_run0.bind (run row30300Orientation.signs 13 0x6391312063a83298319893b7b3a797b59285216575a431a4b594)) = box30300_0_gram34_run32 := by decide +kernel

private theorem box30300_0_gram34_run : box30300_0_gram32_right.bind (run row30300Orientation.signs 45 0x6391312063a83298319893b7b3a797b59285216575a431a4b5946184985481544382a6b1b361a3613120321075ba63a8b5983196a195b865b46574658265b1652165b594b19461942194618498648564a6549654925491548154) = box30300_0_gram34_run32 :=
  run_from_eq row30300Orientation.signs 32 13 0x6391312063a83298319893b7b3a797b59285216575a431a4b5946184985481544382a6b1b361a3613120321075ba63a8b5983196a195b865b46574658265b1652165b594b19461942194618498648564a6549654925491548154 box30300_0_gram34_run0_eq (box30300_0_gram34_run32_eq)

def box30300_0_gram34 : Tree 12 := .close 45 0x6391312063a83298319893b7b3a797b59285216575a431a4b5946184985481544382a6b1b361a3613120321075ba63a8b5983196a195b865b46574658265b1652165b594b19461942194618498648564a6549654925491548154
private theorem box30300_0_gram34_checked : box30300_0_gram34.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram32_right = true :=
  Tree.checkToFrom_close_eq box30300_0_gram34_run (by decide +kernel)

def box30300_0_gram32 : Tree 12 := .split 21 0x96b863a893a798644392a6b1ba61a3619361312097b52165b594b194618481548196b4658564a6549654 4 5 (102928991029317) box30300_0_gram33 box30300_0_gram34
private theorem box30300_0_gram32_checked : box30300_0_gram32.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram30_right = true :=
  Tree.checkToFrom_split_eq box30300_0_gram32_run box30300_0_gram32_left_eq box30300_0_gram32_right_eq box30300_0_gram33_checked box30300_0_gram34_checked

def box30300_0_gram30 : Tree 12 := .split 13 0xa195a941a195a6b1a94193b8a195b361a941a195b19496549154 5 6 (93275212752099) box30300_0_gram31 box30300_0_gram32
private theorem box30300_0_gram30_checked : box30300_0_gram30.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram26_right = true :=
  Tree.checkToFrom_split_eq box30300_0_gram30_run box30300_0_gram30_left_eq box30300_0_gram30_right_eq box30300_0_gram31_checked box30300_0_gram32_checked

def box30300_0_gram26 : Tree 12 := .split 3 0x3120b4652165 4 5 (96974383498957) box30300_0_gram27 box30300_0_gram30
private theorem box30300_0_gram26_checked : box30300_0_gram26.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram22_right = true :=
  Tree.checkToFrom_split_eq box30300_0_gram26_run box30300_0_gram26_left_eq box30300_0_gram26_right_eq box30300_0_gram27_checked box30300_0_gram30_checked

def box30300_0_gram22 : Tree 12 := .split 10 0xa195a954a941a195a941a195a941a195a9419154 5 6 (81894450655215) box30300_0_gram23 box30300_0_gram26
private theorem box30300_0_gram22_checked : box30300_0_gram22.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram16_right = true :=
  Tree.checkToFrom_split_eq box30300_0_gram22_run box30300_0_gram22_left_eq box30300_0_gram22_right_eq box30300_0_gram23_checked box30300_0_gram26_checked

def box30300_0_gram16 : Tree 12 := .split 1 0xb194 4 5 (85065168438236) box30300_0_gram17 box30300_0_gram22
private theorem box30300_0_gram16_checked : box30300_0_gram16.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram6_right = true :=
  Tree.checkToFrom_split_eq box30300_0_gram16_run box30300_0_gram16_left_eq box30300_0_gram16_right_eq box30300_0_gram17_checked box30300_0_gram22_checked

def box30300_0_gram6 : Tree 12 := .split 2 0x21949154 5 6 (59132926461447) box30300_0_gram7 box30300_0_gram16
private theorem box30300_0_gram6_checked : box30300_0_gram6.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box30300_0_gram6_run box30300_0_gram6_left_eq box30300_0_gram6_right_eq box30300_0_gram7_checked box30300_0_gram16_checked

def box30300_0_gram2 : Tree 12 := .split 0 0x0 4 5 (61246738316794) box30300_0_gram3 box30300_0_gram6
theorem box30300_0_gram2_checked : box30300_0_gram2.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box30300_0_gram2_run box30300_0_gram2_left_eq box30300_0_gram2_right_eq box30300_0_gram3_checked box30300_0_gram6_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
