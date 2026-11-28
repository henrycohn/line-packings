module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

/-! # Gram checks for row 27686 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_6_gram356_run : box27686_6_gram306_right.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram306_right :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram306_right

private def box27686_6_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram306_right 0 0 3 7 (60163015743189) false).map Grid.toRows)
private def box27686_6_gram356_left : Option (Grid 12) := box27686_6_gram356_leftRows.map Grid.ofRows
private theorem box27686_6_gram356_left_eq : splitChild? row27686Orientation.signs box27686_6_gram306_right 0 0 3 7 (60163015743189) false = box27686_6_gram356_left := by decide +kernel

private def box27686_6_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram306_right 0 0 3 7 (60163015743189) true).map Grid.toRows)
private def box27686_6_gram356_right : Option (Grid 12) := box27686_6_gram356_rightRows.map Grid.ofRows
private theorem box27686_6_gram356_right_eq : splitChild? row27686Orientation.signs box27686_6_gram306_right 0 0 3 7 (60163015743189) true = box27686_6_gram356_right := by decide +kernel

private theorem box27686_6_gram357_run : box27686_6_gram356_left.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram356_left :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram356_left

private def box27686_6_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram356_left 0 0 1 10 (158017747898744) false).map Grid.toRows)
private def box27686_6_gram357_left : Option (Grid 12) := box27686_6_gram357_leftRows.map Grid.ofRows
private theorem box27686_6_gram357_left_eq : splitChild? row27686Orientation.signs box27686_6_gram356_left 0 0 1 10 (158017747898744) false = box27686_6_gram357_left := by decide +kernel

private def box27686_6_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram356_left 0 0 1 10 (158017747898744) true).map Grid.toRows)
private def box27686_6_gram357_right : Option (Grid 12) := box27686_6_gram357_rightRows.map Grid.ofRows
private theorem box27686_6_gram357_right_eq : splitChild? row27686Orientation.signs box27686_6_gram356_left 0 0 1 10 (158017747898744) true = box27686_6_gram357_right := by decide +kernel

private theorem box27686_6_gram358_run : box27686_6_gram357_left.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram357_left :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram357_left

private def box27686_6_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram357_left 0 0 1 7 (-156819686716958) false).map Grid.toRows)
private def box27686_6_gram358_left : Option (Grid 12) := box27686_6_gram358_leftRows.map Grid.ofRows
private theorem box27686_6_gram358_left_eq : splitChild? row27686Orientation.signs box27686_6_gram357_left 0 0 1 7 (-156819686716958) false = box27686_6_gram358_left := by decide +kernel

private def box27686_6_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram357_left 0 0 1 7 (-156819686716958) true).map Grid.toRows)
private def box27686_6_gram358_right : Option (Grid 12) := box27686_6_gram358_rightRows.map Grid.ofRows
private theorem box27686_6_gram358_right_eq : splitChild? row27686Orientation.signs box27686_6_gram357_left 0 0 1 7 (-156819686716958) true = box27686_6_gram358_right := by decide +kernel

private def box27686_6_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram358_left.bind (run row27686Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27686_6_gram359_run0 : Option (Grid 12) := box27686_6_gram359_run0Rows.map Grid.ofRows
private theorem box27686_6_gram359_run0_eq : (box27686_6_gram358_left.bind (run row27686Orientation.signs 2 0x31203271)) = box27686_6_gram359_run0 := by decide +kernel

private theorem box27686_6_gram359_run : box27686_6_gram358_left.bind (run row27686Orientation.signs 2 0x31203271) = box27686_6_gram359_run0 :=
  box27686_6_gram359_run0_eq

def box27686_6_gram359 : Tree 12 := .close 2 0x31203271
private theorem box27686_6_gram359_checked : box27686_6_gram359.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram358_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram359_run (by decide +kernel)

private def box27686_6_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram358_right.bind (run row27686Orientation.signs 2 0xa941a471))).map Grid.toRows)
private def box27686_6_gram360_run0 : Option (Grid 12) := box27686_6_gram360_run0Rows.map Grid.ofRows
private theorem box27686_6_gram360_run0_eq : (box27686_6_gram358_right.bind (run row27686Orientation.signs 2 0xa941a471)) = box27686_6_gram360_run0 := by decide +kernel

private theorem box27686_6_gram360_run : box27686_6_gram358_right.bind (run row27686Orientation.signs 2 0xa941a471) = box27686_6_gram360_run0 :=
  box27686_6_gram360_run0_eq

private def box27686_6_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram360_run0 0 0 3 7 (36010033564924) false).map Grid.toRows)
private def box27686_6_gram360_left : Option (Grid 12) := box27686_6_gram360_leftRows.map Grid.ofRows
private theorem box27686_6_gram360_left_eq : splitChild? row27686Orientation.signs box27686_6_gram360_run0 0 0 3 7 (36010033564924) false = box27686_6_gram360_left := by decide +kernel

private def box27686_6_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram360_run0 0 0 3 7 (36010033564924) true).map Grid.toRows)
private def box27686_6_gram360_right : Option (Grid 12) := box27686_6_gram360_rightRows.map Grid.ofRows
private theorem box27686_6_gram360_right_eq : splitChild? row27686Orientation.signs box27686_6_gram360_run0 0 0 3 7 (36010033564924) true = box27686_6_gram360_right := by decide +kernel

private def box27686_6_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram360_left.bind (run row27686Orientation.signs 2 0x91737031))).map Grid.toRows)
private def box27686_6_gram361_run0 : Option (Grid 12) := box27686_6_gram361_run0Rows.map Grid.ofRows
private theorem box27686_6_gram361_run0_eq : (box27686_6_gram360_left.bind (run row27686Orientation.signs 2 0x91737031)) = box27686_6_gram361_run0 := by decide +kernel

private theorem box27686_6_gram361_run : box27686_6_gram360_left.bind (run row27686Orientation.signs 2 0x91737031) = box27686_6_gram361_run0 :=
  box27686_6_gram361_run0_eq

private def box27686_6_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram361_run0 0 0 1 10 (134486167441727) false).map Grid.toRows)
private def box27686_6_gram361_left : Option (Grid 12) := box27686_6_gram361_leftRows.map Grid.ofRows
private theorem box27686_6_gram361_left_eq : splitChild? row27686Orientation.signs box27686_6_gram361_run0 0 0 1 10 (134486167441727) false = box27686_6_gram361_left := by decide +kernel

private def box27686_6_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram361_run0 0 0 1 10 (134486167441727) true).map Grid.toRows)
private def box27686_6_gram361_right : Option (Grid 12) := box27686_6_gram361_rightRows.map Grid.ofRows
private theorem box27686_6_gram361_right_eq : splitChild? row27686Orientation.signs box27686_6_gram361_run0 0 0 1 10 (134486167441727) true = box27686_6_gram361_right := by decide +kernel

private def box27686_6_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram361_left.bind (run row27686Orientation.signs 3 0x437575a154a1))).map Grid.toRows)
private def box27686_6_gram362_run0 : Option (Grid 12) := box27686_6_gram362_run0Rows.map Grid.ofRows
private theorem box27686_6_gram362_run0_eq : (box27686_6_gram361_left.bind (run row27686Orientation.signs 3 0x437575a154a1)) = box27686_6_gram362_run0 := by decide +kernel

private theorem box27686_6_gram362_run : box27686_6_gram361_left.bind (run row27686Orientation.signs 3 0x437575a154a1) = box27686_6_gram362_run0 :=
  box27686_6_gram362_run0_eq

private def box27686_6_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram362_run0 0 0 1 7 (-133887136850834) false).map Grid.toRows)
private def box27686_6_gram362_left : Option (Grid 12) := box27686_6_gram362_leftRows.map Grid.ofRows
private theorem box27686_6_gram362_left_eq : splitChild? row27686Orientation.signs box27686_6_gram362_run0 0 0 1 7 (-133887136850834) false = box27686_6_gram362_left := by decide +kernel

private def box27686_6_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram362_run0 0 0 1 7 (-133887136850834) true).map Grid.toRows)
private def box27686_6_gram362_right : Option (Grid 12) := box27686_6_gram362_rightRows.map Grid.ofRows
private theorem box27686_6_gram362_right_eq : splitChild? row27686Orientation.signs box27686_6_gram362_run0 0 0 1 7 (-133887136850834) true = box27686_6_gram362_right := by decide +kernel

private def box27686_6_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram362_left.bind (run row27686Orientation.signs 32 0xa983a341a490a940984080a984a7a09787a387938493a98390738073a341a4909870a940974080a987a3a983a07390738073a3414031a4909870a370a940974087a380a3a983a07390734351a051a34140319740a375507375a1a4715471437175317031))).map Grid.toRows)
private def box27686_6_gram363_run0 : Option (Grid 12) := box27686_6_gram363_run0Rows.map Grid.ofRows
private theorem box27686_6_gram363_run0_eq : (box27686_6_gram362_left.bind (run row27686Orientation.signs 32 0xa983a341a490a940984080a984a7a09787a387938493a98390738073a341a4909870a940974080a987a3a983a07390738073a3414031a4909870a370a940974087a380a3a983a07390734351a051a34140319740a375507375a1a4715471437175317031)) = box27686_6_gram363_run0 := by decide +kernel

private def box27686_6_gram363_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram363_run0.bind (run row27686Orientation.signs 18 0xa983a341a490a940984080a984a7a09787a387938493a98390738073a341a4909870a940))).map Grid.toRows)
private def box27686_6_gram363_run32 : Option (Grid 12) := box27686_6_gram363_run32Rows.map Grid.ofRows
private theorem box27686_6_gram363_run32_eq : (box27686_6_gram363_run0.bind (run row27686Orientation.signs 18 0xa983a341a490a940984080a984a7a09787a387938493a98390738073a341a4909870a940)) = box27686_6_gram363_run32 := by decide +kernel

private theorem box27686_6_gram363_run : box27686_6_gram362_left.bind (run row27686Orientation.signs 50 0xa983a341a490a940984080a984a7a09787a387938493a98390738073a341a4909870a940974080a987a3a983a07390738073a3414031a4909870a370a940974087a380a3a983a07390734351a051a34140319740a375507375a1a4715471437175317031) = box27686_6_gram363_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0xa983a341a490a940984080a984a7a09787a387938493a98390738073a341a4909870a940974080a987a3a983a07390738073a3414031a4909870a370a940974087a380a3a983a07390734351a051a34140319740a375507375a1a4715471437175317031 box27686_6_gram363_run0_eq (box27686_6_gram363_run32_eq)

def box27686_6_gram363 : Tree 12 := .close 50 0xa983a341a490a940984080a984a7a09787a387938493a98390738073a341a4909870a940974080a987a3a983a07390738073a3414031a4909870a370a940974087a380a3a983a07390734351a051a34140319740a375507375a1a4715471437175317031
private theorem box27686_6_gram363_checked : box27686_6_gram363.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram362_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram363_run (by decide +kernel)

private def box27686_6_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram362_right.bind (run row27686Orientation.signs 10 0x974087a3a051a34140315073a471437197417031))).map Grid.toRows)
private def box27686_6_gram364_run0 : Option (Grid 12) := box27686_6_gram364_run0Rows.map Grid.ofRows
private theorem box27686_6_gram364_run0_eq : (box27686_6_gram362_right.bind (run row27686Orientation.signs 10 0x974087a3a051a34140315073a471437197417031)) = box27686_6_gram364_run0 := by decide +kernel

private theorem box27686_6_gram364_run : box27686_6_gram362_right.bind (run row27686Orientation.signs 10 0x974087a3a051a34140315073a471437197417031) = box27686_6_gram364_run0 :=
  box27686_6_gram364_run0_eq

private def box27686_6_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram364_run0 0 0 3 7 (23933542475792) false).map Grid.toRows)
private def box27686_6_gram364_left : Option (Grid 12) := box27686_6_gram364_leftRows.map Grid.ofRows
private theorem box27686_6_gram364_left_eq : splitChild? row27686Orientation.signs box27686_6_gram364_run0 0 0 3 7 (23933542475792) false = box27686_6_gram364_left := by decide +kernel

private def box27686_6_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram364_run0 0 0 3 7 (23933542475792) true).map Grid.toRows)
private def box27686_6_gram364_right : Option (Grid 12) := box27686_6_gram364_rightRows.map Grid.ofRows
private theorem box27686_6_gram364_right_eq : splitChild? row27686Orientation.signs box27686_6_gram364_run0 0 0 3 7 (23933542475792) true = box27686_6_gram364_right := by decide +kernel

private def box27686_6_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram364_left.bind (run row27686Orientation.signs 32 0xa09790a4a094a9839873a341a490984080a984a787a387938493a9839871a341a490a940974087a3a9839173a07390739871a341a490a9409740a98391739073807398714031974087a39173a073a37143717031))).map Grid.toRows)
private def box27686_6_gram365_run0 : Option (Grid 12) := box27686_6_gram365_run0Rows.map Grid.ofRows
private theorem box27686_6_gram365_run0_eq : (box27686_6_gram364_left.bind (run row27686Orientation.signs 32 0xa09790a4a094a9839873a341a490984080a984a787a387938493a9839871a341a490a940974087a3a9839173a07390739871a341a490a9409740a98391739073807398714031974087a39173a073a37143717031)) = box27686_6_gram365_run0 := by decide +kernel

private def box27686_6_gram365_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram365_run0.bind (run row27686Orientation.signs 10 0xa09790a4a094a9839873a341a490984080a984a7))).map Grid.toRows)
private def box27686_6_gram365_run32 : Option (Grid 12) := box27686_6_gram365_run32Rows.map Grid.ofRows
private theorem box27686_6_gram365_run32_eq : (box27686_6_gram365_run0.bind (run row27686Orientation.signs 10 0xa09790a4a094a9839873a341a490984080a984a7)) = box27686_6_gram365_run32 := by decide +kernel

private theorem box27686_6_gram365_run : box27686_6_gram364_left.bind (run row27686Orientation.signs 42 0xa09790a4a094a9839873a341a490984080a984a787a387938493a9839871a341a490a940974087a3a9839173a07390739871a341a490a9409740a98391739073807398714031974087a39173a073a37143717031) = box27686_6_gram365_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0xa09790a4a094a9839873a341a490984080a984a787a387938493a9839871a341a490a940974087a3a9839173a07390739871a341a490a9409740a98391739073807398714031974087a39173a073a37143717031 box27686_6_gram365_run0_eq (box27686_6_gram365_run32_eq)

def box27686_6_gram365 : Tree 12 := .close 42 0xa09790a4a094a9839873a341a490984080a984a787a387938493a9839871a341a490a940974087a3a9839173a07390739871a341a490a9409740a98391739073807398714031974087a39173a073a37143717031
private theorem box27686_6_gram365_checked : box27686_6_gram365.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram364_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram365_run (by decide +kernel)

private def box27686_6_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram364_right.bind (run row27686Orientation.signs 20 0xa094a983a073a341a4909870a940974087a3a983a0739073a34140319870974087a3807343717031))).map Grid.toRows)
private def box27686_6_gram366_run0 : Option (Grid 12) := box27686_6_gram366_run0Rows.map Grid.ofRows
private theorem box27686_6_gram366_run0_eq : (box27686_6_gram364_right.bind (run row27686Orientation.signs 20 0xa094a983a073a341a4909870a940974087a3a983a0739073a34140319870974087a3807343717031)) = box27686_6_gram366_run0 := by decide +kernel

private theorem box27686_6_gram366_run : box27686_6_gram364_right.bind (run row27686Orientation.signs 20 0xa094a983a073a341a4909870a940974087a3a983a0739073a34140319870974087a3807343717031) = box27686_6_gram366_run0 :=
  box27686_6_gram366_run0_eq

def box27686_6_gram366 : Tree 12 := .close 20 0xa094a983a073a341a4909870a940974087a3a983a0739073a34140319870974087a3807343717031
private theorem box27686_6_gram366_checked : box27686_6_gram366.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram364_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram366_run (by decide +kernel)

def box27686_6_gram364 : Tree 12 := .split 10 0x974087a3a051a34140315073a471437197417031 3 7 (23933542475792) box27686_6_gram365 box27686_6_gram366
private theorem box27686_6_gram364_checked : box27686_6_gram364.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram362_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram364_run box27686_6_gram364_left_eq box27686_6_gram364_right_eq box27686_6_gram365_checked box27686_6_gram366_checked

def box27686_6_gram362 : Tree 12 := .split 3 0x437575a154a1 1 7 (-133887136850834) box27686_6_gram363 box27686_6_gram364
private theorem box27686_6_gram362_checked : box27686_6_gram362.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram361_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram362_run box27686_6_gram362_left_eq box27686_6_gram362_right_eq box27686_6_gram363_checked box27686_6_gram364_checked

private def box27686_6_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram361_right.bind (run row27686Orientation.signs 5 0xa0514375507375a154a1))).map Grid.toRows)
private def box27686_6_gram367_run0 : Option (Grid 12) := box27686_6_gram367_run0Rows.map Grid.ofRows
private theorem box27686_6_gram367_run0_eq : (box27686_6_gram361_right.bind (run row27686Orientation.signs 5 0xa0514375507375a154a1)) = box27686_6_gram367_run0 := by decide +kernel

private theorem box27686_6_gram367_run : box27686_6_gram361_right.bind (run row27686Orientation.signs 5 0xa0514375507375a154a1) = box27686_6_gram367_run0 :=
  box27686_6_gram367_run0_eq

private def box27686_6_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram367_run0 0 0 1 7 (-133887136850834) false).map Grid.toRows)
private def box27686_6_gram367_left : Option (Grid 12) := box27686_6_gram367_leftRows.map Grid.ofRows
private theorem box27686_6_gram367_left_eq : splitChild? row27686Orientation.signs box27686_6_gram367_run0 0 0 1 7 (-133887136850834) false = box27686_6_gram367_left := by decide +kernel

private def box27686_6_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram367_run0 0 0 1 7 (-133887136850834) true).map Grid.toRows)
private def box27686_6_gram367_right : Option (Grid 12) := box27686_6_gram367_rightRows.map Grid.ofRows
private theorem box27686_6_gram367_right_eq : splitChild? row27686Orientation.signs box27686_6_gram367_run0 0 0 1 7 (-133887136850834) true = box27686_6_gram367_right := by decide +kernel

private def box27686_6_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram367_left.bind (run row27686Orientation.signs 21 0xa983a341a4909870a940a37587a380a3a983a341a04175314031974071a5a375a4715371437175317031))).map Grid.toRows)
private def box27686_6_gram368_run0 : Option (Grid 12) := box27686_6_gram368_run0Rows.map Grid.ofRows
private theorem box27686_6_gram368_run0_eq : (box27686_6_gram367_left.bind (run row27686Orientation.signs 21 0xa983a341a4909870a940a37587a380a3a983a341a04175314031974071a5a375a4715371437175317031)) = box27686_6_gram368_run0 := by decide +kernel

private theorem box27686_6_gram368_run : box27686_6_gram367_left.bind (run row27686Orientation.signs 21 0xa983a341a4909870a940a37587a380a3a983a341a04175314031974071a5a375a4715371437175317031) = box27686_6_gram368_run0 :=
  box27686_6_gram368_run0_eq

def box27686_6_gram368 : Tree 12 := .close 21 0xa983a341a4909870a940a37587a380a3a983a341a04175314031974071a5a375a4715371437175317031
private theorem box27686_6_gram368_checked : box27686_6_gram368.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram367_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram368_run (by decide +kernel)

private def box27686_6_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram367_right.bind (run row27686Orientation.signs 4 0xa34175a1a4719741))).map Grid.toRows)
private def box27686_6_gram369_run0 : Option (Grid 12) := box27686_6_gram369_run0Rows.map Grid.ofRows
private theorem box27686_6_gram369_run0_eq : (box27686_6_gram367_right.bind (run row27686Orientation.signs 4 0xa34175a1a4719741)) = box27686_6_gram369_run0 := by decide +kernel

private theorem box27686_6_gram369_run : box27686_6_gram367_right.bind (run row27686Orientation.signs 4 0xa34175a1a4719741) = box27686_6_gram369_run0 :=
  box27686_6_gram369_run0_eq

private def box27686_6_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram369_run0 0 0 3 7 (23933542475792) false).map Grid.toRows)
private def box27686_6_gram369_left : Option (Grid 12) := box27686_6_gram369_leftRows.map Grid.ofRows
private theorem box27686_6_gram369_left_eq : splitChild? row27686Orientation.signs box27686_6_gram369_run0 0 0 3 7 (23933542475792) false = box27686_6_gram369_left := by decide +kernel

private def box27686_6_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram369_run0 0 0 3 7 (23933542475792) true).map Grid.toRows)
private def box27686_6_gram369_right : Option (Grid 12) := box27686_6_gram369_rightRows.map Grid.ofRows
private theorem box27686_6_gram369_right_eq : splitChild? row27686Orientation.signs box27686_6_gram369_run0 0 0 3 7 (23933542475792) true = box27686_6_gram369_right := by decide +kernel

private def box27686_6_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram369_left.bind (run row27686Orientation.signs 6 0x917397409073974043717031))).map Grid.toRows)
private def box27686_6_gram370_run0 : Option (Grid 12) := box27686_6_gram370_run0Rows.map Grid.ofRows
private theorem box27686_6_gram370_run0_eq : (box27686_6_gram369_left.bind (run row27686Orientation.signs 6 0x917397409073974043717031)) = box27686_6_gram370_run0 := by decide +kernel

private theorem box27686_6_gram370_run : box27686_6_gram369_left.bind (run row27686Orientation.signs 6 0x917397409073974043717031) = box27686_6_gram370_run0 :=
  box27686_6_gram370_run0_eq

private def box27686_6_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram370_run0 0 0 1 10 (146251957670235) false).map Grid.toRows)
private def box27686_6_gram370_left : Option (Grid 12) := box27686_6_gram370_leftRows.map Grid.ofRows
private theorem box27686_6_gram370_left_eq : splitChild? row27686Orientation.signs box27686_6_gram370_run0 0 0 1 10 (146251957670235) false = box27686_6_gram370_left := by decide +kernel

private def box27686_6_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram370_run0 0 0 1 10 (146251957670235) true).map Grid.toRows)
private def box27686_6_gram370_right : Option (Grid 12) := box27686_6_gram370_rightRows.map Grid.ofRows
private theorem box27686_6_gram370_right_eq : splitChild? row27686Orientation.signs box27686_6_gram370_run0 0 0 1 10 (146251957670235) true = box27686_6_gram370_right := by decide +kernel

private def box27686_6_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram370_left.bind (run row27686Orientation.signs 17 0xa094a983a073a34198a0a490a9409810a983a07380739871a34187a3a471a051a341))).map Grid.toRows)
private def box27686_6_gram371_run0 : Option (Grid 12) := box27686_6_gram371_run0Rows.map Grid.ofRows
private theorem box27686_6_gram371_run0_eq : (box27686_6_gram370_left.bind (run row27686Orientation.signs 17 0xa094a983a073a34198a0a490a9409810a983a07380739871a34187a3a471a051a341)) = box27686_6_gram371_run0 := by decide +kernel

private theorem box27686_6_gram371_run : box27686_6_gram370_left.bind (run row27686Orientation.signs 17 0xa094a983a073a34198a0a490a9409810a983a07380739871a34187a3a471a051a341) = box27686_6_gram371_run0 :=
  box27686_6_gram371_run0_eq

def box27686_6_gram371 : Tree 12 := .close 17 0xa094a983a073a34198a0a490a9409810a983a07380739871a34187a3a471a051a341
private theorem box27686_6_gram371_checked : box27686_6_gram371.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram370_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram371_run (by decide +kernel)

private def box27686_6_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram370_right.bind (run row27686Orientation.signs 8 0x984084a7879384938073987187a3a341))).map Grid.toRows)
private def box27686_6_gram372_run0 : Option (Grid 12) := box27686_6_gram372_run0Rows.map Grid.ofRows
private theorem box27686_6_gram372_run0_eq : (box27686_6_gram370_right.bind (run row27686Orientation.signs 8 0x984084a7879384938073987187a3a341)) = box27686_6_gram372_run0 := by decide +kernel

private theorem box27686_6_gram372_run : box27686_6_gram370_right.bind (run row27686Orientation.signs 8 0x984084a7879384938073987187a3a341) = box27686_6_gram372_run0 :=
  box27686_6_gram372_run0_eq

private def box27686_6_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram372_run0 0 0 1 7 (-122420861917772) false).map Grid.toRows)
private def box27686_6_gram372_left : Option (Grid 12) := box27686_6_gram372_leftRows.map Grid.ofRows
private theorem box27686_6_gram372_left_eq : splitChild? row27686Orientation.signs box27686_6_gram372_run0 0 0 1 7 (-122420861917772) false = box27686_6_gram372_left := by decide +kernel

private def box27686_6_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram372_run0 0 0 1 7 (-122420861917772) true).map Grid.toRows)
private def box27686_6_gram372_right : Option (Grid 12) := box27686_6_gram372_rightRows.map Grid.ofRows
private theorem box27686_6_gram372_right_eq : splitChild? row27686Orientation.signs box27686_6_gram372_run0 0 0 1 7 (-122420861917772) true = box27686_6_gram372_right := by decide +kernel

private def box27686_6_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram372_left.bind (run row27686Orientation.signs 11 0xa983a34198a0a490a940a983a073a471a37143717031))).map Grid.toRows)
private def box27686_6_gram373_run0 : Option (Grid 12) := box27686_6_gram373_run0Rows.map Grid.ofRows
private theorem box27686_6_gram373_run0_eq : (box27686_6_gram372_left.bind (run row27686Orientation.signs 11 0xa983a34198a0a490a940a983a073a471a37143717031)) = box27686_6_gram373_run0 := by decide +kernel

private theorem box27686_6_gram373_run : box27686_6_gram372_left.bind (run row27686Orientation.signs 11 0xa983a34198a0a490a940a983a073a471a37143717031) = box27686_6_gram373_run0 :=
  box27686_6_gram373_run0_eq

def box27686_6_gram373 : Tree 12 := .close 11 0xa983a34198a0a490a940a983a073a471a37143717031
private theorem box27686_6_gram373_checked : box27686_6_gram373.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram372_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram373_run (by decide +kernel)

private def box27686_6_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram372_right.bind (run row27686Orientation.signs 9 0xa094a983a341a04140319073a47143717031))).map Grid.toRows)
private def box27686_6_gram374_run0 : Option (Grid 12) := box27686_6_gram374_run0Rows.map Grid.ofRows
private theorem box27686_6_gram374_run0_eq : (box27686_6_gram372_right.bind (run row27686Orientation.signs 9 0xa094a983a341a04140319073a47143717031)) = box27686_6_gram374_run0 := by decide +kernel

private theorem box27686_6_gram374_run : box27686_6_gram372_right.bind (run row27686Orientation.signs 9 0xa094a983a341a04140319073a47143717031) = box27686_6_gram374_run0 :=
  box27686_6_gram374_run0_eq

def box27686_6_gram374 : Tree 12 := .close 9 0xa094a983a341a04140319073a47143717031
private theorem box27686_6_gram374_checked : box27686_6_gram374.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram372_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram374_run (by decide +kernel)

def box27686_6_gram372 : Tree 12 := .split 8 0x984084a7879384938073987187a3a341 1 7 (-122420861917772) box27686_6_gram373 box27686_6_gram374
private theorem box27686_6_gram372_checked : box27686_6_gram372.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram370_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram372_run box27686_6_gram372_left_eq box27686_6_gram372_right_eq box27686_6_gram373_checked box27686_6_gram374_checked

def box27686_6_gram370 : Tree 12 := .split 6 0x917397409073974043717031 1 10 (146251957670235) box27686_6_gram371 box27686_6_gram372
private theorem box27686_6_gram370_checked : box27686_6_gram370.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram369_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram370_run box27686_6_gram370_left_eq box27686_6_gram370_right_eq box27686_6_gram371_checked box27686_6_gram372_checked

private def box27686_6_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram369_right.bind (run row27686Orientation.signs 17 0x984084a7879384939870974087a390738073a3414031974087a35371437175317031))).map Grid.toRows)
private def box27686_6_gram375_run0 : Option (Grid 12) := box27686_6_gram375_run0Rows.map Grid.ofRows
private theorem box27686_6_gram375_run0_eq : (box27686_6_gram369_right.bind (run row27686Orientation.signs 17 0x984084a7879384939870974087a390738073a3414031974087a35371437175317031)) = box27686_6_gram375_run0 := by decide +kernel

private theorem box27686_6_gram375_run : box27686_6_gram369_right.bind (run row27686Orientation.signs 17 0x984084a7879384939870974087a390738073a3414031974087a35371437175317031) = box27686_6_gram375_run0 :=
  box27686_6_gram375_run0_eq

private def box27686_6_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram375_run0 0 0 1 10 (146251957670235) false).map Grid.toRows)
private def box27686_6_gram375_left : Option (Grid 12) := box27686_6_gram375_leftRows.map Grid.ofRows
private theorem box27686_6_gram375_left_eq : splitChild? row27686Orientation.signs box27686_6_gram375_run0 0 0 1 10 (146251957670235) false = box27686_6_gram375_left := by decide +kernel

private def box27686_6_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram375_run0 0 0 1 10 (146251957670235) true).map Grid.toRows)
private def box27686_6_gram375_right : Option (Grid 12) := box27686_6_gram375_rightRows.map Grid.ofRows
private theorem box27686_6_gram375_right_eq : splitChild? row27686Orientation.signs box27686_6_gram375_run0 0 0 1 10 (146251957670235) true = box27686_6_gram375_right := by decide +kernel

private def box27686_6_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram375_left.bind (run row27686Orientation.signs 8 0xa983a341a490a940a983a073a471a341))).map Grid.toRows)
private def box27686_6_gram376_run0 : Option (Grid 12) := box27686_6_gram376_run0Rows.map Grid.ofRows
private theorem box27686_6_gram376_run0_eq : (box27686_6_gram375_left.bind (run row27686Orientation.signs 8 0xa983a341a490a940a983a073a471a341)) = box27686_6_gram376_run0 := by decide +kernel

private theorem box27686_6_gram376_run : box27686_6_gram375_left.bind (run row27686Orientation.signs 8 0xa983a341a490a940a983a073a471a341) = box27686_6_gram376_run0 :=
  box27686_6_gram376_run0_eq

def box27686_6_gram376 : Tree 12 := .close 8 0xa983a341a490a940a983a073a471a341
private theorem box27686_6_gram376_checked : box27686_6_gram376.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram375_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram376_run (by decide +kernel)

private def box27686_6_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram375_right.bind (run row27686Orientation.signs 25 0xa09490a3a9839873a3414031a490a940437587a38793a983a07390735371a3414031a375437570a375a154a1a471a051a341))).map Grid.toRows)
private def box27686_6_gram377_run0 : Option (Grid 12) := box27686_6_gram377_run0Rows.map Grid.ofRows
private theorem box27686_6_gram377_run0_eq : (box27686_6_gram375_right.bind (run row27686Orientation.signs 25 0xa09490a3a9839873a3414031a490a940437587a38793a983a07390735371a3414031a375437570a375a154a1a471a051a341)) = box27686_6_gram377_run0 := by decide +kernel

private theorem box27686_6_gram377_run : box27686_6_gram375_right.bind (run row27686Orientation.signs 25 0xa09490a3a9839873a3414031a490a940437587a38793a983a07390735371a3414031a375437570a375a154a1a471a051a341) = box27686_6_gram377_run0 :=
  box27686_6_gram377_run0_eq

def box27686_6_gram377 : Tree 12 := .close 25 0xa09490a3a9839873a3414031a490a940437587a38793a983a07390735371a3414031a375437570a375a154a1a471a051a341
private theorem box27686_6_gram377_checked : box27686_6_gram377.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram375_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram377_run (by decide +kernel)

def box27686_6_gram375 : Tree 12 := .split 17 0x984084a7879384939870974087a390738073a3414031974087a35371437175317031 1 10 (146251957670235) box27686_6_gram376 box27686_6_gram377
private theorem box27686_6_gram375_checked : box27686_6_gram375.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram369_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram375_run box27686_6_gram375_left_eq box27686_6_gram375_right_eq box27686_6_gram376_checked box27686_6_gram377_checked

def box27686_6_gram369 : Tree 12 := .split 4 0xa34175a1a4719741 3 7 (23933542475792) box27686_6_gram370 box27686_6_gram375
private theorem box27686_6_gram369_checked : box27686_6_gram369.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram367_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram369_run box27686_6_gram369_left_eq box27686_6_gram369_right_eq box27686_6_gram370_checked box27686_6_gram375_checked

def box27686_6_gram367 : Tree 12 := .split 5 0xa0514375507375a154a1 1 7 (-133887136850834) box27686_6_gram368 box27686_6_gram369
private theorem box27686_6_gram367_checked : box27686_6_gram367.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram361_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram367_run box27686_6_gram367_left_eq box27686_6_gram367_right_eq box27686_6_gram368_checked box27686_6_gram369_checked

def box27686_6_gram361 : Tree 12 := .split 2 0x91737031 1 10 (134486167441727) box27686_6_gram362 box27686_6_gram367
private theorem box27686_6_gram361_checked : box27686_6_gram361.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram360_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram361_run box27686_6_gram361_left_eq box27686_6_gram361_right_eq box27686_6_gram362_checked box27686_6_gram367_checked

private def box27686_6_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram360_right.bind (run row27686Orientation.signs 3 0x974175317031))).map Grid.toRows)
private def box27686_6_gram378_run0 : Option (Grid 12) := box27686_6_gram378_run0Rows.map Grid.ofRows
private theorem box27686_6_gram378_run0_eq : (box27686_6_gram360_right.bind (run row27686Orientation.signs 3 0x974175317031)) = box27686_6_gram378_run0 := by decide +kernel

private theorem box27686_6_gram378_run : box27686_6_gram360_right.bind (run row27686Orientation.signs 3 0x974175317031) = box27686_6_gram378_run0 :=
  box27686_6_gram378_run0_eq

private def box27686_6_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram378_run0 0 0 1 10 (134486167441727) false).map Grid.toRows)
private def box27686_6_gram378_left : Option (Grid 12) := box27686_6_gram378_leftRows.map Grid.ofRows
private theorem box27686_6_gram378_left_eq : splitChild? row27686Orientation.signs box27686_6_gram378_run0 0 0 1 10 (134486167441727) false = box27686_6_gram378_left := by decide +kernel

private def box27686_6_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram378_run0 0 0 1 10 (134486167441727) true).map Grid.toRows)
private def box27686_6_gram378_right : Option (Grid 12) := box27686_6_gram378_rightRows.map Grid.ofRows
private theorem box27686_6_gram378_right_eq : splitChild? row27686Orientation.signs box27686_6_gram378_run0 0 0 1 10 (134486167441727) true = box27686_6_gram378_right := by decide +kernel

private def box27686_6_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram378_left.bind (run row27686Orientation.signs 5 0x4351a051507375a154a1))).map Grid.toRows)
private def box27686_6_gram379_run0 : Option (Grid 12) := box27686_6_gram379_run0Rows.map Grid.ofRows
private theorem box27686_6_gram379_run0_eq : (box27686_6_gram378_left.bind (run row27686Orientation.signs 5 0x4351a051507375a154a1)) = box27686_6_gram379_run0 := by decide +kernel

private theorem box27686_6_gram379_run : box27686_6_gram378_left.bind (run row27686Orientation.signs 5 0x4351a051507375a154a1) = box27686_6_gram379_run0 :=
  box27686_6_gram379_run0_eq

private def box27686_6_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram379_run0 0 0 1 7 (-133887136850834) false).map Grid.toRows)
private def box27686_6_gram379_left : Option (Grid 12) := box27686_6_gram379_leftRows.map Grid.ofRows
private theorem box27686_6_gram379_left_eq : splitChild? row27686Orientation.signs box27686_6_gram379_run0 0 0 1 7 (-133887136850834) false = box27686_6_gram379_left := by decide +kernel

private def box27686_6_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram379_run0 0 0 1 7 (-133887136850834) true).map Grid.toRows)
private def box27686_6_gram379_right : Option (Grid 12) := box27686_6_gram379_rightRows.map Grid.ofRows
private theorem box27686_6_gram379_right_eq : splitChild? row27686Orientation.signs box27686_6_gram379_run0 0 0 1 7 (-133887136850834) true = box27686_6_gram379_right := by decide +kernel

private def box27686_6_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram379_left.bind (run row27686Orientation.signs 7 0x73212130321021a771a532717531))).map Grid.toRows)
private def box27686_6_gram380_run0 : Option (Grid 12) := box27686_6_gram380_run0Rows.map Grid.ofRows
private theorem box27686_6_gram380_run0_eq : (box27686_6_gram379_left.bind (run row27686Orientation.signs 7 0x73212130321021a771a532717531)) = box27686_6_gram380_run0 := by decide +kernel

private theorem box27686_6_gram380_run : box27686_6_gram379_left.bind (run row27686Orientation.signs 7 0x73212130321021a771a532717531) = box27686_6_gram380_run0 :=
  box27686_6_gram380_run0_eq

def box27686_6_gram380 : Tree 12 := .close 7 0x73212130321021a771a532717531
private theorem box27686_6_gram380_checked : box27686_6_gram380.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram379_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram380_run (by decide +kernel)

private def box27686_6_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram379_right.bind (run row27686Orientation.signs 32 0x98a387a3a983a073a341a49098a3a983a073a341a490a94098a3a983a073a341a490a983a073a341a490a94098a3a983a073a341a490a94098a3a983a073a341a49098a3a983a341a490a94098a3a983a073a341a490a94098a3a9834031a94098a343514031a940a375a0735471537143517051a341403175a154a1a47143717031))).map Grid.toRows)
private def box27686_6_gram381_run0 : Option (Grid 12) := box27686_6_gram381_run0Rows.map Grid.ofRows
private theorem box27686_6_gram381_run0_eq : (box27686_6_gram379_right.bind (run row27686Orientation.signs 32 0x98a387a3a983a073a341a49098a3a983a073a341a490a94098a3a983a073a341a490a983a073a341a490a94098a3a983a073a341a490a94098a3a983a073a341a49098a3a983a341a490a94098a3a983a073a341a490a94098a3a9834031a94098a343514031a940a375a0735471537143517051a341403175a154a1a47143717031)) = box27686_6_gram381_run0 := by decide +kernel

private def box27686_6_gram381_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram381_run0.bind (run row27686Orientation.signs 32 0x98a387a3a983a073a341a49098a3a983a073a341a490a94098a3a983a073a341a490a983a073a341a490a94098a3a983a073a341a490a94098a3a983a073a341a490))).map Grid.toRows)
private def box27686_6_gram381_run32 : Option (Grid 12) := box27686_6_gram381_run32Rows.map Grid.ofRows
private theorem box27686_6_gram381_run32_eq : (box27686_6_gram381_run0.bind (run row27686Orientation.signs 32 0x98a387a3a983a073a341a49098a3a983a073a341a490a94098a3a983a073a341a490a983a073a341a490a94098a3a983a073a341a490a94098a3a983a073a341a490)) = box27686_6_gram381_run32 := by decide +kernel

private def box27686_6_gram381_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram381_run32.bind (run row27686Orientation.signs 1 0x98a3))).map Grid.toRows)
private def box27686_6_gram381_run64 : Option (Grid 12) := box27686_6_gram381_run64Rows.map Grid.ofRows
private theorem box27686_6_gram381_run64_eq : (box27686_6_gram381_run32.bind (run row27686Orientation.signs 1 0x98a3)) = box27686_6_gram381_run64 := by decide +kernel

private theorem box27686_6_gram381_run : box27686_6_gram379_right.bind (run row27686Orientation.signs 65 0x98a387a3a983a073a341a49098a3a983a073a341a490a94098a3a983a073a341a490a983a073a341a490a94098a3a983a073a341a490a94098a3a983a073a341a49098a3a983a341a490a94098a3a983a073a341a490a94098a3a9834031a94098a343514031a940a375a0735471537143517051a341403175a154a1a47143717031) = box27686_6_gram381_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x98a387a3a983a073a341a49098a3a983a073a341a490a94098a3a983a073a341a490a983a073a341a490a94098a3a983a073a341a490a94098a3a983a073a341a49098a3a983a341a490a94098a3a983a073a341a490a94098a3a9834031a94098a343514031a940a375a0735471537143517051a341403175a154a1a47143717031 box27686_6_gram381_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x98a387a3a983a073a341a49098a3a983a073a341a490a94098a3a983a073a341a490a983a073a341a490a94098a3a983a073a341a490a94098a3a983a073a341a490 box27686_6_gram381_run32_eq (box27686_6_gram381_run64_eq))

private def box27686_6_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram381_run64 0 0 3 7 (48086524654056) false).map Grid.toRows)
private def box27686_6_gram381_left : Option (Grid 12) := box27686_6_gram381_leftRows.map Grid.ofRows
private theorem box27686_6_gram381_left_eq : splitChild? row27686Orientation.signs box27686_6_gram381_run64 0 0 3 7 (48086524654056) false = box27686_6_gram381_left := by decide +kernel

private def box27686_6_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram381_run64 0 0 3 7 (48086524654056) true).map Grid.toRows)
private def box27686_6_gram381_right : Option (Grid 12) := box27686_6_gram381_rightRows.map Grid.ofRows
private theorem box27686_6_gram381_right_eq : splitChild? row27686Orientation.signs box27686_6_gram381_run64 0 0 3 7 (48086524654056) true = box27686_6_gram381_right := by decide +kernel

private def box27686_6_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram381_left.bind (run row27686Orientation.signs 17 0xa983a34198a0a4909870a9409740873080a987a3a983a07380734371a3417031a490))).map Grid.toRows)
private def box27686_6_gram382_run0 : Option (Grid 12) := box27686_6_gram382_run0Rows.map Grid.ofRows
private theorem box27686_6_gram382_run0_eq : (box27686_6_gram381_left.bind (run row27686Orientation.signs 17 0xa983a34198a0a4909870a9409740873080a987a3a983a07380734371a3417031a490)) = box27686_6_gram382_run0 := by decide +kernel

private theorem box27686_6_gram382_run : box27686_6_gram381_left.bind (run row27686Orientation.signs 17 0xa983a34198a0a4909870a9409740873080a987a3a983a07380734371a3417031a490) = box27686_6_gram382_run0 :=
  box27686_6_gram382_run0_eq

def box27686_6_gram382 : Tree 12 := .close 17 0xa983a34198a0a4909870a9409740873080a987a3a983a07380734371a3417031a490
private theorem box27686_6_gram382_checked : box27686_6_gram382.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram381_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram382_run (by decide +kernel)

private def box27686_6_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram381_right.bind (run row27686Orientation.signs 9 0xa98398a0a375a9838073a34175317031a490))).map Grid.toRows)
private def box27686_6_gram383_run0 : Option (Grid 12) := box27686_6_gram383_run0Rows.map Grid.ofRows
private theorem box27686_6_gram383_run0_eq : (box27686_6_gram381_right.bind (run row27686Orientation.signs 9 0xa98398a0a375a9838073a34175317031a490)) = box27686_6_gram383_run0 := by decide +kernel

private theorem box27686_6_gram383_run : box27686_6_gram381_right.bind (run row27686Orientation.signs 9 0xa98398a0a375a9838073a34175317031a490) = box27686_6_gram383_run0 :=
  box27686_6_gram383_run0_eq

def box27686_6_gram383 : Tree 12 := .close 9 0xa98398a0a375a9838073a34175317031a490
private theorem box27686_6_gram383_checked : box27686_6_gram383.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram381_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram383_run (by decide +kernel)

def box27686_6_gram381 : Tree 12 := .split 65 0x98a387a3a983a073a341a49098a3a983a073a341a490a94098a3a983a073a341a490a983a073a341a490a94098a3a983a073a341a490a94098a3a983a073a341a49098a3a983a341a490a94098a3a983a073a341a490a94098a3a9834031a94098a343514031a940a375a0735471537143517051a341403175a154a1a47143717031 3 7 (48086524654056) box27686_6_gram382 box27686_6_gram383
private theorem box27686_6_gram381_checked : box27686_6_gram381.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram379_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram381_run box27686_6_gram381_left_eq box27686_6_gram381_right_eq box27686_6_gram382_checked box27686_6_gram383_checked

def box27686_6_gram379 : Tree 12 := .split 5 0x4351a051507375a154a1 1 7 (-133887136850834) box27686_6_gram380 box27686_6_gram381
private theorem box27686_6_gram379_checked : box27686_6_gram379.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram378_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram379_run box27686_6_gram379_left_eq box27686_6_gram379_right_eq box27686_6_gram380_checked box27686_6_gram381_checked

private def box27686_6_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram378_right.bind (run row27686Orientation.signs 3 0xa051507375a1))).map Grid.toRows)
private def box27686_6_gram384_run0 : Option (Grid 12) := box27686_6_gram384_run0Rows.map Grid.ofRows
private theorem box27686_6_gram384_run0_eq : (box27686_6_gram378_right.bind (run row27686Orientation.signs 3 0xa051507375a1)) = box27686_6_gram384_run0 := by decide +kernel

private theorem box27686_6_gram384_run : box27686_6_gram378_right.bind (run row27686Orientation.signs 3 0xa051507375a1) = box27686_6_gram384_run0 :=
  box27686_6_gram384_run0_eq

private def box27686_6_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram384_run0 0 0 1 7 (-133887136850834) false).map Grid.toRows)
private def box27686_6_gram384_left : Option (Grid 12) := box27686_6_gram384_leftRows.map Grid.ofRows
private theorem box27686_6_gram384_left_eq : splitChild? row27686Orientation.signs box27686_6_gram384_run0 0 0 1 7 (-133887136850834) false = box27686_6_gram384_left := by decide +kernel

private def box27686_6_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram384_run0 0 0 1 7 (-133887136850834) true).map Grid.toRows)
private def box27686_6_gram384_right : Option (Grid 12) := box27686_6_gram384_rightRows.map Grid.ofRows
private theorem box27686_6_gram384_right_eq : splitChild? row27686Orientation.signs box27686_6_gram384_run0 0 0 1 7 (-133887136850834) true = box27686_6_gram384_right := by decide +kernel

private def box27686_6_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram384_left.bind (run row27686Orientation.signs 2 0xa7517531))).map Grid.toRows)
private def box27686_6_gram385_run0 : Option (Grid 12) := box27686_6_gram385_run0Rows.map Grid.ofRows
private theorem box27686_6_gram385_run0_eq : (box27686_6_gram384_left.bind (run row27686Orientation.signs 2 0xa7517531)) = box27686_6_gram385_run0 := by decide +kernel

private theorem box27686_6_gram385_run : box27686_6_gram384_left.bind (run row27686Orientation.signs 2 0xa7517531) = box27686_6_gram385_run0 :=
  box27686_6_gram385_run0_eq

def box27686_6_gram385 : Tree 12 := .close 2 0xa7517531
private theorem box27686_6_gram385_checked : box27686_6_gram385.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram384_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram385_run (by decide +kernel)

private def box27686_6_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram384_right.bind (run row27686Orientation.signs 18 0xa983a940984084a7a37587a375a380a38493a073a3414031a375437575a1a47154714371))).map Grid.toRows)
private def box27686_6_gram386_run0 : Option (Grid 12) := box27686_6_gram386_run0Rows.map Grid.ofRows
private theorem box27686_6_gram386_run0_eq : (box27686_6_gram384_right.bind (run row27686Orientation.signs 18 0xa983a940984084a7a37587a375a380a38493a073a3414031a375437575a1a47154714371)) = box27686_6_gram386_run0 := by decide +kernel

private theorem box27686_6_gram386_run : box27686_6_gram384_right.bind (run row27686Orientation.signs 18 0xa983a940984084a7a37587a375a380a38493a073a3414031a375437575a1a47154714371) = box27686_6_gram386_run0 :=
  box27686_6_gram386_run0_eq

def box27686_6_gram386 : Tree 12 := .close 18 0xa983a940984084a7a37587a375a380a38493a073a3414031a375437575a1a47154714371
private theorem box27686_6_gram386_checked : box27686_6_gram386.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram384_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram386_run (by decide +kernel)

def box27686_6_gram384 : Tree 12 := .split 3 0xa051507375a1 1 7 (-133887136850834) box27686_6_gram385 box27686_6_gram386
private theorem box27686_6_gram384_checked : box27686_6_gram384.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram378_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram384_run box27686_6_gram384_left_eq box27686_6_gram384_right_eq box27686_6_gram385_checked box27686_6_gram386_checked

def box27686_6_gram378 : Tree 12 := .split 3 0x974175317031 1 10 (134486167441727) box27686_6_gram379 box27686_6_gram384
private theorem box27686_6_gram378_checked : box27686_6_gram378.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram360_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram378_run box27686_6_gram378_left_eq box27686_6_gram378_right_eq box27686_6_gram379_checked box27686_6_gram384_checked

def box27686_6_gram360 : Tree 12 := .split 2 0xa941a471 3 7 (36010033564924) box27686_6_gram361 box27686_6_gram378
private theorem box27686_6_gram360_checked : box27686_6_gram360.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram358_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram360_run box27686_6_gram360_left_eq box27686_6_gram360_right_eq box27686_6_gram361_checked box27686_6_gram378_checked

def box27686_6_gram358 : Tree 12 := .split 0 0x0 1 7 (-156819686716958) box27686_6_gram359 box27686_6_gram360
private theorem box27686_6_gram358_checked : box27686_6_gram358.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram357_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram358_run box27686_6_gram358_left_eq box27686_6_gram358_right_eq box27686_6_gram359_checked box27686_6_gram360_checked

private def box27686_6_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram357_right.bind (run row27686Orientation.signs 3 0x75a39173a351))).map Grid.toRows)
private def box27686_6_gram387_run0 : Option (Grid 12) := box27686_6_gram387_run0Rows.map Grid.ofRows
private theorem box27686_6_gram387_run0_eq : (box27686_6_gram357_right.bind (run row27686Orientation.signs 3 0x75a39173a351)) = box27686_6_gram387_run0 := by decide +kernel

private theorem box27686_6_gram387_run : box27686_6_gram357_right.bind (run row27686Orientation.signs 3 0x75a39173a351) = box27686_6_gram387_run0 :=
  box27686_6_gram387_run0_eq

private def box27686_6_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram387_run0 0 0 1 7 (-140844532949222) false).map Grid.toRows)
private def box27686_6_gram387_left : Option (Grid 12) := box27686_6_gram387_leftRows.map Grid.ofRows
private theorem box27686_6_gram387_left_eq : splitChild? row27686Orientation.signs box27686_6_gram387_run0 0 0 1 7 (-140844532949222) false = box27686_6_gram387_left := by decide +kernel

private def box27686_6_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram387_run0 0 0 1 7 (-140844532949222) true).map Grid.toRows)
private def box27686_6_gram387_right : Option (Grid 12) := box27686_6_gram387_rightRows.map Grid.ofRows
private theorem box27686_6_gram387_right_eq : splitChild? row27686Orientation.signs box27686_6_gram387_run0 0 0 1 7 (-140844532949222) true = box27686_6_gram387_right := by decide +kernel

private def box27686_6_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram387_left.bind (run row27686Orientation.signs 1 0x7531))).map Grid.toRows)
private def box27686_6_gram388_run0 : Option (Grid 12) := box27686_6_gram388_run0Rows.map Grid.ofRows
private theorem box27686_6_gram388_run0_eq : (box27686_6_gram387_left.bind (run row27686Orientation.signs 1 0x7531)) = box27686_6_gram388_run0 := by decide +kernel

private theorem box27686_6_gram388_run : box27686_6_gram387_left.bind (run row27686Orientation.signs 1 0x7531) = box27686_6_gram388_run0 :=
  box27686_6_gram388_run0_eq

def box27686_6_gram388 : Tree 12 := .close 1 0x7531
private theorem box27686_6_gram388_checked : box27686_6_gram388.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram387_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram388_run (by decide +kernel)

private def box27686_6_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram387_right.bind (run row27686Orientation.signs 7 0xa97495745073a471547197417031))).map Grid.toRows)
private def box27686_6_gram389_run0 : Option (Grid 12) := box27686_6_gram389_run0Rows.map Grid.ofRows
private theorem box27686_6_gram389_run0_eq : (box27686_6_gram387_right.bind (run row27686Orientation.signs 7 0xa97495745073a471547197417031)) = box27686_6_gram389_run0 := by decide +kernel

private theorem box27686_6_gram389_run : box27686_6_gram387_right.bind (run row27686Orientation.signs 7 0xa97495745073a471547197417031) = box27686_6_gram389_run0 :=
  box27686_6_gram389_run0_eq

private def box27686_6_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram389_run0 0 0 1 10 (181549328355761) false).map Grid.toRows)
private def box27686_6_gram389_left : Option (Grid 12) := box27686_6_gram389_leftRows.map Grid.ofRows
private theorem box27686_6_gram389_left_eq : splitChild? row27686Orientation.signs box27686_6_gram389_run0 0 0 1 10 (181549328355761) false = box27686_6_gram389_left := by decide +kernel

private def box27686_6_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram389_run0 0 0 1 10 (181549328355761) true).map Grid.toRows)
private def box27686_6_gram389_right : Option (Grid 12) := box27686_6_gram389_rightRows.map Grid.ofRows
private theorem box27686_6_gram389_right_eq : splitChild? row27686Orientation.signs box27686_6_gram389_run0 0 0 1 10 (181549328355761) true = box27686_6_gram389_right := by decide +kernel

private def box27686_6_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram389_left.bind (run row27686Orientation.signs 10 0x537175a3a3517351a051537175a3a351a4715371))).map Grid.toRows)
private def box27686_6_gram390_run0 : Option (Grid 12) := box27686_6_gram390_run0Rows.map Grid.ofRows
private theorem box27686_6_gram390_run0_eq : (box27686_6_gram389_left.bind (run row27686Orientation.signs 10 0x537175a3a3517351a051537175a3a351a4715371)) = box27686_6_gram390_run0 := by decide +kernel

private theorem box27686_6_gram390_run : box27686_6_gram389_left.bind (run row27686Orientation.signs 10 0x537175a3a3517351a051537175a3a351a4715371) = box27686_6_gram390_run0 :=
  box27686_6_gram390_run0_eq

private def box27686_6_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram390_run0 0 0 3 7 (29252630928809) false).map Grid.toRows)
private def box27686_6_gram390_left : Option (Grid 12) := box27686_6_gram390_leftRows.map Grid.ofRows
private theorem box27686_6_gram390_left_eq : splitChild? row27686Orientation.signs box27686_6_gram390_run0 0 0 3 7 (29252630928809) false = box27686_6_gram390_left := by decide +kernel

private def box27686_6_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram390_run0 0 0 3 7 (29252630928809) true).map Grid.toRows)
private def box27686_6_gram390_right : Option (Grid 12) := box27686_6_gram390_rightRows.map Grid.ofRows
private theorem box27686_6_gram390_right_eq : splitChild? row27686Orientation.signs box27686_6_gram390_run0 0 0 3 7 (29252630928809) true = box27686_6_gram390_right := by decide +kernel

private def box27686_6_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram390_left.bind (run row27686Orientation.signs 21 0x84a78793984084a7879384939840974070a384938073403184a7437598a387a375a35471a3517031a940))).map Grid.toRows)
private def box27686_6_gram391_run0 : Option (Grid 12) := box27686_6_gram391_run0Rows.map Grid.ofRows
private theorem box27686_6_gram391_run0_eq : (box27686_6_gram390_left.bind (run row27686Orientation.signs 21 0x84a78793984084a7879384939840974070a384938073403184a7437598a387a375a35471a3517031a940)) = box27686_6_gram391_run0 := by decide +kernel

private theorem box27686_6_gram391_run : box27686_6_gram390_left.bind (run row27686Orientation.signs 21 0x84a78793984084a7879384939840974070a384938073403184a7437598a387a375a35471a3517031a940) = box27686_6_gram391_run0 :=
  box27686_6_gram391_run0_eq

private def box27686_6_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram391_run0 0 0 1 7 (-125899559966966) false).map Grid.toRows)
private def box27686_6_gram391_left : Option (Grid 12) := box27686_6_gram391_leftRows.map Grid.ofRows
private theorem box27686_6_gram391_left_eq : splitChild? row27686Orientation.signs box27686_6_gram391_run0 0 0 1 7 (-125899559966966) false = box27686_6_gram391_left := by decide +kernel

private def box27686_6_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram391_run0 0 0 1 7 (-125899559966966) true).map Grid.toRows)
private def box27686_6_gram391_right : Option (Grid 12) := box27686_6_gram391_rightRows.map Grid.ofRows
private theorem box27686_6_gram391_right_eq : splitChild? row27686Orientation.signs box27686_6_gram391_run0 0 0 1 7 (-125899559966966) true = box27686_6_gram391_right := by decide +kernel

private def box27686_6_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram391_left.bind (run row27686Orientation.signs 4 0xa031a37553717531))).map Grid.toRows)
private def box27686_6_gram392_run0 : Option (Grid 12) := box27686_6_gram392_run0Rows.map Grid.ofRows
private theorem box27686_6_gram392_run0_eq : (box27686_6_gram391_left.bind (run row27686Orientation.signs 4 0xa031a37553717531)) = box27686_6_gram392_run0 := by decide +kernel

private theorem box27686_6_gram392_run : box27686_6_gram391_left.bind (run row27686Orientation.signs 4 0xa031a37553717531) = box27686_6_gram392_run0 :=
  box27686_6_gram392_run0_eq

def box27686_6_gram392 : Tree 12 := .close 4 0xa031a37553717531
private theorem box27686_6_gram392_checked : box27686_6_gram392.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram391_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram392_run (by decide +kernel)

private def box27686_6_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram391_right.bind (run row27686Orientation.signs 32 0xb39887a3a273a35132a0a2735371a35132a075a3a2735371a35132a075a3a2735371a35132a075a3a2735371a35175a38793987391739073537132a0974087a375a3a2739073a35132a09740a2739073537132a0974075a3a273a341403132709840a4718471537143717031))).map Grid.toRows)
private def box27686_6_gram393_run0 : Option (Grid 12) := box27686_6_gram393_run0Rows.map Grid.ofRows
private theorem box27686_6_gram393_run0_eq : (box27686_6_gram391_right.bind (run row27686Orientation.signs 32 0xb39887a3a273a35132a0a2735371a35132a075a3a2735371a35132a075a3a2735371a35132a075a3a2735371a35175a38793987391739073537132a0974087a375a3a2739073a35132a09740a2739073537132a0974075a3a273a341403132709840a4718471537143717031)) = box27686_6_gram393_run0 := by decide +kernel

private def box27686_6_gram393_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram393_run0.bind (run row27686Orientation.signs 22 0xb39887a3a273a35132a0a2735371a35132a075a3a2735371a35132a075a3a2735371a35132a075a3a2735371))).map Grid.toRows)
private def box27686_6_gram393_run32 : Option (Grid 12) := box27686_6_gram393_run32Rows.map Grid.ofRows
private theorem box27686_6_gram393_run32_eq : (box27686_6_gram393_run0.bind (run row27686Orientation.signs 22 0xb39887a3a273a35132a0a2735371a35132a075a3a2735371a35132a075a3a2735371a35132a075a3a2735371)) = box27686_6_gram393_run32 := by decide +kernel

private theorem box27686_6_gram393_run : box27686_6_gram391_right.bind (run row27686Orientation.signs 54 0xb39887a3a273a35132a0a2735371a35132a075a3a2735371a35132a075a3a2735371a35132a075a3a2735371a35175a38793987391739073537132a0974087a375a3a2739073a35132a09740a2739073537132a0974075a3a273a341403132709840a4718471537143717031) = box27686_6_gram393_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0xb39887a3a273a35132a0a2735371a35132a075a3a2735371a35132a075a3a2735371a35132a075a3a2735371a35175a38793987391739073537132a0974087a375a3a2739073a35132a09740a2739073537132a0974075a3a273a341403132709840a4718471537143717031 box27686_6_gram393_run0_eq (box27686_6_gram393_run32_eq)

private def box27686_6_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram393_run32 0 0 1 10 (169783538127252) false).map Grid.toRows)
private def box27686_6_gram393_left : Option (Grid 12) := box27686_6_gram393_leftRows.map Grid.ofRows
private theorem box27686_6_gram393_left_eq : splitChild? row27686Orientation.signs box27686_6_gram393_run32 0 0 1 10 (169783538127252) false = box27686_6_gram393_left := by decide +kernel

private def box27686_6_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram393_run32 0 0 1 10 (169783538127252) true).map Grid.toRows)
private def box27686_6_gram393_right : Option (Grid 12) := box27686_6_gram393_rightRows.map Grid.ofRows
private theorem box27686_6_gram393_right_eq : splitChild? row27686Orientation.signs box27686_6_gram393_run32 0 0 1 10 (169783538127252) true = box27686_6_gram393_right := by decide +kernel

private def box27686_6_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram393_left.bind (run row27686Orientation.signs 32 0x40a9a9b898b696a5ba65b573957396715371a6218621a940b7a861a5b783a2738273217376a2ba32a62132a0b39861a5a675b26575a39873b573a273527321735371a62132a0b7a8b39861a5a67587a375a3a983b7839873a27321735371a34132a0b39887a375a39873a273a471a051a341503132a0))).map Grid.toRows)
private def box27686_6_gram394_run0 : Option (Grid 12) := box27686_6_gram394_run0Rows.map Grid.ofRows
private theorem box27686_6_gram394_run0_eq : (box27686_6_gram393_left.bind (run row27686Orientation.signs 32 0x40a9a9b898b696a5ba65b573957396715371a6218621a940b7a861a5b783a2738273217376a2ba32a62132a0b39861a5a675b26575a39873b573a273527321735371a62132a0b7a8b39861a5a67587a375a3a983b7839873a27321735371a34132a0b39887a375a39873a273a471a051a341503132a0)) = box27686_6_gram394_run0 := by decide +kernel

private def box27686_6_gram394_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram394_run0.bind (run row27686Orientation.signs 27 0x40a9a9b898b696a5ba65b573957396715371a6218621a940b7a861a5b783a2738273217376a2ba32a62132a0b39861a5a675b26575a3))).map Grid.toRows)
private def box27686_6_gram394_run32 : Option (Grid 12) := box27686_6_gram394_run32Rows.map Grid.ofRows
private theorem box27686_6_gram394_run32_eq : (box27686_6_gram394_run0.bind (run row27686Orientation.signs 27 0x40a9a9b898b696a5ba65b573957396715371a6218621a940b7a861a5b783a2738273217376a2ba32a62132a0b39861a5a675b26575a3)) = box27686_6_gram394_run32 := by decide +kernel

private theorem box27686_6_gram394_run : box27686_6_gram393_left.bind (run row27686Orientation.signs 59 0x40a9a9b898b696a5ba65b573957396715371a6218621a940b7a861a5b783a2738273217376a2ba32a62132a0b39861a5a675b26575a39873b573a273527321735371a62132a0b7a8b39861a5a67587a375a3a983b7839873a27321735371a34132a0b39887a375a39873a273a471a051a341503132a0) = box27686_6_gram394_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x40a9a9b898b696a5ba65b573957396715371a6218621a940b7a861a5b783a2738273217376a2ba32a62132a0b39861a5a675b26575a39873b573a273527321735371a62132a0b7a8b39861a5a67587a375a3a983b7839873a27321735371a34132a0b39887a375a39873a273a471a051a341503132a0 box27686_6_gram394_run0_eq (box27686_6_gram394_run32_eq)

def box27686_6_gram394 : Tree 12 := .close 59 0x40a9a9b898b696a5ba65b573957396715371a6218621a940b7a861a5b783a2738273217376a2ba32a62132a0b39861a5a675b26575a39873b573a273527321735371a62132a0b7a8b39861a5a67587a375a3a983b7839873a27321735371a34132a0b39887a375a39873a273a471a051a341503132a0
private theorem box27686_6_gram394_checked : box27686_6_gram394.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram393_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram394_run (by decide +kernel)

private def box27686_6_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram393_right.bind (run row27686Orientation.signs 17 0x753232a052b6b2a3b573a273527332a0b7a8b39875a3ba83b7839873a273a351a051))).map Grid.toRows)
private def box27686_6_gram395_run0 : Option (Grid 12) := box27686_6_gram395_run0Rows.map Grid.ofRows
private theorem box27686_6_gram395_run0_eq : (box27686_6_gram393_right.bind (run row27686Orientation.signs 17 0x753232a052b6b2a3b573a273527332a0b7a8b39875a3ba83b7839873a273a351a051)) = box27686_6_gram395_run0 := by decide +kernel

private theorem box27686_6_gram395_run : box27686_6_gram393_right.bind (run row27686Orientation.signs 17 0x753232a052b6b2a3b573a273527332a0b7a8b39875a3ba83b7839873a273a351a051) = box27686_6_gram395_run0 :=
  box27686_6_gram395_run0_eq

def box27686_6_gram395 : Tree 12 := .close 17 0x753232a052b6b2a3b573a273527332a0b7a8b39875a3ba83b7839873a273a351a051
private theorem box27686_6_gram395_checked : box27686_6_gram395.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram393_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram395_run (by decide +kernel)

def box27686_6_gram393 : Tree 12 := .split 54 0xb39887a3a273a35132a0a2735371a35132a075a3a2735371a35132a075a3a2735371a35132a075a3a2735371a35175a38793987391739073537132a0974087a375a3a2739073a35132a09740a2739073537132a0974075a3a273a341403132709840a4718471537143717031 1 10 (169783538127252) box27686_6_gram394 box27686_6_gram395
private theorem box27686_6_gram393_checked : box27686_6_gram393.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram391_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram393_run box27686_6_gram393_left_eq box27686_6_gram393_right_eq box27686_6_gram394_checked box27686_6_gram395_checked

def box27686_6_gram391 : Tree 12 := .split 21 0x84a78793984084a7879384939840974070a384938073403184a7437598a387a375a35471a3517031a940 1 7 (-125899559966966) box27686_6_gram392 box27686_6_gram393
private theorem box27686_6_gram391_checked : box27686_6_gram391.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram390_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram391_run box27686_6_gram391_left_eq box27686_6_gram391_right_eq box27686_6_gram392_checked box27686_6_gram393_checked

private def box27686_6_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram390_right.bind (run row27686Orientation.signs 7 0x753171a5a17575a35371a3517531))).map Grid.toRows)
private def box27686_6_gram396_run0 : Option (Grid 12) := box27686_6_gram396_run0Rows.map Grid.ofRows
private theorem box27686_6_gram396_run0_eq : (box27686_6_gram390_right.bind (run row27686Orientation.signs 7 0x753171a5a17575a35371a3517531)) = box27686_6_gram396_run0 := by decide +kernel

private theorem box27686_6_gram396_run : box27686_6_gram390_right.bind (run row27686Orientation.signs 7 0x753171a5a17575a35371a3517531) = box27686_6_gram396_run0 :=
  box27686_6_gram396_run0_eq

def box27686_6_gram396 : Tree 12 := .close 7 0x753171a5a17575a35371a3517531
private theorem box27686_6_gram396_checked : box27686_6_gram396.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram390_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram396_run (by decide +kernel)

def box27686_6_gram390 : Tree 12 := .split 10 0x537175a3a3517351a051537175a3a351a4715371 3 7 (29252630928809) box27686_6_gram391 box27686_6_gram396
private theorem box27686_6_gram390_checked : box27686_6_gram390.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram389_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram390_run box27686_6_gram390_left_eq box27686_6_gram390_right_eq box27686_6_gram391_checked box27686_6_gram396_checked

private def box27686_6_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram389_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_6_gram397_run0 : Option (Grid 12) := box27686_6_gram397_run0Rows.map Grid.ofRows
private theorem box27686_6_gram397_run0_eq : (box27686_6_gram389_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_6_gram397_run0 := by decide +kernel

private theorem box27686_6_gram397_run : box27686_6_gram389_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_6_gram397_run0 :=
  box27686_6_gram397_run0_eq

def box27686_6_gram397 : Tree 12 := .close 1 0xa031
private theorem box27686_6_gram397_checked : box27686_6_gram397.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram389_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram397_run (by decide +kernel)

def box27686_6_gram389 : Tree 12 := .split 7 0xa97495745073a471547197417031 1 10 (181549328355761) box27686_6_gram390 box27686_6_gram397
private theorem box27686_6_gram389_checked : box27686_6_gram389.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram387_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram389_run box27686_6_gram389_left_eq box27686_6_gram389_right_eq box27686_6_gram390_checked box27686_6_gram397_checked

def box27686_6_gram387 : Tree 12 := .split 3 0x75a39173a351 1 7 (-140844532949222) box27686_6_gram388 box27686_6_gram389
private theorem box27686_6_gram387_checked : box27686_6_gram387.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram357_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram387_run box27686_6_gram387_left_eq box27686_6_gram387_right_eq box27686_6_gram388_checked box27686_6_gram389_checked

def box27686_6_gram357 : Tree 12 := .split 0 0x0 1 10 (158017747898744) box27686_6_gram358 box27686_6_gram387
private theorem box27686_6_gram357_checked : box27686_6_gram357.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram356_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram357_run box27686_6_gram357_left_eq box27686_6_gram357_right_eq box27686_6_gram358_checked box27686_6_gram387_checked

private def box27686_6_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram356_right.bind (run row27686Orientation.signs 8 0x71a5713232717531321071a521737531))).map Grid.toRows)
private def box27686_6_gram398_run0 : Option (Grid 12) := box27686_6_gram398_run0Rows.map Grid.ofRows
private theorem box27686_6_gram398_run0_eq : (box27686_6_gram356_right.bind (run row27686Orientation.signs 8 0x71a5713232717531321071a521737531)) = box27686_6_gram398_run0 := by decide +kernel

private theorem box27686_6_gram398_run : box27686_6_gram356_right.bind (run row27686Orientation.signs 8 0x71a5713232717531321071a521737531) = box27686_6_gram398_run0 :=
  box27686_6_gram398_run0_eq

def box27686_6_gram398 : Tree 12 := .close 8 0x71a5713232717531321071a521737531
private theorem box27686_6_gram398_checked : box27686_6_gram398.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram356_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram398_run (by decide +kernel)

def box27686_6_gram356 : Tree 12 := .split 0 0x0 3 7 (60163015743189) box27686_6_gram357 box27686_6_gram398
theorem box27686_6_gram356_checked : box27686_6_gram356.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram306_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram356_run box27686_6_gram356_left_eq box27686_6_gram356_right_eq box27686_6_gram357_checked box27686_6_gram398_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
