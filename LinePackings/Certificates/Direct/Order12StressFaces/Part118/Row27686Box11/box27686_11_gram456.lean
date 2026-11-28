module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

/-! # Gram checks for row 27686 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_11_gram456_run : box27686_11_gram412_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram412_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram412_right

private def box27686_11_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram412_right 0 0 3 7 (61910807446432) false).map Grid.toRows)
private def box27686_11_gram456_left : Option (Grid 12) := box27686_11_gram456_leftRows.map Grid.ofRows
private theorem box27686_11_gram456_left_eq : splitChild? row27686Orientation.signs box27686_11_gram412_right 0 0 3 7 (61910807446432) false = box27686_11_gram456_left := by decide +kernel

private def box27686_11_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram412_right 0 0 3 7 (61910807446432) true).map Grid.toRows)
private def box27686_11_gram456_right : Option (Grid 12) := box27686_11_gram456_rightRows.map Grid.ofRows
private theorem box27686_11_gram456_right_eq : splitChild? row27686Orientation.signs box27686_11_gram412_right 0 0 3 7 (61910807446432) true = box27686_11_gram456_right := by decide +kernel

private def box27686_11_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram456_left.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_11_gram457_run0 : Option (Grid 12) := box27686_11_gram457_run0Rows.map Grid.ofRows
private theorem box27686_11_gram457_run0_eq : (box27686_11_gram456_left.bind (run row27686Orientation.signs 1 0x9173)) = box27686_11_gram457_run0 := by decide +kernel

private theorem box27686_11_gram457_run : box27686_11_gram456_left.bind (run row27686Orientation.signs 1 0x9173) = box27686_11_gram457_run0 :=
  box27686_11_gram457_run0_eq

private def box27686_11_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram457_run0 0 0 1 10 (159384271114961) false).map Grid.toRows)
private def box27686_11_gram457_left : Option (Grid 12) := box27686_11_gram457_leftRows.map Grid.ofRows
private theorem box27686_11_gram457_left_eq : splitChild? row27686Orientation.signs box27686_11_gram457_run0 0 0 1 10 (159384271114961) false = box27686_11_gram457_left := by decide +kernel

private def box27686_11_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram457_run0 0 0 1 10 (159384271114961) true).map Grid.toRows)
private def box27686_11_gram457_right : Option (Grid 12) := box27686_11_gram457_rightRows.map Grid.ofRows
private theorem box27686_11_gram457_right_eq : splitChild? row27686Orientation.signs box27686_11_gram457_run0 0 0 1 10 (159384271114961) true = box27686_11_gram457_right := by decide +kernel

private theorem box27686_11_gram458_run : box27686_11_gram457_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram457_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram457_left

private def box27686_11_gram458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram457_left 0 0 1 7 (-154973422175679) false).map Grid.toRows)
private def box27686_11_gram458_left : Option (Grid 12) := box27686_11_gram458_leftRows.map Grid.ofRows
private theorem box27686_11_gram458_left_eq : splitChild? row27686Orientation.signs box27686_11_gram457_left 0 0 1 7 (-154973422175679) false = box27686_11_gram458_left := by decide +kernel

private def box27686_11_gram458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram457_left 0 0 1 7 (-154973422175679) true).map Grid.toRows)
private def box27686_11_gram458_right : Option (Grid 12) := box27686_11_gram458_rightRows.map Grid.ofRows
private theorem box27686_11_gram458_right_eq : splitChild? row27686Orientation.signs box27686_11_gram457_left 0 0 1 7 (-154973422175679) true = box27686_11_gram458_right := by decide +kernel

private def box27686_11_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram458_left.bind (run row27686Orientation.signs 5 0x731071a575a175317031))).map Grid.toRows)
private def box27686_11_gram459_run0 : Option (Grid 12) := box27686_11_gram459_run0Rows.map Grid.ofRows
private theorem box27686_11_gram459_run0_eq : (box27686_11_gram458_left.bind (run row27686Orientation.signs 5 0x731071a575a175317031)) = box27686_11_gram459_run0 := by decide +kernel

private theorem box27686_11_gram459_run : box27686_11_gram458_left.bind (run row27686Orientation.signs 5 0x731071a575a175317031) = box27686_11_gram459_run0 :=
  box27686_11_gram459_run0_eq

def box27686_11_gram459 : Tree 12 := .close 5 0x731071a575a175317031
private theorem box27686_11_gram459_checked : box27686_11_gram459.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram458_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram459_run (by decide +kernel)

private def box27686_11_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram458_right.bind (run row27686Orientation.signs 4 0xa94175a1a4719741))).map Grid.toRows)
private def box27686_11_gram460_run0 : Option (Grid 12) := box27686_11_gram460_run0Rows.map Grid.ofRows
private theorem box27686_11_gram460_run0_eq : (box27686_11_gram458_right.bind (run row27686Orientation.signs 4 0xa94175a1a4719741)) = box27686_11_gram460_run0 := by decide +kernel

private theorem box27686_11_gram460_run : box27686_11_gram458_right.bind (run row27686Orientation.signs 4 0xa94175a1a4719741) = box27686_11_gram460_run0 :=
  box27686_11_gram460_run0_eq

private def box27686_11_gram460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram460_run0 0 0 3 7 (37895192257486) false).map Grid.toRows)
private def box27686_11_gram460_left : Option (Grid 12) := box27686_11_gram460_leftRows.map Grid.ofRows
private theorem box27686_11_gram460_left_eq : splitChild? row27686Orientation.signs box27686_11_gram460_run0 0 0 3 7 (37895192257486) false = box27686_11_gram460_left := by decide +kernel

private def box27686_11_gram460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram460_run0 0 0 3 7 (37895192257486) true).map Grid.toRows)
private def box27686_11_gram460_right : Option (Grid 12) := box27686_11_gram460_rightRows.map Grid.ofRows
private theorem box27686_11_gram460_right_eq : splitChild? row27686Orientation.signs box27686_11_gram460_run0 0 0 3 7 (37895192257486) true = box27686_11_gram460_right := by decide +kernel

private def box27686_11_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram460_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_11_gram461_run0 : Option (Grid 12) := box27686_11_gram461_run0Rows.map Grid.ofRows
private theorem box27686_11_gram461_run0_eq : (box27686_11_gram460_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_11_gram461_run0 := by decide +kernel

private theorem box27686_11_gram461_run : box27686_11_gram460_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_11_gram461_run0 :=
  box27686_11_gram461_run0_eq

private def box27686_11_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram461_run0 0 0 1 10 (136074157382387) false).map Grid.toRows)
private def box27686_11_gram461_left : Option (Grid 12) := box27686_11_gram461_leftRows.map Grid.ofRows
private theorem box27686_11_gram461_left_eq : splitChild? row27686Orientation.signs box27686_11_gram461_run0 0 0 1 10 (136074157382387) false = box27686_11_gram461_left := by decide +kernel

private def box27686_11_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram461_run0 0 0 1 10 (136074157382387) true).map Grid.toRows)
private def box27686_11_gram461_right : Option (Grid 12) := box27686_11_gram461_rightRows.map Grid.ofRows
private theorem box27686_11_gram461_right_eq : splitChild? row27686Orientation.signs box27686_11_gram461_run0 0 0 1 10 (136074157382387) true = box27686_11_gram461_right := by decide +kernel

private def box27686_11_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram461_left.bind (run row27686Orientation.signs 5 0x4351a051507375a154a1))).map Grid.toRows)
private def box27686_11_gram462_run0 : Option (Grid 12) := box27686_11_gram462_run0Rows.map Grid.ofRows
private theorem box27686_11_gram462_run0_eq : (box27686_11_gram461_left.bind (run row27686Orientation.signs 5 0x4351a051507375a154a1)) = box27686_11_gram462_run0 := by decide +kernel

private theorem box27686_11_gram462_run : box27686_11_gram461_left.bind (run row27686Orientation.signs 5 0x4351a051507375a154a1) = box27686_11_gram462_run0 :=
  box27686_11_gram462_run0_eq

private def box27686_11_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram462_run0 0 0 1 7 (-133868732912746) false).map Grid.toRows)
private def box27686_11_gram462_left : Option (Grid 12) := box27686_11_gram462_leftRows.map Grid.ofRows
private theorem box27686_11_gram462_left_eq : splitChild? row27686Orientation.signs box27686_11_gram462_run0 0 0 1 7 (-133868732912746) false = box27686_11_gram462_left := by decide +kernel

private def box27686_11_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram462_run0 0 0 1 7 (-133868732912746) true).map Grid.toRows)
private def box27686_11_gram462_right : Option (Grid 12) := box27686_11_gram462_rightRows.map Grid.ofRows
private theorem box27686_11_gram462_right_eq : splitChild? row27686Orientation.signs box27686_11_gram462_run0 0 0 1 7 (-133868732912746) true = box27686_11_gram462_right := by decide +kernel

private def box27686_11_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram462_left.bind (run row27686Orientation.signs 24 0xa094a983a341a49098709740a9839073807340319870974087a380a3a0734351a3414031a370a4715471437175317031))).map Grid.toRows)
private def box27686_11_gram463_run0 : Option (Grid 12) := box27686_11_gram463_run0Rows.map Grid.ofRows
private theorem box27686_11_gram463_run0_eq : (box27686_11_gram462_left.bind (run row27686Orientation.signs 24 0xa094a983a341a49098709740a9839073807340319870974087a380a3a0734351a3414031a370a4715471437175317031)) = box27686_11_gram463_run0 := by decide +kernel

private theorem box27686_11_gram463_run : box27686_11_gram462_left.bind (run row27686Orientation.signs 24 0xa094a983a341a49098709740a9839073807340319870974087a380a3a0734351a3414031a370a4715471437175317031) = box27686_11_gram463_run0 :=
  box27686_11_gram463_run0_eq

def box27686_11_gram463 : Tree 12 := .close 24 0xa094a983a341a49098709740a9839073807340319870974087a380a3a0734351a3414031a370a4715471437175317031
private theorem box27686_11_gram463_checked : box27686_11_gram463.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram462_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram463_run (by decide +kernel)

private def box27686_11_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram462_right.bind (run row27686Orientation.signs 6 0x974087a3a3414031a4714371))).map Grid.toRows)
private def box27686_11_gram464_run0 : Option (Grid 12) := box27686_11_gram464_run0Rows.map Grid.ofRows
private theorem box27686_11_gram464_run0_eq : (box27686_11_gram462_right.bind (run row27686Orientation.signs 6 0x974087a3a3414031a4714371)) = box27686_11_gram464_run0 := by decide +kernel

private theorem box27686_11_gram464_run : box27686_11_gram462_right.bind (run row27686Orientation.signs 6 0x974087a3a3414031a4714371) = box27686_11_gram464_run0 :=
  box27686_11_gram464_run0_eq

private def box27686_11_gram464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram464_run0 0 0 3 7 (25887384663013) false).map Grid.toRows)
private def box27686_11_gram464_left : Option (Grid 12) := box27686_11_gram464_leftRows.map Grid.ofRows
private theorem box27686_11_gram464_left_eq : splitChild? row27686Orientation.signs box27686_11_gram464_run0 0 0 3 7 (25887384663013) false = box27686_11_gram464_left := by decide +kernel

private def box27686_11_gram464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram464_run0 0 0 3 7 (25887384663013) true).map Grid.toRows)
private def box27686_11_gram464_right : Option (Grid 12) := box27686_11_gram464_rightRows.map Grid.ofRows
private theorem box27686_11_gram464_right_eq : splitChild? row27686Orientation.signs box27686_11_gram464_run0 0 0 3 7 (25887384663013) true = box27686_11_gram464_right := by decide +kernel

private def box27686_11_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram464_left.bind (run row27686Orientation.signs 28 0xa094a9839873a073a341a490984084a787a387938493a983a341a490a9409810a9839173a073907380739871a341974087a3917343717031))).map Grid.toRows)
private def box27686_11_gram465_run0 : Option (Grid 12) := box27686_11_gram465_run0Rows.map Grid.ofRows
private theorem box27686_11_gram465_run0_eq : (box27686_11_gram464_left.bind (run row27686Orientation.signs 28 0xa094a9839873a073a341a490984084a787a387938493a983a341a490a9409810a9839173a073907380739871a341974087a3917343717031)) = box27686_11_gram465_run0 := by decide +kernel

private theorem box27686_11_gram465_run : box27686_11_gram464_left.bind (run row27686Orientation.signs 28 0xa094a9839873a073a341a490984084a787a387938493a983a341a490a9409810a9839173a073907380739871a341974087a3917343717031) = box27686_11_gram465_run0 :=
  box27686_11_gram465_run0_eq

def box27686_11_gram465 : Tree 12 := .close 28 0xa094a9839873a073a341a490984084a787a387938493a983a341a490a9409810a9839173a073907380739871a341974087a3917343717031
private theorem box27686_11_gram465_checked : box27686_11_gram465.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram464_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram465_run (by decide +kernel)

private def box27686_11_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram464_right.bind (run row27686Orientation.signs 17 0xa983a34198a0a4909870a94087a3a983a0739073a341403198709740807343717031))).map Grid.toRows)
private def box27686_11_gram466_run0 : Option (Grid 12) := box27686_11_gram466_run0Rows.map Grid.ofRows
private theorem box27686_11_gram466_run0_eq : (box27686_11_gram464_right.bind (run row27686Orientation.signs 17 0xa983a34198a0a4909870a94087a3a983a0739073a341403198709740807343717031)) = box27686_11_gram466_run0 := by decide +kernel

private theorem box27686_11_gram466_run : box27686_11_gram464_right.bind (run row27686Orientation.signs 17 0xa983a34198a0a4909870a94087a3a983a0739073a341403198709740807343717031) = box27686_11_gram466_run0 :=
  box27686_11_gram466_run0_eq

def box27686_11_gram466 : Tree 12 := .close 17 0xa983a34198a0a4909870a94087a3a983a0739073a341403198709740807343717031
private theorem box27686_11_gram466_checked : box27686_11_gram466.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram464_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram466_run (by decide +kernel)

def box27686_11_gram464 : Tree 12 := .split 6 0x974087a3a3414031a4714371 3 7 (25887384663013) box27686_11_gram465 box27686_11_gram466
private theorem box27686_11_gram464_checked : box27686_11_gram464.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram462_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram464_run box27686_11_gram464_left_eq box27686_11_gram464_right_eq box27686_11_gram465_checked box27686_11_gram466_checked

def box27686_11_gram462 : Tree 12 := .split 5 0x4351a051507375a154a1 1 7 (-133868732912746) box27686_11_gram463 box27686_11_gram464
private theorem box27686_11_gram462_checked : box27686_11_gram462.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram461_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram462_run box27686_11_gram462_left_eq box27686_11_gram462_right_eq box27686_11_gram463_checked box27686_11_gram464_checked

private def box27686_11_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram461_right.bind (run row27686Orientation.signs 8 0x87a3a051a3414375507375a154a1a451))).map Grid.toRows)
private def box27686_11_gram467_run0 : Option (Grid 12) := box27686_11_gram467_run0Rows.map Grid.ofRows
private theorem box27686_11_gram467_run0_eq : (box27686_11_gram461_right.bind (run row27686Orientation.signs 8 0x87a3a051a3414375507375a154a1a451)) = box27686_11_gram467_run0 := by decide +kernel

private theorem box27686_11_gram467_run : box27686_11_gram461_right.bind (run row27686Orientation.signs 8 0x87a3a051a3414375507375a154a1a451) = box27686_11_gram467_run0 :=
  box27686_11_gram467_run0_eq

private def box27686_11_gram467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram467_run0 0 0 1 7 (-133868732912746) false).map Grid.toRows)
private def box27686_11_gram467_left : Option (Grid 12) := box27686_11_gram467_leftRows.map Grid.ofRows
private theorem box27686_11_gram467_left_eq : splitChild? row27686Orientation.signs box27686_11_gram467_run0 0 0 1 7 (-133868732912746) false = box27686_11_gram467_left := by decide +kernel

private def box27686_11_gram467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram467_run0 0 0 1 7 (-133868732912746) true).map Grid.toRows)
private def box27686_11_gram467_right : Option (Grid 12) := box27686_11_gram467_rightRows.map Grid.ofRows
private theorem box27686_11_gram467_right_eq : splitChild? row27686Orientation.signs box27686_11_gram467_run0 0 0 1 7 (-133868732912746) true = box27686_11_gram467_right := by decide +kernel

private def box27686_11_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram467_left.bind (run row27686Orientation.signs 25 0x40a9a475a983a073907375a1547173517051a34175317031503140319870a940974071a5a375807375a15371437175317031))).map Grid.toRows)
private def box27686_11_gram468_run0 : Option (Grid 12) := box27686_11_gram468_run0Rows.map Grid.ofRows
private theorem box27686_11_gram468_run0_eq : (box27686_11_gram467_left.bind (run row27686Orientation.signs 25 0x40a9a475a983a073907375a1547173517051a34175317031503140319870a940974071a5a375807375a15371437175317031)) = box27686_11_gram468_run0 := by decide +kernel

private theorem box27686_11_gram468_run : box27686_11_gram467_left.bind (run row27686Orientation.signs 25 0x40a9a475a983a073907375a1547173517051a34175317031503140319870a940974071a5a375807375a15371437175317031) = box27686_11_gram468_run0 :=
  box27686_11_gram468_run0_eq

def box27686_11_gram468 : Tree 12 := .close 25 0x40a9a475a983a073907375a1547173517051a34175317031503140319870a940974071a5a375807375a15371437175317031
private theorem box27686_11_gram468_checked : box27686_11_gram468.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram467_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram468_run (by decide +kernel)

private def box27686_11_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram467_right.bind (run row27686Orientation.signs 6 0x9740a3414031a47143717031))).map Grid.toRows)
private def box27686_11_gram469_run0 : Option (Grid 12) := box27686_11_gram469_run0Rows.map Grid.ofRows
private theorem box27686_11_gram469_run0_eq : (box27686_11_gram467_right.bind (run row27686Orientation.signs 6 0x9740a3414031a47143717031)) = box27686_11_gram469_run0 := by decide +kernel

private theorem box27686_11_gram469_run : box27686_11_gram467_right.bind (run row27686Orientation.signs 6 0x9740a3414031a47143717031) = box27686_11_gram469_run0 :=
  box27686_11_gram469_run0_eq

private def box27686_11_gram469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram469_run0 0 0 3 7 (25887384663013) false).map Grid.toRows)
private def box27686_11_gram469_left : Option (Grid 12) := box27686_11_gram469_leftRows.map Grid.ofRows
private theorem box27686_11_gram469_left_eq : splitChild? row27686Orientation.signs box27686_11_gram469_run0 0 0 3 7 (25887384663013) false = box27686_11_gram469_left := by decide +kernel

private def box27686_11_gram469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram469_run0 0 0 3 7 (25887384663013) true).map Grid.toRows)
private def box27686_11_gram469_right : Option (Grid 12) := box27686_11_gram469_rightRows.map Grid.ofRows
private theorem box27686_11_gram469_right_eq : splitChild? row27686Orientation.signs box27686_11_gram469_run0 0 0 3 7 (25887384663013) true = box27686_11_gram469_right := by decide +kernel

private def box27686_11_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram469_left.bind (run row27686Orientation.signs 19 0x87939840974084a7879384939073984084a787938493807398714031974087a3917343717031))).map Grid.toRows)
private def box27686_11_gram470_run0 : Option (Grid 12) := box27686_11_gram470_run0Rows.map Grid.ofRows
private theorem box27686_11_gram470_run0_eq : (box27686_11_gram469_left.bind (run row27686Orientation.signs 19 0x87939840974084a7879384939073984084a787938493807398714031974087a3917343717031)) = box27686_11_gram470_run0 := by decide +kernel

private theorem box27686_11_gram470_run : box27686_11_gram469_left.bind (run row27686Orientation.signs 19 0x87939840974084a7879384939073984084a787938493807398714031974087a3917343717031) = box27686_11_gram470_run0 :=
  box27686_11_gram470_run0_eq

private def box27686_11_gram470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram470_run0 0 0 1 10 (147729214248674) false).map Grid.toRows)
private def box27686_11_gram470_left : Option (Grid 12) := box27686_11_gram470_leftRows.map Grid.ofRows
private theorem box27686_11_gram470_left_eq : splitChild? row27686Orientation.signs box27686_11_gram470_run0 0 0 1 10 (147729214248674) false = box27686_11_gram470_left := by decide +kernel

private def box27686_11_gram470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram470_run0 0 0 1 10 (147729214248674) true).map Grid.toRows)
private def box27686_11_gram470_right : Option (Grid 12) := box27686_11_gram470_rightRows.map Grid.ofRows
private theorem box27686_11_gram470_right_eq : splitChild? row27686Orientation.signs box27686_11_gram470_run0 0 0 1 10 (147729214248674) true = box27686_11_gram470_right := by decide +kernel

private def box27686_11_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram470_left.bind (run row27686Orientation.signs 8 0xa094a983a341a490a983a073a471a341))).map Grid.toRows)
private def box27686_11_gram471_run0 : Option (Grid 12) := box27686_11_gram471_run0Rows.map Grid.ofRows
private theorem box27686_11_gram471_run0_eq : (box27686_11_gram470_left.bind (run row27686Orientation.signs 8 0xa094a983a341a490a983a073a471a341)) = box27686_11_gram471_run0 := by decide +kernel

private theorem box27686_11_gram471_run : box27686_11_gram470_left.bind (run row27686Orientation.signs 8 0xa094a983a341a490a983a073a471a341) = box27686_11_gram471_run0 :=
  box27686_11_gram471_run0_eq

def box27686_11_gram471 : Tree 12 := .close 8 0xa094a983a341a490a983a073a471a341
private theorem box27686_11_gram471_checked : box27686_11_gram471.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram470_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram471_run (by decide +kernel)

private def box27686_11_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram470_right.bind (run row27686Orientation.signs 2 0x75a1a051))).map Grid.toRows)
private def box27686_11_gram472_run0 : Option (Grid 12) := box27686_11_gram472_run0Rows.map Grid.ofRows
private theorem box27686_11_gram472_run0_eq : (box27686_11_gram470_right.bind (run row27686Orientation.signs 2 0x75a1a051)) = box27686_11_gram472_run0 := by decide +kernel

private theorem box27686_11_gram472_run : box27686_11_gram470_right.bind (run row27686Orientation.signs 2 0x75a1a051) = box27686_11_gram472_run0 :=
  box27686_11_gram472_run0_eq

private def box27686_11_gram472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram472_run0 0 0 1 7 (-123316388281280) false).map Grid.toRows)
private def box27686_11_gram472_left : Option (Grid 12) := box27686_11_gram472_leftRows.map Grid.ofRows
private theorem box27686_11_gram472_left_eq : splitChild? row27686Orientation.signs box27686_11_gram472_run0 0 0 1 7 (-123316388281280) false = box27686_11_gram472_left := by decide +kernel

private def box27686_11_gram472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram472_run0 0 0 1 7 (-123316388281280) true).map Grid.toRows)
private def box27686_11_gram472_right : Option (Grid 12) := box27686_11_gram472_rightRows.map Grid.ofRows
private theorem box27686_11_gram472_right_eq : splitChild? row27686Orientation.signs box27686_11_gram472_run0 0 0 1 7 (-123316388281280) true = box27686_11_gram472_right := by decide +kernel

private def box27686_11_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram472_left.bind (run row27686Orientation.signs 10 0xa573a341753173a8a37575a1a471537143717531))).map Grid.toRows)
private def box27686_11_gram473_run0 : Option (Grid 12) := box27686_11_gram473_run0Rows.map Grid.ofRows
private theorem box27686_11_gram473_run0_eq : (box27686_11_gram472_left.bind (run row27686Orientation.signs 10 0xa573a341753173a8a37575a1a471537143717531)) = box27686_11_gram473_run0 := by decide +kernel

private theorem box27686_11_gram473_run : box27686_11_gram472_left.bind (run row27686Orientation.signs 10 0xa573a341753173a8a37575a1a471537143717531) = box27686_11_gram473_run0 :=
  box27686_11_gram473_run0_eq

def box27686_11_gram473 : Tree 12 := .close 10 0xa573a341753173a8a37575a1a471537143717531
private theorem box27686_11_gram473_checked : box27686_11_gram473.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram472_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram473_run (by decide +kernel)

private def box27686_11_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram472_right.bind (run row27686Orientation.signs 9 0xa09490a3a983a341a0414031a940a4714371))).map Grid.toRows)
private def box27686_11_gram474_run0 : Option (Grid 12) := box27686_11_gram474_run0Rows.map Grid.ofRows
private theorem box27686_11_gram474_run0_eq : (box27686_11_gram472_right.bind (run row27686Orientation.signs 9 0xa09490a3a983a341a0414031a940a4714371)) = box27686_11_gram474_run0 := by decide +kernel

private theorem box27686_11_gram474_run : box27686_11_gram472_right.bind (run row27686Orientation.signs 9 0xa09490a3a983a341a0414031a940a4714371) = box27686_11_gram474_run0 :=
  box27686_11_gram474_run0_eq

def box27686_11_gram474 : Tree 12 := .close 9 0xa09490a3a983a341a0414031a940a4714371
private theorem box27686_11_gram474_checked : box27686_11_gram474.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram472_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram474_run (by decide +kernel)

def box27686_11_gram472 : Tree 12 := .split 2 0x75a1a051 1 7 (-123316388281280) box27686_11_gram473 box27686_11_gram474
private theorem box27686_11_gram472_checked : box27686_11_gram472.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram470_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram472_run box27686_11_gram472_left_eq box27686_11_gram472_right_eq box27686_11_gram473_checked box27686_11_gram474_checked

def box27686_11_gram470 : Tree 12 := .split 19 0x87939840974084a7879384939073984084a787938493807398714031974087a3917343717031 1 10 (147729214248674) box27686_11_gram471 box27686_11_gram472
private theorem box27686_11_gram470_checked : box27686_11_gram470.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram469_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram470_run box27686_11_gram470_left_eq box27686_11_gram470_right_eq box27686_11_gram471_checked box27686_11_gram472_checked

private def box27686_11_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram469_right.bind (run row27686Orientation.signs 32 0x8793987353719740a37575a387939073705150315371984084a787a375a38793974098a3849390738073a34140319870a940974087a3a07390738073437175317031))).map Grid.toRows)
private def box27686_11_gram475_run0 : Option (Grid 12) := box27686_11_gram475_run0Rows.map Grid.ofRows
private theorem box27686_11_gram475_run0_eq : (box27686_11_gram469_right.bind (run row27686Orientation.signs 32 0x8793987353719740a37575a387939073705150315371984084a787a375a38793974098a3849390738073a34140319870a940974087a3a07390738073437175317031)) = box27686_11_gram475_run0 := by decide +kernel

private def box27686_11_gram475_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram475_run0.bind (run row27686Orientation.signs 1 0x8793))).map Grid.toRows)
private def box27686_11_gram475_run32 : Option (Grid 12) := box27686_11_gram475_run32Rows.map Grid.ofRows
private theorem box27686_11_gram475_run32_eq : (box27686_11_gram475_run0.bind (run row27686Orientation.signs 1 0x8793)) = box27686_11_gram475_run32 := by decide +kernel

private theorem box27686_11_gram475_run : box27686_11_gram469_right.bind (run row27686Orientation.signs 33 0x8793987353719740a37575a387939073705150315371984084a787a375a38793974098a3849390738073a34140319870a940974087a3a07390738073437175317031) = box27686_11_gram475_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x8793987353719740a37575a387939073705150315371984084a787a375a38793974098a3849390738073a34140319870a940974087a3a07390738073437175317031 box27686_11_gram475_run0_eq (box27686_11_gram475_run32_eq)

private def box27686_11_gram475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram475_run32 0 0 1 10 (147729214248674) false).map Grid.toRows)
private def box27686_11_gram475_left : Option (Grid 12) := box27686_11_gram475_leftRows.map Grid.ofRows
private theorem box27686_11_gram475_left_eq : splitChild? row27686Orientation.signs box27686_11_gram475_run32 0 0 1 10 (147729214248674) false = box27686_11_gram475_left := by decide +kernel

private def box27686_11_gram475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram475_run32 0 0 1 10 (147729214248674) true).map Grid.toRows)
private def box27686_11_gram475_right : Option (Grid 12) := box27686_11_gram475_rightRows.map Grid.ofRows
private theorem box27686_11_gram475_right_eq : splitChild? row27686Orientation.signs box27686_11_gram475_run32 0 0 1 10 (147729214248674) true = box27686_11_gram475_right := by decide +kernel

private def box27686_11_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram475_left.bind (run row27686Orientation.signs 7 0xa983a341a490a940a983a471a341))).map Grid.toRows)
private def box27686_11_gram476_run0 : Option (Grid 12) := box27686_11_gram476_run0Rows.map Grid.ofRows
private theorem box27686_11_gram476_run0_eq : (box27686_11_gram475_left.bind (run row27686Orientation.signs 7 0xa983a341a490a940a983a471a341)) = box27686_11_gram476_run0 := by decide +kernel

private theorem box27686_11_gram476_run : box27686_11_gram475_left.bind (run row27686Orientation.signs 7 0xa983a341a490a940a983a471a341) = box27686_11_gram476_run0 :=
  box27686_11_gram476_run0_eq

def box27686_11_gram476 : Tree 12 := .close 7 0xa983a341a490a940a983a471a341
private theorem box27686_11_gram476_checked : box27686_11_gram476.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram475_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram476_run (by decide +kernel)

private def box27686_11_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram475_right.bind (run row27686Orientation.signs 14 0x73a8a37575a387935371a3417531974073a8a37575a370a3a471a341))).map Grid.toRows)
private def box27686_11_gram477_run0 : Option (Grid 12) := box27686_11_gram477_run0Rows.map Grid.ofRows
private theorem box27686_11_gram477_run0_eq : (box27686_11_gram475_right.bind (run row27686Orientation.signs 14 0x73a8a37575a387935371a3417531974073a8a37575a370a3a471a341)) = box27686_11_gram477_run0 := by decide +kernel

private theorem box27686_11_gram477_run : box27686_11_gram475_right.bind (run row27686Orientation.signs 14 0x73a8a37575a387935371a3417531974073a8a37575a370a3a471a341) = box27686_11_gram477_run0 :=
  box27686_11_gram477_run0_eq

def box27686_11_gram477 : Tree 12 := .close 14 0x73a8a37575a387935371a3417531974073a8a37575a370a3a471a341
private theorem box27686_11_gram477_checked : box27686_11_gram477.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram475_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram477_run (by decide +kernel)

def box27686_11_gram475 : Tree 12 := .split 33 0x8793987353719740a37575a387939073705150315371984084a787a375a38793974098a3849390738073a34140319870a940974087a3a07390738073437175317031 1 10 (147729214248674) box27686_11_gram476 box27686_11_gram477
private theorem box27686_11_gram475_checked : box27686_11_gram475.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram469_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram475_run box27686_11_gram475_left_eq box27686_11_gram475_right_eq box27686_11_gram476_checked box27686_11_gram477_checked

def box27686_11_gram469 : Tree 12 := .split 6 0x9740a3414031a47143717031 3 7 (25887384663013) box27686_11_gram470 box27686_11_gram475
private theorem box27686_11_gram469_checked : box27686_11_gram469.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram467_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram469_run box27686_11_gram469_left_eq box27686_11_gram469_right_eq box27686_11_gram470_checked box27686_11_gram475_checked

def box27686_11_gram467 : Tree 12 := .split 8 0x87a3a051a3414375507375a154a1a451 1 7 (-133868732912746) box27686_11_gram468 box27686_11_gram469
private theorem box27686_11_gram467_checked : box27686_11_gram467.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram461_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram467_run box27686_11_gram467_left_eq box27686_11_gram467_right_eq box27686_11_gram468_checked box27686_11_gram469_checked

def box27686_11_gram461 : Tree 12 := .split 1 0x7031 1 10 (136074157382387) box27686_11_gram462 box27686_11_gram467
private theorem box27686_11_gram461_checked : box27686_11_gram461.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram460_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram461_run box27686_11_gram461_left_eq box27686_11_gram461_right_eq box27686_11_gram462_checked box27686_11_gram467_checked

private def box27686_11_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram460_right.bind (run row27686Orientation.signs 3 0x507375317031))).map Grid.toRows)
private def box27686_11_gram478_run0 : Option (Grid 12) := box27686_11_gram478_run0Rows.map Grid.ofRows
private theorem box27686_11_gram478_run0_eq : (box27686_11_gram460_right.bind (run row27686Orientation.signs 3 0x507375317031)) = box27686_11_gram478_run0 := by decide +kernel

private theorem box27686_11_gram478_run : box27686_11_gram460_right.bind (run row27686Orientation.signs 3 0x507375317031) = box27686_11_gram478_run0 :=
  box27686_11_gram478_run0_eq

private def box27686_11_gram478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram478_run0 0 0 1 10 (136074157382387) false).map Grid.toRows)
private def box27686_11_gram478_left : Option (Grid 12) := box27686_11_gram478_leftRows.map Grid.ofRows
private theorem box27686_11_gram478_left_eq : splitChild? row27686Orientation.signs box27686_11_gram478_run0 0 0 1 10 (136074157382387) false = box27686_11_gram478_left := by decide +kernel

private def box27686_11_gram478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram478_run0 0 0 1 10 (136074157382387) true).map Grid.toRows)
private def box27686_11_gram478_right : Option (Grid 12) := box27686_11_gram478_rightRows.map Grid.ofRows
private theorem box27686_11_gram478_right_eq : splitChild? row27686Orientation.signs box27686_11_gram478_run0 0 0 1 10 (136074157382387) true = box27686_11_gram478_right := by decide +kernel

private def box27686_11_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram478_left.bind (run row27686Orientation.signs 5 0x4351a34154a1a471a051))).map Grid.toRows)
private def box27686_11_gram479_run0 : Option (Grid 12) := box27686_11_gram479_run0Rows.map Grid.ofRows
private theorem box27686_11_gram479_run0_eq : (box27686_11_gram478_left.bind (run row27686Orientation.signs 5 0x4351a34154a1a471a051)) = box27686_11_gram479_run0 := by decide +kernel

private theorem box27686_11_gram479_run : box27686_11_gram478_left.bind (run row27686Orientation.signs 5 0x4351a34154a1a471a051) = box27686_11_gram479_run0 :=
  box27686_11_gram479_run0_eq

private def box27686_11_gram479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram479_run0 0 0 1 7 (-133868732912746) false).map Grid.toRows)
private def box27686_11_gram479_left : Option (Grid 12) := box27686_11_gram479_leftRows.map Grid.ofRows
private theorem box27686_11_gram479_left_eq : splitChild? row27686Orientation.signs box27686_11_gram479_run0 0 0 1 7 (-133868732912746) false = box27686_11_gram479_left := by decide +kernel

private def box27686_11_gram479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram479_run0 0 0 1 7 (-133868732912746) true).map Grid.toRows)
private def box27686_11_gram479_right : Option (Grid 12) := box27686_11_gram479_rightRows.map Grid.ofRows
private theorem box27686_11_gram479_right_eq : splitChild? row27686Orientation.signs box27686_11_gram479_run0 0 0 1 7 (-133868732912746) true = box27686_11_gram479_right := by decide +kernel

private def box27686_11_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram479_left.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_11_gram480_run0 : Option (Grid 12) := box27686_11_gram480_run0Rows.map Grid.ofRows
private theorem box27686_11_gram480_run0_eq : (box27686_11_gram479_left.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_11_gram480_run0 := by decide +kernel

private theorem box27686_11_gram480_run : box27686_11_gram479_left.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_11_gram480_run0 :=
  box27686_11_gram480_run0_eq

def box27686_11_gram480 : Tree 12 := .close 2 0x71a57531
private theorem box27686_11_gram480_checked : box27686_11_gram480.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram479_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram480_run (by decide +kernel)

private def box27686_11_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram479_right.bind (run row27686Orientation.signs 32 0xa094a983a34198a0a490984084a78493a983a0738073a341403187a08790a4909870974087a3a983a07380734351a3414031a37598a387a35471537143517051a341a940a375a073507375a154a1a47143717031))).map Grid.toRows)
private def box27686_11_gram481_run0 : Option (Grid 12) := box27686_11_gram481_run0Rows.map Grid.ofRows
private theorem box27686_11_gram481_run0_eq : (box27686_11_gram479_right.bind (run row27686Orientation.signs 32 0xa094a983a34198a0a490984084a78493a983a0738073a341403187a08790a4909870974087a3a983a07380734351a3414031a37598a387a35471537143517051a341a940a375a073507375a154a1a47143717031)) = box27686_11_gram481_run0 := by decide +kernel

private def box27686_11_gram481_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram481_run0.bind (run row27686Orientation.signs 10 0xa094a983a34198a0a490984084a78493a983a073))).map Grid.toRows)
private def box27686_11_gram481_run32 : Option (Grid 12) := box27686_11_gram481_run32Rows.map Grid.ofRows
private theorem box27686_11_gram481_run32_eq : (box27686_11_gram481_run0.bind (run row27686Orientation.signs 10 0xa094a983a34198a0a490984084a78493a983a073)) = box27686_11_gram481_run32 := by decide +kernel

private theorem box27686_11_gram481_run : box27686_11_gram479_right.bind (run row27686Orientation.signs 42 0xa094a983a34198a0a490984084a78493a983a0738073a341403187a08790a4909870974087a3a983a07380734351a3414031a37598a387a35471537143517051a341a940a375a073507375a154a1a47143717031) = box27686_11_gram481_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0xa094a983a34198a0a490984084a78493a983a0738073a341403187a08790a4909870974087a3a983a07380734351a3414031a37598a387a35471537143517051a341a940a375a073507375a154a1a47143717031 box27686_11_gram481_run0_eq (box27686_11_gram481_run32_eq)

def box27686_11_gram481 : Tree 12 := .close 42 0xa094a983a34198a0a490984084a78493a983a0738073a341403187a08790a4909870974087a3a983a07380734351a3414031a37598a387a35471537143517051a341a940a375a073507375a154a1a47143717031
private theorem box27686_11_gram481_checked : box27686_11_gram481.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram479_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram481_run (by decide +kernel)

def box27686_11_gram479 : Tree 12 := .split 5 0x4351a34154a1a471a051 1 7 (-133868732912746) box27686_11_gram480 box27686_11_gram481
private theorem box27686_11_gram479_checked : box27686_11_gram479.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram478_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram479_run box27686_11_gram479_left_eq box27686_11_gram479_right_eq box27686_11_gram480_checked box27686_11_gram481_checked

private def box27686_11_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram478_right.bind (run row27686Orientation.signs 5 0x753171a575a1753171a5))).map Grid.toRows)
private def box27686_11_gram482_run0 : Option (Grid 12) := box27686_11_gram482_run0Rows.map Grid.ofRows
private theorem box27686_11_gram482_run0_eq : (box27686_11_gram478_right.bind (run row27686Orientation.signs 5 0x753171a575a1753171a5)) = box27686_11_gram482_run0 := by decide +kernel

private theorem box27686_11_gram482_run : box27686_11_gram478_right.bind (run row27686Orientation.signs 5 0x753171a575a1753171a5) = box27686_11_gram482_run0 :=
  box27686_11_gram482_run0_eq

def box27686_11_gram482 : Tree 12 := .close 5 0x753171a575a1753171a5
private theorem box27686_11_gram482_checked : box27686_11_gram482.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram478_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram482_run (by decide +kernel)

def box27686_11_gram478 : Tree 12 := .split 3 0x507375317031 1 10 (136074157382387) box27686_11_gram479 box27686_11_gram482
private theorem box27686_11_gram478_checked : box27686_11_gram478.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram460_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram478_run box27686_11_gram478_left_eq box27686_11_gram478_right_eq box27686_11_gram479_checked box27686_11_gram482_checked

def box27686_11_gram460 : Tree 12 := .split 4 0xa94175a1a4719741 3 7 (37895192257486) box27686_11_gram461 box27686_11_gram478
private theorem box27686_11_gram460_checked : box27686_11_gram460.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram458_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram460_run box27686_11_gram460_left_eq box27686_11_gram460_right_eq box27686_11_gram461_checked box27686_11_gram478_checked

def box27686_11_gram458 : Tree 12 := .split 0 0x0 1 7 (-154973422175679) box27686_11_gram459 box27686_11_gram460
private theorem box27686_11_gram458_checked : box27686_11_gram458.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram457_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram458_run box27686_11_gram458_left_eq box27686_11_gram458_right_eq box27686_11_gram459_checked box27686_11_gram460_checked

private def box27686_11_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram457_right.bind (run row27686Orientation.signs 5 0x954175a354a1a451a351))).map Grid.toRows)
private def box27686_11_gram483_run0 : Option (Grid 12) := box27686_11_gram483_run0Rows.map Grid.ofRows
private theorem box27686_11_gram483_run0_eq : (box27686_11_gram457_right.bind (run row27686Orientation.signs 5 0x954175a354a1a451a351)) = box27686_11_gram483_run0 := by decide +kernel

private theorem box27686_11_gram483_run : box27686_11_gram457_right.bind (run row27686Orientation.signs 5 0x954175a354a1a451a351) = box27686_11_gram483_run0 :=
  box27686_11_gram483_run0_eq

private def box27686_11_gram483_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram483_run0 0 0 1 7 (-141058471543308) false).map Grid.toRows)
private def box27686_11_gram483_left : Option (Grid 12) := box27686_11_gram483_leftRows.map Grid.ofRows
private theorem box27686_11_gram483_left_eq : splitChild? row27686Orientation.signs box27686_11_gram483_run0 0 0 1 7 (-141058471543308) false = box27686_11_gram483_left := by decide +kernel

private def box27686_11_gram483_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram483_run0 0 0 1 7 (-141058471543308) true).map Grid.toRows)
private def box27686_11_gram483_right : Option (Grid 12) := box27686_11_gram483_rightRows.map Grid.ofRows
private theorem box27686_11_gram483_right_eq : splitChild? row27686Orientation.signs box27686_11_gram483_run0 0 0 1 7 (-141058471543308) true = box27686_11_gram483_right := by decide +kernel

private def box27686_11_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram483_left.bind (run row27686Orientation.signs 1 0x7531))).map Grid.toRows)
private def box27686_11_gram484_run0 : Option (Grid 12) := box27686_11_gram484_run0Rows.map Grid.ofRows
private theorem box27686_11_gram484_run0_eq : (box27686_11_gram483_left.bind (run row27686Orientation.signs 1 0x7531)) = box27686_11_gram484_run0 := by decide +kernel

private theorem box27686_11_gram484_run : box27686_11_gram483_left.bind (run row27686Orientation.signs 1 0x7531) = box27686_11_gram484_run0 :=
  box27686_11_gram484_run0_eq

def box27686_11_gram484 : Tree 12 := .close 1 0x7531
private theorem box27686_11_gram484_checked : box27686_11_gram484.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram483_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram484_run (by decide +kernel)

private def box27686_11_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram483_right.bind (run row27686Orientation.signs 12 0x954095735471735175a3a351735197405073537197417031))).map Grid.toRows)
private def box27686_11_gram485_run0 : Option (Grid 12) := box27686_11_gram485_run0Rows.map Grid.ofRows
private theorem box27686_11_gram485_run0_eq : (box27686_11_gram483_right.bind (run row27686Orientation.signs 12 0x954095735471735175a3a351735197405073537197417031)) = box27686_11_gram485_run0 := by decide +kernel

private theorem box27686_11_gram485_run : box27686_11_gram483_right.bind (run row27686Orientation.signs 12 0x954095735471735175a3a351735197405073537197417031) = box27686_11_gram485_run0 :=
  box27686_11_gram485_run0_eq

private def box27686_11_gram485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram485_run0 0 0 1 10 (182694384847535) false).map Grid.toRows)
private def box27686_11_gram485_left : Option (Grid 12) := box27686_11_gram485_leftRows.map Grid.ofRows
private theorem box27686_11_gram485_left_eq : splitChild? row27686Orientation.signs box27686_11_gram485_run0 0 0 1 10 (182694384847535) false = box27686_11_gram485_left := by decide +kernel

private def box27686_11_gram485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram485_run0 0 0 1 10 (182694384847535) true).map Grid.toRows)
private def box27686_11_gram485_right : Option (Grid 12) := box27686_11_gram485_rightRows.map Grid.ofRows
private theorem box27686_11_gram485_right_eq : splitChild? row27686Orientation.signs box27686_11_gram485_run0 0 0 1 10 (182694384847535) true = box27686_11_gram485_right := by decide +kernel

private def box27686_11_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram485_left.bind (run row27686Orientation.signs 8 0x437575a3a351537175a3a35198535371))).map Grid.toRows)
private def box27686_11_gram486_run0 : Option (Grid 12) := box27686_11_gram486_run0Rows.map Grid.ofRows
private theorem box27686_11_gram486_run0_eq : (box27686_11_gram485_left.bind (run row27686Orientation.signs 8 0x437575a3a351537175a3a35198535371)) = box27686_11_gram486_run0 := by decide +kernel

private theorem box27686_11_gram486_run : box27686_11_gram485_left.bind (run row27686Orientation.signs 8 0x437575a3a351537175a3a35198535371) = box27686_11_gram486_run0 :=
  box27686_11_gram486_run0_eq

private def box27686_11_gram486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram486_run0 0 0 1 7 (-126911257596561) false).map Grid.toRows)
private def box27686_11_gram486_left : Option (Grid 12) := box27686_11_gram486_leftRows.map Grid.ofRows
private theorem box27686_11_gram486_left_eq : splitChild? row27686Orientation.signs box27686_11_gram486_run0 0 0 1 7 (-126911257596561) false = box27686_11_gram486_left := by decide +kernel

private def box27686_11_gram486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram486_run0 0 0 1 7 (-126911257596561) true).map Grid.toRows)
private def box27686_11_gram486_right : Option (Grid 12) := box27686_11_gram486_rightRows.map Grid.ofRows
private theorem box27686_11_gram486_right_eq : splitChild? row27686Orientation.signs box27686_11_gram486_run0 0 0 1 7 (-126911257596561) true = box27686_11_gram486_right := by decide +kernel

private def box27686_11_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram486_left.bind (run row27686Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27686_11_gram487_run0 : Option (Grid 12) := box27686_11_gram487_run0Rows.map Grid.ofRows
private theorem box27686_11_gram487_run0_eq : (box27686_11_gram486_left.bind (run row27686Orientation.signs 2 0xa1757531)) = box27686_11_gram487_run0 := by decide +kernel

private theorem box27686_11_gram487_run : box27686_11_gram486_left.bind (run row27686Orientation.signs 2 0xa1757531) = box27686_11_gram487_run0 :=
  box27686_11_gram487_run0_eq

def box27686_11_gram487 : Tree 12 := .close 2 0xa1757531
private theorem box27686_11_gram487_checked : box27686_11_gram487.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram486_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram487_run (by decide +kernel)

private def box27686_11_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram486_right.bind (run row27686Orientation.signs 32 0xa2735371735132a0437575a3a983a273a35132a0a27354715371735132a075a3a273a351537132a0984084a787a375a380a38493a273a351a0515031403132a0984084a787a380a38493a273a471537143717351a05150314031))).map Grid.toRows)
private def box27686_11_gram488_run0 : Option (Grid 12) := box27686_11_gram488_run0Rows.map Grid.ofRows
private theorem box27686_11_gram488_run0_eq : (box27686_11_gram486_right.bind (run row27686Orientation.signs 32 0xa2735371735132a0437575a3a983a273a35132a0a27354715371735132a075a3a273a351537132a0984084a787a375a380a38493a273a351a0515031403132a0984084a787a380a38493a273a471537143717351a05150314031)) = box27686_11_gram488_run0 := by decide +kernel

private def box27686_11_gram488_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram488_run0.bind (run row27686Orientation.signs 13 0xa2735371735132a0437575a3a983a273a35132a0a27354715371))).map Grid.toRows)
private def box27686_11_gram488_run32 : Option (Grid 12) := box27686_11_gram488_run32Rows.map Grid.ofRows
private theorem box27686_11_gram488_run32_eq : (box27686_11_gram488_run0.bind (run row27686Orientation.signs 13 0xa2735371735132a0437575a3a983a273a35132a0a27354715371)) = box27686_11_gram488_run32 := by decide +kernel

private theorem box27686_11_gram488_run : box27686_11_gram486_right.bind (run row27686Orientation.signs 45 0xa2735371735132a0437575a3a983a273a35132a0a27354715371735132a075a3a273a351537132a0984084a787a375a380a38493a273a351a0515031403132a0984084a787a380a38493a273a471537143717351a05150314031) = box27686_11_gram488_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0xa2735371735132a0437575a3a983a273a35132a0a27354715371735132a075a3a273a351537132a0984084a787a375a380a38493a273a351a0515031403132a0984084a787a380a38493a273a471537143717351a05150314031 box27686_11_gram488_run0_eq (box27686_11_gram488_run32_eq)

private def box27686_11_gram488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram488_run32 0 0 1 10 (171039327981248) false).map Grid.toRows)
private def box27686_11_gram488_left : Option (Grid 12) := box27686_11_gram488_leftRows.map Grid.ofRows
private theorem box27686_11_gram488_left_eq : splitChild? row27686Orientation.signs box27686_11_gram488_run32 0 0 1 10 (171039327981248) false = box27686_11_gram488_left := by decide +kernel

private def box27686_11_gram488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram488_run32 0 0 1 10 (171039327981248) true).map Grid.toRows)
private def box27686_11_gram488_right : Option (Grid 12) := box27686_11_gram488_rightRows.map Grid.ofRows
private theorem box27686_11_gram488_right_eq : splitChild? row27686Orientation.signs box27686_11_gram488_run32 0 0 1 10 (171039327981248) true = box27686_11_gram488_right := by decide +kernel

private def box27686_11_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram488_left.bind (run row27686Orientation.signs 32 0x98b69683637186217621632132a086b996b896a561a598739573a273827321735371a651a621862132a09670974061a590a38793a2738273217376a263726052605170314031a62132a0a940974061a5437587a3a2735273217373517031a62132a061a5a67575a390a370a3a983a27321737351a34132a0a94075a3a273a471a351a0515031403132a0))).map Grid.toRows)
private def box27686_11_gram489_run0 : Option (Grid 12) := box27686_11_gram489_run0Rows.map Grid.ofRows
private theorem box27686_11_gram489_run0_eq : (box27686_11_gram488_left.bind (run row27686Orientation.signs 32 0x98b69683637186217621632132a086b996b896a561a598739573a273827321735371a651a621862132a09670974061a590a38793a2738273217376a263726052605170314031a62132a0a940974061a5437587a3a2735273217373517031a62132a061a5a67575a390a370a3a983a27321737351a34132a0a94075a3a273a471a351a0515031403132a0)) = box27686_11_gram489_run0 := by decide +kernel

private def box27686_11_gram489_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram489_run0.bind (run row27686Orientation.signs 32 0x98b69683637186217621632132a086b996b896a561a598739573a273827321735371a651a621862132a09670974061a590a38793a2738273217376a263726052605170314031a62132a0))).map Grid.toRows)
private def box27686_11_gram489_run32 : Option (Grid 12) := box27686_11_gram489_run32Rows.map Grid.ofRows
private theorem box27686_11_gram489_run32_eq : (box27686_11_gram489_run0.bind (run row27686Orientation.signs 32 0x98b69683637186217621632132a086b996b896a561a598739573a273827321735371a651a621862132a09670974061a590a38793a2738273217376a263726052605170314031a62132a0)) = box27686_11_gram489_run32 := by decide +kernel

private def box27686_11_gram489_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram489_run32.bind (run row27686Orientation.signs 5 0x98b69683637186217621))).map Grid.toRows)
private def box27686_11_gram489_run64 : Option (Grid 12) := box27686_11_gram489_run64Rows.map Grid.ofRows
private theorem box27686_11_gram489_run64_eq : (box27686_11_gram489_run32.bind (run row27686Orientation.signs 5 0x98b69683637186217621)) = box27686_11_gram489_run64 := by decide +kernel

private theorem box27686_11_gram489_run : box27686_11_gram488_left.bind (run row27686Orientation.signs 69 0x98b69683637186217621632132a086b996b896a561a598739573a273827321735371a651a621862132a09670974061a590a38793a2738273217376a263726052605170314031a62132a0a940974061a5437587a3a2735273217373517031a62132a061a5a67575a390a370a3a983a27321737351a34132a0a94075a3a273a471a351a0515031403132a0) = box27686_11_gram489_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x98b69683637186217621632132a086b996b896a561a598739573a273827321735371a651a621862132a09670974061a590a38793a2738273217376a263726052605170314031a62132a0a940974061a5437587a3a2735273217373517031a62132a061a5a67575a390a370a3a983a27321737351a34132a0a94075a3a273a471a351a0515031403132a0 box27686_11_gram489_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x98b69683637186217621632132a086b996b896a561a598739573a273827321735371a651a621862132a09670974061a590a38793a2738273217376a263726052605170314031a62132a0 box27686_11_gram489_run32_eq (box27686_11_gram489_run64_eq))

def box27686_11_gram489 : Tree 12 := .close 69 0x98b69683637186217621632132a086b996b896a561a598739573a273827321735371a651a621862132a09670974061a590a38793a2738273217376a263726052605170314031a62132a0a940974061a5437587a3a2735273217373517031a62132a061a5a67575a390a370a3a983a27321737351a34132a0a94075a3a273a471a351a0515031403132a0
private theorem box27686_11_gram489_checked : box27686_11_gram489.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram488_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram489_run (by decide +kernel)

private def box27686_11_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram488_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a2735273ba81b781a351735132a0b7a8b39887a375a381a38793b1939873a27391735371735132a09740b3a887a375a390a370a3a983a273a351a051703150314031a940))).map Grid.toRows)
private def box27686_11_gram490_run0 : Option (Grid 12) := box27686_11_gram490_run0Rows.map Grid.ofRows
private theorem box27686_11_gram490_run0_eq : (box27686_11_gram488_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a2735273ba81b781a351735132a0b7a8b39887a375a381a38793b1939873a27391735371735132a09740b3a887a375a390a370a3a983a273a351a051703150314031a940)) = box27686_11_gram490_run0 := by decide +kernel

private def box27686_11_gram490_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram490_run0.bind (run row27686Orientation.signs 5 0x52b6b2a3b573a2735273))).map Grid.toRows)
private def box27686_11_gram490_run32 : Option (Grid 12) := box27686_11_gram490_run32Rows.map Grid.ofRows
private theorem box27686_11_gram490_run32_eq : (box27686_11_gram490_run0.bind (run row27686Orientation.signs 5 0x52b6b2a3b573a2735273)) = box27686_11_gram490_run32 := by decide +kernel

private theorem box27686_11_gram490_run : box27686_11_gram488_right.bind (run row27686Orientation.signs 37 0x52b6b2a3b573a2735273ba81b781a351735132a0b7a8b39887a375a381a38793b1939873a27391735371735132a09740b3a887a375a390a370a3a983a273a351a051703150314031a940) = box27686_11_gram490_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x52b6b2a3b573a2735273ba81b781a351735132a0b7a8b39887a375a381a38793b1939873a27391735371735132a09740b3a887a375a390a370a3a983a273a351a051703150314031a940 box27686_11_gram490_run0_eq (box27686_11_gram490_run32_eq)

def box27686_11_gram490 : Tree 12 := .close 37 0x52b6b2a3b573a2735273ba81b781a351735132a0b7a8b39887a375a381a38793b1939873a27391735371735132a09740b3a887a375a390a370a3a983a273a351a051703150314031a940
private theorem box27686_11_gram490_checked : box27686_11_gram490.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram488_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram490_run (by decide +kernel)

def box27686_11_gram488 : Tree 12 := .split 45 0xa2735371735132a0437575a3a983a273a35132a0a27354715371735132a075a3a273a351537132a0984084a787a375a380a38493a273a351a0515031403132a0984084a787a380a38493a273a471537143717351a05150314031 1 10 (171039327981248) box27686_11_gram489 box27686_11_gram490
private theorem box27686_11_gram488_checked : box27686_11_gram488.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram486_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram488_run box27686_11_gram488_left_eq box27686_11_gram488_right_eq box27686_11_gram489_checked box27686_11_gram490_checked

def box27686_11_gram486 : Tree 12 := .split 8 0x437575a3a351537175a3a35198535371 1 7 (-126911257596561) box27686_11_gram487 box27686_11_gram488
private theorem box27686_11_gram486_checked : box27686_11_gram486.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram485_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram486_run box27686_11_gram486_left_eq box27686_11_gram486_right_eq box27686_11_gram487_checked box27686_11_gram488_checked

private def box27686_11_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram485_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_11_gram491_run0 : Option (Grid 12) := box27686_11_gram491_run0Rows.map Grid.ofRows
private theorem box27686_11_gram491_run0_eq : (box27686_11_gram485_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_11_gram491_run0 := by decide +kernel

private theorem box27686_11_gram491_run : box27686_11_gram485_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_11_gram491_run0 :=
  box27686_11_gram491_run0_eq

def box27686_11_gram491 : Tree 12 := .close 1 0xa031
private theorem box27686_11_gram491_checked : box27686_11_gram491.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram485_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram491_run (by decide +kernel)

def box27686_11_gram485 : Tree 12 := .split 12 0x954095735471735175a3a351735197405073537197417031 1 10 (182694384847535) box27686_11_gram486 box27686_11_gram491
private theorem box27686_11_gram485_checked : box27686_11_gram485.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram483_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram485_run box27686_11_gram485_left_eq box27686_11_gram485_right_eq box27686_11_gram486_checked box27686_11_gram491_checked

def box27686_11_gram483 : Tree 12 := .split 5 0x954175a354a1a451a351 1 7 (-141058471543308) box27686_11_gram484 box27686_11_gram485
private theorem box27686_11_gram483_checked : box27686_11_gram483.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram457_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram483_run box27686_11_gram483_left_eq box27686_11_gram483_right_eq box27686_11_gram484_checked box27686_11_gram485_checked

def box27686_11_gram457 : Tree 12 := .split 1 0x9173 1 10 (159384271114961) box27686_11_gram458 box27686_11_gram483
private theorem box27686_11_gram457_checked : box27686_11_gram457.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram456_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram457_run box27686_11_gram457_left_eq box27686_11_gram457_right_eq box27686_11_gram458_checked box27686_11_gram483_checked

private def box27686_11_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram456_right.bind (run row27686Orientation.signs 9 0x7031732171302130321071a5217332717531))).map Grid.toRows)
private def box27686_11_gram492_run0 : Option (Grid 12) := box27686_11_gram492_run0Rows.map Grid.ofRows
private theorem box27686_11_gram492_run0_eq : (box27686_11_gram456_right.bind (run row27686Orientation.signs 9 0x7031732171302130321071a5217332717531)) = box27686_11_gram492_run0 := by decide +kernel

private theorem box27686_11_gram492_run : box27686_11_gram456_right.bind (run row27686Orientation.signs 9 0x7031732171302130321071a5217332717531) = box27686_11_gram492_run0 :=
  box27686_11_gram492_run0_eq

def box27686_11_gram492 : Tree 12 := .close 9 0x7031732171302130321071a5217332717531
private theorem box27686_11_gram492_checked : box27686_11_gram492.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram456_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram492_run (by decide +kernel)

def box27686_11_gram456 : Tree 12 := .split 0 0x0 3 7 (61910807446432) box27686_11_gram457 box27686_11_gram492
theorem box27686_11_gram456_checked : box27686_11_gram456.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram412_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram456_run box27686_11_gram456_left_eq box27686_11_gram456_right_eq box27686_11_gram457_checked box27686_11_gram492_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
