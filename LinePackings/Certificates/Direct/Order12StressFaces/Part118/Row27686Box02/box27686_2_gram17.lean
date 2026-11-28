module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

/-! # Gram checks for row 27686 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_2_gram17_run : box27686_2_gram16_left.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram16_left :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram16_left

private def box27686_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram16_left 0 0 3 7 (-38262903259016) false).map Grid.toRows)
private def box27686_2_gram17_left : Option (Grid 12) := box27686_2_gram17_leftRows.map Grid.ofRows
private theorem box27686_2_gram17_left_eq : splitChild? row27686Orientation.signs box27686_2_gram16_left 0 0 3 7 (-38262903259016) false = box27686_2_gram17_left := by decide +kernel

private def box27686_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram16_left 0 0 3 7 (-38262903259016) true).map Grid.toRows)
private def box27686_2_gram17_right : Option (Grid 12) := box27686_2_gram17_rightRows.map Grid.ofRows
private theorem box27686_2_gram17_right_eq : splitChild? row27686Orientation.signs box27686_2_gram16_left 0 0 3 7 (-38262903259016) true = box27686_2_gram17_right := by decide +kernel

private theorem box27686_2_gram18_run : box27686_2_gram17_left.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram17_left :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram17_left

private def box27686_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram17_left 0 0 1 7 (-156926711306594) false).map Grid.toRows)
private def box27686_2_gram18_left : Option (Grid 12) := box27686_2_gram18_leftRows.map Grid.ofRows
private theorem box27686_2_gram18_left_eq : splitChild? row27686Orientation.signs box27686_2_gram17_left 0 0 1 7 (-156926711306594) false = box27686_2_gram18_left := by decide +kernel

private def box27686_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram17_left 0 0 1 7 (-156926711306594) true).map Grid.toRows)
private def box27686_2_gram18_right : Option (Grid 12) := box27686_2_gram18_rightRows.map Grid.ofRows
private theorem box27686_2_gram18_right_eq : splitChild? row27686Orientation.signs box27686_2_gram17_left 0 0 1 7 (-156926711306594) true = box27686_2_gram18_right := by decide +kernel

private def box27686_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram18_left.bind (run row27686Orientation.signs 6 0x439191745471974075417031))).map Grid.toRows)
private def box27686_2_gram19_run0 : Option (Grid 12) := box27686_2_gram19_run0Rows.map Grid.ofRows
private theorem box27686_2_gram19_run0_eq : (box27686_2_gram18_left.bind (run row27686Orientation.signs 6 0x439191745471974075417031)) = box27686_2_gram19_run0 := by decide +kernel

private theorem box27686_2_gram19_run : box27686_2_gram18_left.bind (run row27686Orientation.signs 6 0x439191745471974075417031) = box27686_2_gram19_run0 :=
  box27686_2_gram19_run0_eq

private def box27686_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram19_run0 0 0 1 10 (62096059921958) false).map Grid.toRows)
private def box27686_2_gram19_left : Option (Grid 12) := box27686_2_gram19_leftRows.map Grid.ofRows
private theorem box27686_2_gram19_left_eq : splitChild? row27686Orientation.signs box27686_2_gram19_run0 0 0 1 10 (62096059921958) false = box27686_2_gram19_left := by decide +kernel

private def box27686_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram19_run0 0 0 1 10 (62096059921958) true).map Grid.toRows)
private def box27686_2_gram19_right : Option (Grid 12) := box27686_2_gram19_rightRows.map Grid.ofRows
private theorem box27686_2_gram19_right_eq : splitChild? row27686Orientation.signs box27686_2_gram19_run0 0 0 1 10 (62096059921958) true = box27686_2_gram19_right := by decide +kernel

private def box27686_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram19_left.bind (run row27686Orientation.signs 14 0x73a88793a341734198314391a47171a49173a471734171a4a174a451))).map Grid.toRows)
private def box27686_2_gram20_run0 : Option (Grid 12) := box27686_2_gram20_run0Rows.map Grid.ofRows
private theorem box27686_2_gram20_run0_eq : (box27686_2_gram19_left.bind (run row27686Orientation.signs 14 0x73a88793a341734198314391a47171a49173a471734171a4a174a451)) = box27686_2_gram20_run0 := by decide +kernel

private theorem box27686_2_gram20_run : box27686_2_gram19_left.bind (run row27686Orientation.signs 14 0x73a88793a341734198314391a47171a49173a471734171a4a174a451) = box27686_2_gram20_run0 :=
  box27686_2_gram20_run0_eq

def box27686_2_gram20 : Tree 12 := .close 14 0x73a88793a341734198314391a47171a49173a471734171a4a174a451
private theorem box27686_2_gram20_checked : box27686_2_gram20.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram19_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram20_run (by decide +kernel)

private def box27686_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram19_right.bind (run row27686Orientation.signs 2 0xa974a471))).map Grid.toRows)
private def box27686_2_gram21_run0 : Option (Grid 12) := box27686_2_gram21_run0Rows.map Grid.ofRows
private theorem box27686_2_gram21_run0_eq : (box27686_2_gram19_right.bind (run row27686Orientation.signs 2 0xa974a471)) = box27686_2_gram21_run0 := by decide +kernel

private theorem box27686_2_gram21_run : box27686_2_gram19_right.bind (run row27686Orientation.signs 2 0xa974a471) = box27686_2_gram21_run0 :=
  box27686_2_gram21_run0_eq

private def box27686_2_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram21_run0 0 0 3 7 (-62523397284809) false).map Grid.toRows)
private def box27686_2_gram21_left : Option (Grid 12) := box27686_2_gram21_leftRows.map Grid.ofRows
private theorem box27686_2_gram21_left_eq : splitChild? row27686Orientation.signs box27686_2_gram21_run0 0 0 3 7 (-62523397284809) false = box27686_2_gram21_left := by decide +kernel

private def box27686_2_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram21_run0 0 0 3 7 (-62523397284809) true).map Grid.toRows)
private def box27686_2_gram21_right : Option (Grid 12) := box27686_2_gram21_rightRows.map Grid.ofRows
private theorem box27686_2_gram21_right_eq : splitChild? row27686Orientation.signs box27686_2_gram21_run0 0 0 3 7 (-62523397284809) true = box27686_2_gram21_right := by decide +kernel

private def box27686_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram21_left.bind (run row27686Orientation.signs 7 0x73a88793a3417341439198319173))).map Grid.toRows)
private def box27686_2_gram22_run0 : Option (Grid 12) := box27686_2_gram22_run0Rows.map Grid.ofRows
private theorem box27686_2_gram22_run0_eq : (box27686_2_gram21_left.bind (run row27686Orientation.signs 7 0x73a88793a3417341439198319173)) = box27686_2_gram22_run0 := by decide +kernel

private theorem box27686_2_gram22_run : box27686_2_gram21_left.bind (run row27686Orientation.signs 7 0x73a88793a3417341439198319173) = box27686_2_gram22_run0 :=
  box27686_2_gram22_run0_eq

def box27686_2_gram22 : Tree 12 := .close 7 0x73a88793a3417341439198319173
private theorem box27686_2_gram22_checked : box27686_2_gram22.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram21_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram22_run (by decide +kernel)

private def box27686_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram21_right.bind (run row27686Orientation.signs 2 0x97407031))).map Grid.toRows)
private def box27686_2_gram23_run0 : Option (Grid 12) := box27686_2_gram23_run0Rows.map Grid.ofRows
private theorem box27686_2_gram23_run0_eq : (box27686_2_gram21_right.bind (run row27686Orientation.signs 2 0x97407031)) = box27686_2_gram23_run0 := by decide +kernel

private theorem box27686_2_gram23_run : box27686_2_gram21_right.bind (run row27686Orientation.signs 2 0x97407031) = box27686_2_gram23_run0 :=
  box27686_2_gram23_run0_eq

private def box27686_2_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram23_run0 0 0 1 7 (-180634374152753) false).map Grid.toRows)
private def box27686_2_gram23_left : Option (Grid 12) := box27686_2_gram23_leftRows.map Grid.ofRows
private theorem box27686_2_gram23_left_eq : splitChild? row27686Orientation.signs box27686_2_gram23_run0 0 0 1 7 (-180634374152753) false = box27686_2_gram23_left := by decide +kernel

private def box27686_2_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram23_run0 0 0 1 7 (-180634374152753) true).map Grid.toRows)
private def box27686_2_gram23_right : Option (Grid 12) := box27686_2_gram23_rightRows.map Grid.ofRows
private theorem box27686_2_gram23_right_eq : splitChild? row27686Orientation.signs box27686_2_gram23_run0 0 0 1 7 (-180634374152753) true = box27686_2_gram23_right := by decide +kernel

private def box27686_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram23_left.bind (run row27686Orientation.signs 32 0xa097a054a983a08390735073a9725471a2719271a251a341a04192317031403198214370917097409140923071302130321021a792739073a471827132717031))).map Grid.toRows)
private def box27686_2_gram24_run0 : Option (Grid 12) := box27686_2_gram24_run0Rows.map Grid.ofRows
private theorem box27686_2_gram24_run0_eq : (box27686_2_gram23_left.bind (run row27686Orientation.signs 32 0xa097a054a983a08390735073a9725471a2719271a251a341a04192317031403198214370917097409140923071302130321021a792739073a471827132717031)) = box27686_2_gram24_run0 := by decide +kernel

private theorem box27686_2_gram24_run : box27686_2_gram23_left.bind (run row27686Orientation.signs 32 0xa097a054a983a08390735073a9725471a2719271a251a341a04192317031403198214370917097409140923071302130321021a792739073a471827132717031) = box27686_2_gram24_run0 :=
  box27686_2_gram24_run0_eq

def box27686_2_gram24 : Tree 12 := .close 32 0xa097a054a983a08390735073a9725471a2719271a251a341a04192317031403198214370917097409140923071302130321021a792739073a471827132717031
private theorem box27686_2_gram24_checked : box27686_2_gram24.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram23_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram24_run (by decide +kernel)

private def box27686_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram23_right.bind (run row27686Orientation.signs 10 0xa197a983a341983197409173a971a47143717031))).map Grid.toRows)
private def box27686_2_gram25_run0 : Option (Grid 12) := box27686_2_gram25_run0Rows.map Grid.ofRows
private theorem box27686_2_gram25_run0_eq : (box27686_2_gram23_right.bind (run row27686Orientation.signs 10 0xa197a983a341983197409173a971a47143717031)) = box27686_2_gram25_run0 := by decide +kernel

private theorem box27686_2_gram25_run : box27686_2_gram23_right.bind (run row27686Orientation.signs 10 0xa197a983a341983197409173a971a47143717031) = box27686_2_gram25_run0 :=
  box27686_2_gram25_run0_eq

def box27686_2_gram25 : Tree 12 := .close 10 0xa197a983a341983197409173a971a47143717031
private theorem box27686_2_gram25_checked : box27686_2_gram25.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram23_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram25_run (by decide +kernel)

def box27686_2_gram23 : Tree 12 := .split 2 0x97407031 1 7 (-180634374152753) box27686_2_gram24 box27686_2_gram25
private theorem box27686_2_gram23_checked : box27686_2_gram23.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram21_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram23_run box27686_2_gram23_left_eq box27686_2_gram23_right_eq box27686_2_gram24_checked box27686_2_gram25_checked

def box27686_2_gram21 : Tree 12 := .split 2 0xa974a471 3 7 (-62523397284809) box27686_2_gram22 box27686_2_gram23
private theorem box27686_2_gram21_checked : box27686_2_gram21.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram19_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram21_run box27686_2_gram21_left_eq box27686_2_gram21_right_eq box27686_2_gram22_checked box27686_2_gram23_checked

def box27686_2_gram19 : Tree 12 := .split 6 0x439191745471974075417031 1 10 (62096059921958) box27686_2_gram20 box27686_2_gram21
private theorem box27686_2_gram19_checked : box27686_2_gram19.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram18_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram19_run box27686_2_gram19_left_eq box27686_2_gram19_right_eq box27686_2_gram20_checked box27686_2_gram21_checked

private def box27686_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram18_right.bind (run row27686Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27686_2_gram26_run0 : Option (Grid 12) := box27686_2_gram26_run0Rows.map Grid.ofRows
private theorem box27686_2_gram26_run0_eq : (box27686_2_gram18_right.bind (run row27686Orientation.signs 1 0x5471)) = box27686_2_gram26_run0 := by decide +kernel

private theorem box27686_2_gram26_run : box27686_2_gram18_right.bind (run row27686Orientation.signs 1 0x5471) = box27686_2_gram26_run0 :=
  box27686_2_gram26_run0_eq

private def box27686_2_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram26_run0 0 0 1 10 (62096059921958) false).map Grid.toRows)
private def box27686_2_gram26_left : Option (Grid 12) := box27686_2_gram26_leftRows.map Grid.ofRows
private theorem box27686_2_gram26_left_eq : splitChild? row27686Orientation.signs box27686_2_gram26_run0 0 0 1 10 (62096059921958) false = box27686_2_gram26_left := by decide +kernel

private def box27686_2_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram26_run0 0 0 1 10 (62096059921958) true).map Grid.toRows)
private def box27686_2_gram26_right : Option (Grid 12) := box27686_2_gram26_rightRows.map Grid.ofRows
private theorem box27686_2_gram26_right_eq : splitChild? row27686Orientation.signs box27686_2_gram26_run0 0 0 1 10 (62096059921958) true = box27686_2_gram26_right := by decide +kernel

private def box27686_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram26_left.bind (run row27686Orientation.signs 3 0x437575a154a1))).map Grid.toRows)
private def box27686_2_gram27_run0 : Option (Grid 12) := box27686_2_gram27_run0Rows.map Grid.ofRows
private theorem box27686_2_gram27_run0_eq : (box27686_2_gram26_left.bind (run row27686Orientation.signs 3 0x437575a154a1)) = box27686_2_gram27_run0 := by decide +kernel

private theorem box27686_2_gram27_run : box27686_2_gram26_left.bind (run row27686Orientation.signs 3 0x437575a154a1) = box27686_2_gram27_run0 :=
  box27686_2_gram27_run0_eq

private def box27686_2_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram27_run0 0 0 1 7 (-133219048460435) false).map Grid.toRows)
private def box27686_2_gram27_left : Option (Grid 12) := box27686_2_gram27_leftRows.map Grid.ofRows
private theorem box27686_2_gram27_left_eq : splitChild? row27686Orientation.signs box27686_2_gram27_run0 0 0 1 7 (-133219048460435) false = box27686_2_gram27_left := by decide +kernel

private def box27686_2_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram27_run0 0 0 1 7 (-133219048460435) true).map Grid.toRows)
private def box27686_2_gram27_right : Option (Grid 12) := box27686_2_gram27_rightRows.map Grid.ofRows
private theorem box27686_2_gram27_right_eq : splitChild? row27686Orientation.signs box27686_2_gram27_run0 0 0 1 7 (-133219048460435) true = box27686_2_gram27_right := by decide +kernel

private def box27686_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram27_left.bind (run row27686Orientation.signs 3 0x417343717341))).map Grid.toRows)
private def box27686_2_gram28_run0 : Option (Grid 12) := box27686_2_gram28_run0Rows.map Grid.ofRows
private theorem box27686_2_gram28_run0_eq : (box27686_2_gram27_left.bind (run row27686Orientation.signs 3 0x417343717341)) = box27686_2_gram28_run0 := by decide +kernel

private theorem box27686_2_gram28_run : box27686_2_gram27_left.bind (run row27686Orientation.signs 3 0x417343717341) = box27686_2_gram28_run0 :=
  box27686_2_gram28_run0_eq

def box27686_2_gram28 : Tree 12 := .close 3 0x417343717341
private theorem box27686_2_gram28_checked : box27686_2_gram28.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram27_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram28_run (by decide +kernel)

private def box27686_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram27_right.bind (run row27686Orientation.signs 3 0x714343717341))).map Grid.toRows)
private def box27686_2_gram29_run0 : Option (Grid 12) := box27686_2_gram29_run0Rows.map Grid.ofRows
private theorem box27686_2_gram29_run0_eq : (box27686_2_gram27_right.bind (run row27686Orientation.signs 3 0x714343717341)) = box27686_2_gram29_run0 := by decide +kernel

private theorem box27686_2_gram29_run : box27686_2_gram27_right.bind (run row27686Orientation.signs 3 0x714343717341) = box27686_2_gram29_run0 :=
  box27686_2_gram29_run0_eq

def box27686_2_gram29 : Tree 12 := .close 3 0x714343717341
private theorem box27686_2_gram29_checked : box27686_2_gram29.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram27_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram29_run (by decide +kernel)

def box27686_2_gram27 : Tree 12 := .split 3 0x437575a154a1 1 7 (-133219048460435) box27686_2_gram28 box27686_2_gram29
private theorem box27686_2_gram27_checked : box27686_2_gram27.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram26_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram27_run box27686_2_gram27_left_eq box27686_2_gram27_right_eq box27686_2_gram28_checked box27686_2_gram29_checked

private def box27686_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram26_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_2_gram30_run0 : Option (Grid 12) := box27686_2_gram30_run0Rows.map Grid.ofRows
private theorem box27686_2_gram30_run0_eq : (box27686_2_gram26_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_2_gram30_run0 := by decide +kernel

private theorem box27686_2_gram30_run : box27686_2_gram26_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_2_gram30_run0 :=
  box27686_2_gram30_run0_eq

private def box27686_2_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram30_run0 0 0 1 7 (-133219048460435) false).map Grid.toRows)
private def box27686_2_gram30_left : Option (Grid 12) := box27686_2_gram30_leftRows.map Grid.ofRows
private theorem box27686_2_gram30_left_eq : splitChild? row27686Orientation.signs box27686_2_gram30_run0 0 0 1 7 (-133219048460435) false = box27686_2_gram30_left := by decide +kernel

private def box27686_2_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram30_run0 0 0 1 7 (-133219048460435) true).map Grid.toRows)
private def box27686_2_gram30_right : Option (Grid 12) := box27686_2_gram30_rightRows.map Grid.ofRows
private theorem box27686_2_gram30_right_eq : splitChild? row27686Orientation.signs box27686_2_gram30_run0 0 0 1 7 (-133219048460435) true = box27686_2_gram30_right := by decide +kernel

private def box27686_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram30_left.bind (run row27686Orientation.signs 3 0x417343717341))).map Grid.toRows)
private def box27686_2_gram31_run0 : Option (Grid 12) := box27686_2_gram31_run0Rows.map Grid.ofRows
private theorem box27686_2_gram31_run0_eq : (box27686_2_gram30_left.bind (run row27686Orientation.signs 3 0x417343717341)) = box27686_2_gram31_run0 := by decide +kernel

private theorem box27686_2_gram31_run : box27686_2_gram30_left.bind (run row27686Orientation.signs 3 0x417343717341) = box27686_2_gram31_run0 :=
  box27686_2_gram31_run0_eq

def box27686_2_gram31 : Tree 12 := .close 3 0x417343717341
private theorem box27686_2_gram31_checked : box27686_2_gram31.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram30_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram31_run (by decide +kernel)

private def box27686_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram30_right.bind (run row27686Orientation.signs 3 0x7341437575a1))).map Grid.toRows)
private def box27686_2_gram32_run0 : Option (Grid 12) := box27686_2_gram32_run0Rows.map Grid.ofRows
private theorem box27686_2_gram32_run0_eq : (box27686_2_gram30_right.bind (run row27686Orientation.signs 3 0x7341437575a1)) = box27686_2_gram32_run0 := by decide +kernel

private theorem box27686_2_gram32_run : box27686_2_gram30_right.bind (run row27686Orientation.signs 3 0x7341437575a1) = box27686_2_gram32_run0 :=
  box27686_2_gram32_run0_eq

def box27686_2_gram32 : Tree 12 := .close 3 0x7341437575a1
private theorem box27686_2_gram32_checked : box27686_2_gram32.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram30_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram32_run (by decide +kernel)

def box27686_2_gram30 : Tree 12 := .split 4 0x437575a154a1a471 1 7 (-133219048460435) box27686_2_gram31 box27686_2_gram32
private theorem box27686_2_gram30_checked : box27686_2_gram30.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram26_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram30_run box27686_2_gram30_left_eq box27686_2_gram30_right_eq box27686_2_gram31_checked box27686_2_gram32_checked

def box27686_2_gram26 : Tree 12 := .split 1 0x5471 1 10 (62096059921958) box27686_2_gram27 box27686_2_gram30
private theorem box27686_2_gram26_checked : box27686_2_gram26.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram18_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram26_run box27686_2_gram26_left_eq box27686_2_gram26_right_eq box27686_2_gram27_checked box27686_2_gram30_checked

def box27686_2_gram18 : Tree 12 := .split 0 0x0 1 7 (-156926711306594) box27686_2_gram19 box27686_2_gram26
private theorem box27686_2_gram18_checked : box27686_2_gram18.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram17_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram18_run box27686_2_gram18_left_eq box27686_2_gram18_right_eq box27686_2_gram19_checked box27686_2_gram26_checked

private theorem box27686_2_gram33_run : box27686_2_gram17_right.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram17_right :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram17_right

private def box27686_2_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram17_right 0 0 1 7 (-156926711306594) false).map Grid.toRows)
private def box27686_2_gram33_left : Option (Grid 12) := box27686_2_gram33_leftRows.map Grid.ofRows
private theorem box27686_2_gram33_left_eq : splitChild? row27686Orientation.signs box27686_2_gram17_right 0 0 1 7 (-156926711306594) false = box27686_2_gram33_left := by decide +kernel

private def box27686_2_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram17_right 0 0 1 7 (-156926711306594) true).map Grid.toRows)
private def box27686_2_gram33_right : Option (Grid 12) := box27686_2_gram33_rightRows.map Grid.ofRows
private theorem box27686_2_gram33_right_eq : splitChild? row27686Orientation.signs box27686_2_gram17_right 0 0 1 7 (-156926711306594) true = box27686_2_gram33_right := by decide +kernel

private def box27686_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram33_left.bind (run row27686Orientation.signs 5 0x97405471327175417041))).map Grid.toRows)
private def box27686_2_gram34_run0 : Option (Grid 12) := box27686_2_gram34_run0Rows.map Grid.ofRows
private theorem box27686_2_gram34_run0_eq : (box27686_2_gram33_left.bind (run row27686Orientation.signs 5 0x97405471327175417041)) = box27686_2_gram34_run0 := by decide +kernel

private theorem box27686_2_gram34_run : box27686_2_gram33_left.bind (run row27686Orientation.signs 5 0x97405471327175417041) = box27686_2_gram34_run0 :=
  box27686_2_gram34_run0_eq

private def box27686_2_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram34_run0 0 0 1 10 (62096059921958) false).map Grid.toRows)
private def box27686_2_gram34_left : Option (Grid 12) := box27686_2_gram34_leftRows.map Grid.ofRows
private theorem box27686_2_gram34_left_eq : splitChild? row27686Orientation.signs box27686_2_gram34_run0 0 0 1 10 (62096059921958) false = box27686_2_gram34_left := by decide +kernel

private def box27686_2_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram34_run0 0 0 1 10 (62096059921958) true).map Grid.toRows)
private def box27686_2_gram34_right : Option (Grid 12) := box27686_2_gram34_rightRows.map Grid.ofRows
private theorem box27686_2_gram34_right_eq : splitChild? row27686Orientation.signs box27686_2_gram34_run0 0 0 1 10 (62096059921958) true = box27686_2_gram34_right := by decide +kernel

private def box27686_2_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram34_left.bind (run row27686Orientation.signs 32 0x639771a4a174a47171a4a1749174765375a1a471703196706370609771a4a174907376536352a47152a771a4a174a471a2716320321021a7609771a4a174765375a1a451))).map Grid.toRows)
private def box27686_2_gram35_run0 : Option (Grid 12) := box27686_2_gram35_run0Rows.map Grid.ofRows
private theorem box27686_2_gram35_run0_eq : (box27686_2_gram34_left.bind (run row27686Orientation.signs 32 0x639771a4a174a47171a4a1749174765375a1a471703196706370609771a4a174907376536352a47152a771a4a174a471a2716320321021a7609771a4a174765375a1a451)) = box27686_2_gram35_run0 := by decide +kernel

private def box27686_2_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram35_run0.bind (run row27686Orientation.signs 2 0x639771a4))).map Grid.toRows)
private def box27686_2_gram35_run32 : Option (Grid 12) := box27686_2_gram35_run32Rows.map Grid.ofRows
private theorem box27686_2_gram35_run32_eq : (box27686_2_gram35_run0.bind (run row27686Orientation.signs 2 0x639771a4)) = box27686_2_gram35_run32 := by decide +kernel

private theorem box27686_2_gram35_run : box27686_2_gram34_left.bind (run row27686Orientation.signs 34 0x639771a4a174a47171a4a1749174765375a1a471703196706370609771a4a174907376536352a47152a771a4a174a471a2716320321021a7609771a4a174765375a1a451) = box27686_2_gram35_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x639771a4a174a47171a4a1749174765375a1a471703196706370609771a4a174907376536352a47152a771a4a174a471a2716320321021a7609771a4a174765375a1a451 box27686_2_gram35_run0_eq (box27686_2_gram35_run32_eq)

private def box27686_2_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram35_run32 0 0 3 7 (-14002409233223) false).map Grid.toRows)
private def box27686_2_gram35_left : Option (Grid 12) := box27686_2_gram35_leftRows.map Grid.ofRows
private theorem box27686_2_gram35_left_eq : splitChild? row27686Orientation.signs box27686_2_gram35_run32 0 0 3 7 (-14002409233223) false = box27686_2_gram35_left := by decide +kernel

private def box27686_2_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram35_run32 0 0 3 7 (-14002409233223) true).map Grid.toRows)
private def box27686_2_gram35_right : Option (Grid 12) := box27686_2_gram35_rightRows.map Grid.ofRows
private theorem box27686_2_gram35_right_eq : splitChild? row27686Orientation.signs box27686_2_gram35_run32 0 0 3 7 (-14002409233223) true = box27686_2_gram35_right := by decide +kernel

private def box27686_2_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram35_left.bind (run row27686Orientation.signs 28 0x73a88793a341983173a887939173a471a34198319740914071a4a17491739073a47170314031974071a4a1749073a4714371703143709740))).map Grid.toRows)
private def box27686_2_gram36_run0 : Option (Grid 12) := box27686_2_gram36_run0Rows.map Grid.ofRows
private theorem box27686_2_gram36_run0_eq : (box27686_2_gram35_left.bind (run row27686Orientation.signs 28 0x73a88793a341983173a887939173a471a34198319740914071a4a17491739073a47170314031974071a4a1749073a4714371703143709740)) = box27686_2_gram36_run0 := by decide +kernel

private theorem box27686_2_gram36_run : box27686_2_gram35_left.bind (run row27686Orientation.signs 28 0x73a88793a341983173a887939173a471a34198319740914071a4a17491739073a47170314031974071a4a1749073a4714371703143709740) = box27686_2_gram36_run0 :=
  box27686_2_gram36_run0_eq

def box27686_2_gram36 : Tree 12 := .close 28 0x73a88793a341983173a887939173a471a34198319740914071a4a17491739073a47170314031974071a4a1749073a4714371703143709740
private theorem box27686_2_gram36_checked : box27686_2_gram36.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram35_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram36_run (by decide +kernel)

private def box27686_2_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram35_right.bind (run row27686Orientation.signs 32 0x30a880a7a097a05487a380a38793a983a0839073507398637563a372a0727632a281a47154713271a251a3417031a97063704370974071302130321073a882a76397a174a05487938093967390735073986375637653a4715471a2713271a0717031a3215321637071302130321073a852a7639787939673986375637653a271a251a3215321637097402130321052a7639796736073765375a1a271a25170315321637097402130321052a7639771a4a974a17496736073765375a154a1a471a27170316370974021303210639771a4a1749673217390736073765375a1a4713271703163709740))).map Grid.toRows)
private def box27686_2_gram37_run0 : Option (Grid 12) := box27686_2_gram37_run0Rows.map Grid.ofRows
private theorem box27686_2_gram37_run0_eq : (box27686_2_gram35_right.bind (run row27686Orientation.signs 32 0x30a880a7a097a05487a380a38793a983a0839073507398637563a372a0727632a281a47154713271a251a3417031a97063704370974071302130321073a882a76397a174a05487938093967390735073986375637653a4715471a2713271a0717031a3215321637071302130321073a852a7639787939673986375637653a271a251a3215321637097402130321052a7639796736073765375a1a271a25170315321637097402130321052a7639771a4a974a17496736073765375a154a1a471a27170316370974021303210639771a4a1749673217390736073765375a1a4713271703163709740)) = box27686_2_gram37_run0 := by decide +kernel

private def box27686_2_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram37_run0.bind (run row27686Orientation.signs 32 0x30a880a7a097a05487a380a38793a983a0839073507398637563a372a0727632a281a47154713271a251a3417031a97063704370974071302130321073a882a76397a174a05487938093967390735073986375637653a4715471a2713271a0717031a3215321637071302130321073a852a7639787939673986375637653a271a251a3215321637097402130321052a7639796736073765375a1a271a25170315321637097402130))).map Grid.toRows)
private def box27686_2_gram37_run32 : Option (Grid 12) := box27686_2_gram37_run32Rows.map Grid.ofRows
private theorem box27686_2_gram37_run32_eq : (box27686_2_gram37_run0.bind (run row27686Orientation.signs 32 0x30a880a7a097a05487a380a38793a983a0839073507398637563a372a0727632a281a47154713271a251a3417031a97063704370974071302130321073a882a76397a174a05487938093967390735073986375637653a4715471a2713271a0717031a3215321637071302130321073a852a7639787939673986375637653a271a251a3215321637097402130321052a7639796736073765375a1a271a25170315321637097402130)) = box27686_2_gram37_run32 := by decide +kernel

private def box27686_2_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram37_run32.bind (run row27686Orientation.signs 32 0x30a880a7a097a05487a380a38793a983a0839073507398637563a372a0727632a281a47154713271a251a3417031a97063704370974071302130321073a882a76397a174a05487938093967390735073986375637653a4715471a2713271a0717031a32153216370))).map Grid.toRows)
private def box27686_2_gram37_run64 : Option (Grid 12) := box27686_2_gram37_run64Rows.map Grid.ofRows
private theorem box27686_2_gram37_run64_eq : (box27686_2_gram37_run32.bind (run row27686Orientation.signs 32 0x30a880a7a097a05487a380a38793a983a0839073507398637563a372a0727632a281a47154713271a251a3417031a97063704370974071302130321073a882a76397a174a05487938093967390735073986375637653a4715471a2713271a0717031a32153216370)) = box27686_2_gram37_run64 := by decide +kernel

private def box27686_2_gram37_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram37_run64.bind (run row27686Orientation.signs 20 0x30a880a7a097a05487a380a38793a983a0839073507398637563a372a0727632a281a47154713271))).map Grid.toRows)
private def box27686_2_gram37_run96 : Option (Grid 12) := box27686_2_gram37_run96Rows.map Grid.ofRows
private theorem box27686_2_gram37_run96_eq : (box27686_2_gram37_run64.bind (run row27686Orientation.signs 20 0x30a880a7a097a05487a380a38793a983a0839073507398637563a372a0727632a281a47154713271)) = box27686_2_gram37_run96 := by decide +kernel

private theorem box27686_2_gram37_run : box27686_2_gram35_right.bind (run row27686Orientation.signs 116 0x30a880a7a097a05487a380a38793a983a0839073507398637563a372a0727632a281a47154713271a251a3417031a97063704370974071302130321073a882a76397a174a05487938093967390735073986375637653a4715471a2713271a0717031a3215321637071302130321073a852a7639787939673986375637653a271a251a3215321637097402130321052a7639796736073765375a1a271a25170315321637097402130321052a7639771a4a974a17496736073765375a154a1a471a27170316370974021303210639771a4a1749673217390736073765375a1a4713271703163709740) = box27686_2_gram37_run96 :=
  run_from_eq row27686Orientation.signs 32 84 0x30a880a7a097a05487a380a38793a983a0839073507398637563a372a0727632a281a47154713271a251a3417031a97063704370974071302130321073a882a76397a174a05487938093967390735073986375637653a4715471a2713271a0717031a3215321637071302130321073a852a7639787939673986375637653a271a251a3215321637097402130321052a7639796736073765375a1a271a25170315321637097402130321052a7639771a4a974a17496736073765375a154a1a471a27170316370974021303210639771a4a1749673217390736073765375a1a4713271703163709740 box27686_2_gram37_run0_eq (run_from_eq row27686Orientation.signs 32 52 0x30a880a7a097a05487a380a38793a983a0839073507398637563a372a0727632a281a47154713271a251a3417031a97063704370974071302130321073a882a76397a174a05487938093967390735073986375637653a4715471a2713271a0717031a3215321637071302130321073a852a7639787939673986375637653a271a251a3215321637097402130321052a7639796736073765375a1a271a25170315321637097402130 box27686_2_gram37_run32_eq (run_from_eq row27686Orientation.signs 32 20 0x30a880a7a097a05487a380a38793a983a0839073507398637563a372a0727632a281a47154713271a251a3417031a97063704370974071302130321073a882a76397a174a05487938093967390735073986375637653a4715471a2713271a0717031a32153216370 box27686_2_gram37_run64_eq (box27686_2_gram37_run96_eq)))

def box27686_2_gram37 : Tree 12 := .close 116 0x30a880a7a097a05487a380a38793a983a0839073507398637563a372a0727632a281a47154713271a251a3417031a97063704370974071302130321073a882a76397a174a05487938093967390735073986375637653a4715471a2713271a0717031a3215321637071302130321073a852a7639787939673986375637653a271a251a3215321637097402130321052a7639796736073765375a1a271a25170315321637097402130321052a7639771a4a974a17496736073765375a154a1a471a27170316370974021303210639771a4a1749673217390736073765375a1a4713271703163709740
private theorem box27686_2_gram37_checked : box27686_2_gram37.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram35_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram37_run (by decide +kernel)

def box27686_2_gram35 : Tree 12 := .split 34 0x639771a4a174a47171a4a1749174765375a1a471703196706370609771a4a174907376536352a47152a771a4a174a471a2716320321021a7609771a4a174765375a1a451 3 7 (-14002409233223) box27686_2_gram36 box27686_2_gram37
private theorem box27686_2_gram35_checked : box27686_2_gram35.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram34_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram35_run box27686_2_gram35_left_eq box27686_2_gram35_right_eq box27686_2_gram36_checked box27686_2_gram37_checked

private def box27686_2_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram34_right.bind (run row27686Orientation.signs 1 0xa974))).map Grid.toRows)
private def box27686_2_gram38_run0 : Option (Grid 12) := box27686_2_gram38_run0Rows.map Grid.ofRows
private theorem box27686_2_gram38_run0_eq : (box27686_2_gram34_right.bind (run row27686Orientation.signs 1 0xa974)) = box27686_2_gram38_run0 := by decide +kernel

private theorem box27686_2_gram38_run : box27686_2_gram34_right.bind (run row27686Orientation.signs 1 0xa974) = box27686_2_gram38_run0 :=
  box27686_2_gram38_run0_eq

private def box27686_2_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram38_run0 0 0 3 7 (-14002409233223) false).map Grid.toRows)
private def box27686_2_gram38_left : Option (Grid 12) := box27686_2_gram38_leftRows.map Grid.ofRows
private theorem box27686_2_gram38_left_eq : splitChild? row27686Orientation.signs box27686_2_gram38_run0 0 0 3 7 (-14002409233223) false = box27686_2_gram38_left := by decide +kernel

private def box27686_2_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram38_run0 0 0 3 7 (-14002409233223) true).map Grid.toRows)
private def box27686_2_gram38_right : Option (Grid 12) := box27686_2_gram38_rightRows.map Grid.ofRows
private theorem box27686_2_gram38_right_eq : splitChild? row27686Orientation.signs box27686_2_gram38_run0 0 0 3 7 (-14002409233223) true = box27686_2_gram38_right := by decide +kernel

private def box27686_2_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram38_left.bind (run row27686Orientation.signs 3 0x437097407031))).map Grid.toRows)
private def box27686_2_gram39_run0 : Option (Grid 12) := box27686_2_gram39_run0Rows.map Grid.ofRows
private theorem box27686_2_gram39_run0_eq : (box27686_2_gram38_left.bind (run row27686Orientation.signs 3 0x437097407031)) = box27686_2_gram39_run0 := by decide +kernel

private theorem box27686_2_gram39_run : box27686_2_gram38_left.bind (run row27686Orientation.signs 3 0x437097407031) = box27686_2_gram39_run0 :=
  box27686_2_gram39_run0_eq

private def box27686_2_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram39_run0 0 0 1 10 (85803722768117) false).map Grid.toRows)
private def box27686_2_gram39_left : Option (Grid 12) := box27686_2_gram39_leftRows.map Grid.ofRows
private theorem box27686_2_gram39_left_eq : splitChild? row27686Orientation.signs box27686_2_gram39_run0 0 0 1 10 (85803722768117) false = box27686_2_gram39_left := by decide +kernel

private def box27686_2_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram39_run0 0 0 1 10 (85803722768117) true).map Grid.toRows)
private def box27686_2_gram39_right : Option (Grid 12) := box27686_2_gram39_rightRows.map Grid.ofRows
private theorem box27686_2_gram39_right_eq : splitChild? row27686Orientation.signs box27686_2_gram39_run0 0 0 1 10 (85803722768117) true = box27686_2_gram39_right := by decide +kernel

private theorem box27686_2_gram40_run : box27686_2_gram39_left.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram39_left :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram39_left

private def box27686_2_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram39_left 0 0 1 7 (-179536962654352) false).map Grid.toRows)
private def box27686_2_gram40_left : Option (Grid 12) := box27686_2_gram40_leftRows.map Grid.ofRows
private theorem box27686_2_gram40_left_eq : splitChild? row27686Orientation.signs box27686_2_gram39_left 0 0 1 7 (-179536962654352) false = box27686_2_gram40_left := by decide +kernel

private def box27686_2_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram39_left 0 0 1 7 (-179536962654352) true).map Grid.toRows)
private def box27686_2_gram40_right : Option (Grid 12) := box27686_2_gram40_rightRows.map Grid.ofRows
private theorem box27686_2_gram40_right_eq : splitChild? row27686Orientation.signs box27686_2_gram39_left 0 0 1 7 (-179536962654352) true = box27686_2_gram40_right := by decide +kernel

private def box27686_2_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram40_left.bind (run row27686Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27686_2_gram41_run0 : Option (Grid 12) := box27686_2_gram41_run0Rows.map Grid.ofRows
private theorem box27686_2_gram41_run0_eq : (box27686_2_gram40_left.bind (run row27686Orientation.signs 2 0x31203271)) = box27686_2_gram41_run0 := by decide +kernel

private theorem box27686_2_gram41_run : box27686_2_gram40_left.bind (run row27686Orientation.signs 2 0x31203271) = box27686_2_gram41_run0 :=
  box27686_2_gram41_run0_eq

def box27686_2_gram41 : Tree 12 := .close 2 0x31203271
private theorem box27686_2_gram41_checked : box27686_2_gram41.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram40_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram41_run (by decide +kernel)

private def box27686_2_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram40_right.bind (run row27686Orientation.signs 15 0xa09790a4a094a983a083a341a041983197409140a97491739073a4717031))).map Grid.toRows)
private def box27686_2_gram42_run0 : Option (Grid 12) := box27686_2_gram42_run0Rows.map Grid.ofRows
private theorem box27686_2_gram42_run0_eq : (box27686_2_gram40_right.bind (run row27686Orientation.signs 15 0xa09790a4a094a983a083a341a041983197409140a97491739073a4717031)) = box27686_2_gram42_run0 := by decide +kernel

private theorem box27686_2_gram42_run : box27686_2_gram40_right.bind (run row27686Orientation.signs 15 0xa09790a4a094a983a083a341a041983197409140a97491739073a4717031) = box27686_2_gram42_run0 :=
  box27686_2_gram42_run0_eq

def box27686_2_gram42 : Tree 12 := .close 15 0xa09790a4a094a983a083a341a041983197409140a97491739073a4717031
private theorem box27686_2_gram42_checked : box27686_2_gram42.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram40_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram42_run (by decide +kernel)

def box27686_2_gram40 : Tree 12 := .split 0 0x0 1 7 (-179536962654352) box27686_2_gram41 box27686_2_gram42
private theorem box27686_2_gram40_checked : box27686_2_gram40.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram39_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram40_run box27686_2_gram40_left_eq box27686_2_gram40_right_eq box27686_2_gram41_checked box27686_2_gram42_checked

private def box27686_2_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram39_right.bind (run row27686Orientation.signs 2 0x321021a7))).map Grid.toRows)
private def box27686_2_gram43_run0 : Option (Grid 12) := box27686_2_gram43_run0Rows.map Grid.ofRows
private theorem box27686_2_gram43_run0_eq : (box27686_2_gram39_right.bind (run row27686Orientation.signs 2 0x321021a7)) = box27686_2_gram43_run0 := by decide +kernel

private theorem box27686_2_gram43_run : box27686_2_gram39_right.bind (run row27686Orientation.signs 2 0x321021a7) = box27686_2_gram43_run0 :=
  box27686_2_gram43_run0_eq

private def box27686_2_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram43_run0 0 0 1 7 (-179536962654352) false).map Grid.toRows)
private def box27686_2_gram43_left : Option (Grid 12) := box27686_2_gram43_leftRows.map Grid.ofRows
private theorem box27686_2_gram43_left_eq : splitChild? row27686Orientation.signs box27686_2_gram43_run0 0 0 1 7 (-179536962654352) false = box27686_2_gram43_left := by decide +kernel

private def box27686_2_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram43_run0 0 0 1 7 (-179536962654352) true).map Grid.toRows)
private def box27686_2_gram43_right : Option (Grid 12) := box27686_2_gram43_rightRows.map Grid.ofRows
private theorem box27686_2_gram43_right_eq : splitChild? row27686Orientation.signs box27686_2_gram43_run0 0 0 1 7 (-179536962654352) true = box27686_2_gram43_right := by decide +kernel

private def box27686_2_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram43_left.bind (run row27686Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27686_2_gram44_run0 : Option (Grid 12) := box27686_2_gram44_run0Rows.map Grid.ofRows
private theorem box27686_2_gram44_run0_eq : (box27686_2_gram43_left.bind (run row27686Orientation.signs 3 0x321021733271)) = box27686_2_gram44_run0 := by decide +kernel

private theorem box27686_2_gram44_run : box27686_2_gram43_left.bind (run row27686Orientation.signs 3 0x321021733271) = box27686_2_gram44_run0 :=
  box27686_2_gram44_run0_eq

def box27686_2_gram44 : Tree 12 := .close 3 0x321021733271
private theorem box27686_2_gram44_checked : box27686_2_gram44.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram43_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram44_run (by decide +kernel)

private def box27686_2_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram43_right.bind (run row27686Orientation.signs 11 0xa094a983a0839073a341a041983140319173a4714371))).map Grid.toRows)
private def box27686_2_gram45_run0 : Option (Grid 12) := box27686_2_gram45_run0Rows.map Grid.ofRows
private theorem box27686_2_gram45_run0_eq : (box27686_2_gram43_right.bind (run row27686Orientation.signs 11 0xa094a983a0839073a341a041983140319173a4714371)) = box27686_2_gram45_run0 := by decide +kernel

private theorem box27686_2_gram45_run : box27686_2_gram43_right.bind (run row27686Orientation.signs 11 0xa094a983a0839073a341a041983140319173a4714371) = box27686_2_gram45_run0 :=
  box27686_2_gram45_run0_eq

def box27686_2_gram45 : Tree 12 := .close 11 0xa094a983a0839073a341a041983140319173a4714371
private theorem box27686_2_gram45_checked : box27686_2_gram45.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram43_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram45_run (by decide +kernel)

def box27686_2_gram43 : Tree 12 := .split 2 0x321021a7 1 7 (-179536962654352) box27686_2_gram44 box27686_2_gram45
private theorem box27686_2_gram43_checked : box27686_2_gram43.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram39_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram43_run box27686_2_gram43_left_eq box27686_2_gram43_right_eq box27686_2_gram44_checked box27686_2_gram45_checked

def box27686_2_gram39 : Tree 12 := .split 3 0x437097407031 1 10 (85803722768117) box27686_2_gram40 box27686_2_gram43
private theorem box27686_2_gram39_checked : box27686_2_gram39.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram38_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram39_run box27686_2_gram39_left_eq box27686_2_gram39_right_eq box27686_2_gram40_checked box27686_2_gram43_checked

private def box27686_2_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram38_right.bind (run row27686Orientation.signs 11 0x703143709740713090735073a4717031713070317130))).map Grid.toRows)
private def box27686_2_gram46_run0 : Option (Grid 12) := box27686_2_gram46_run0Rows.map Grid.ofRows
private theorem box27686_2_gram46_run0_eq : (box27686_2_gram38_right.bind (run row27686Orientation.signs 11 0x703143709740713090735073a4717031713070317130)) = box27686_2_gram46_run0 := by decide +kernel

private theorem box27686_2_gram46_run : box27686_2_gram38_right.bind (run row27686Orientation.signs 11 0x703143709740713090735073a4717031713070317130) = box27686_2_gram46_run0 :=
  box27686_2_gram46_run0_eq

private def box27686_2_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram46_run0 0 0 1 10 (85803722768117) false).map Grid.toRows)
private def box27686_2_gram46_left : Option (Grid 12) := box27686_2_gram46_leftRows.map Grid.ofRows
private theorem box27686_2_gram46_left_eq : splitChild? row27686Orientation.signs box27686_2_gram46_run0 0 0 1 10 (85803722768117) false = box27686_2_gram46_left := by decide +kernel

private def box27686_2_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram46_run0 0 0 1 10 (85803722768117) true).map Grid.toRows)
private def box27686_2_gram46_right : Option (Grid 12) := box27686_2_gram46_rightRows.map Grid.ofRows
private theorem box27686_2_gram46_right_eq : splitChild? row27686Orientation.signs box27686_2_gram46_run0 0 0 1 10 (85803722768117) true = box27686_2_gram46_right := by decide +kernel

private def box27686_2_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram46_left.bind (run row27686Orientation.signs 10 0xa983a341a970987087a380a3a073a471a051a341))).map Grid.toRows)
private def box27686_2_gram47_run0 : Option (Grid 12) := box27686_2_gram47_run0Rows.map Grid.ofRows
private theorem box27686_2_gram47_run0_eq : (box27686_2_gram46_left.bind (run row27686Orientation.signs 10 0xa983a341a970987087a380a3a073a471a051a341)) = box27686_2_gram47_run0 := by decide +kernel

private theorem box27686_2_gram47_run : box27686_2_gram46_left.bind (run row27686Orientation.signs 10 0xa983a341a970987087a380a3a073a471a051a341) = box27686_2_gram47_run0 :=
  box27686_2_gram47_run0_eq

def box27686_2_gram47 : Tree 12 := .close 10 0xa983a341a970987087a380a3a073a471a051a341
private theorem box27686_2_gram47_checked : box27686_2_gram47.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram46_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram47_run (by decide +kernel)

private def box27686_2_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram46_right.bind (run row27686Orientation.signs 22 0xa097a094a983a083a341a490987080a9a9838073a051a0415041a970987087a380a3a07354a1a471a051a341))).map Grid.toRows)
private def box27686_2_gram48_run0 : Option (Grid 12) := box27686_2_gram48_run0Rows.map Grid.ofRows
private theorem box27686_2_gram48_run0_eq : (box27686_2_gram46_right.bind (run row27686Orientation.signs 22 0xa097a094a983a083a341a490987080a9a9838073a051a0415041a970987087a380a3a07354a1a471a051a341)) = box27686_2_gram48_run0 := by decide +kernel

private theorem box27686_2_gram48_run : box27686_2_gram46_right.bind (run row27686Orientation.signs 22 0xa097a094a983a083a341a490987080a9a9838073a051a0415041a970987087a380a3a07354a1a471a051a341) = box27686_2_gram48_run0 :=
  box27686_2_gram48_run0_eq

def box27686_2_gram48 : Tree 12 := .close 22 0xa097a094a983a083a341a490987080a9a9838073a051a0415041a970987087a380a3a07354a1a471a051a341
private theorem box27686_2_gram48_checked : box27686_2_gram48.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram46_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram48_run (by decide +kernel)

def box27686_2_gram46 : Tree 12 := .split 11 0x703143709740713090735073a4717031713070317130 1 10 (85803722768117) box27686_2_gram47 box27686_2_gram48
private theorem box27686_2_gram46_checked : box27686_2_gram46.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram38_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram46_run box27686_2_gram46_left_eq box27686_2_gram46_right_eq box27686_2_gram47_checked box27686_2_gram48_checked

def box27686_2_gram38 : Tree 12 := .split 1 0xa974 3 7 (-14002409233223) box27686_2_gram39 box27686_2_gram46
private theorem box27686_2_gram38_checked : box27686_2_gram38.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram34_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram38_run box27686_2_gram38_left_eq box27686_2_gram38_right_eq box27686_2_gram39_checked box27686_2_gram46_checked

def box27686_2_gram34 : Tree 12 := .split 5 0x97405471327175417041 1 10 (62096059921958) box27686_2_gram35 box27686_2_gram38
private theorem box27686_2_gram34_checked : box27686_2_gram34.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram33_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram34_run box27686_2_gram34_left_eq box27686_2_gram34_right_eq box27686_2_gram35_checked box27686_2_gram38_checked

private theorem box27686_2_gram49_run : box27686_2_gram33_right.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram33_right :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram33_right

private def box27686_2_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram33_right 0 0 1 10 (62096059921958) false).map Grid.toRows)
private def box27686_2_gram49_left : Option (Grid 12) := box27686_2_gram49_leftRows.map Grid.ofRows
private theorem box27686_2_gram49_left_eq : splitChild? row27686Orientation.signs box27686_2_gram33_right 0 0 1 10 (62096059921958) false = box27686_2_gram49_left := by decide +kernel

private def box27686_2_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram33_right 0 0 1 10 (62096059921958) true).map Grid.toRows)
private def box27686_2_gram49_right : Option (Grid 12) := box27686_2_gram49_rightRows.map Grid.ofRows
private theorem box27686_2_gram49_right_eq : splitChild? row27686Orientation.signs box27686_2_gram33_right 0 0 1 10 (62096059921958) true = box27686_2_gram49_right := by decide +kernel

private theorem box27686_2_gram50_run : box27686_2_gram49_left.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram49_left :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram49_left

private def box27686_2_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram49_left 0 0 3 7 (-14002409233223) false).map Grid.toRows)
private def box27686_2_gram50_left : Option (Grid 12) := box27686_2_gram50_leftRows.map Grid.ofRows
private theorem box27686_2_gram50_left_eq : splitChild? row27686Orientation.signs box27686_2_gram49_left 0 0 3 7 (-14002409233223) false = box27686_2_gram50_left := by decide +kernel

private def box27686_2_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram49_left 0 0 3 7 (-14002409233223) true).map Grid.toRows)
private def box27686_2_gram50_right : Option (Grid 12) := box27686_2_gram50_rightRows.map Grid.ofRows
private theorem box27686_2_gram50_right_eq : splitChild? row27686Orientation.signs box27686_2_gram49_left 0 0 3 7 (-14002409233223) true = box27686_2_gram50_right := by decide +kernel

private theorem box27686_2_gram51_run : box27686_2_gram50_left.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram50_left :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram50_left

private def box27686_2_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram50_left 0 0 1 7 (-133219048460435) false).map Grid.toRows)
private def box27686_2_gram51_left : Option (Grid 12) := box27686_2_gram51_leftRows.map Grid.ofRows
private theorem box27686_2_gram51_left_eq : splitChild? row27686Orientation.signs box27686_2_gram50_left 0 0 1 7 (-133219048460435) false = box27686_2_gram51_left := by decide +kernel

private def box27686_2_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram50_left 0 0 1 7 (-133219048460435) true).map Grid.toRows)
private def box27686_2_gram51_right : Option (Grid 12) := box27686_2_gram51_rightRows.map Grid.ofRows
private theorem box27686_2_gram51_right_eq : splitChild? row27686Orientation.signs box27686_2_gram50_left 0 0 1 7 (-133219048460435) true = box27686_2_gram51_right := by decide +kernel

private def box27686_2_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram51_left.bind (run row27686Orientation.signs 7 0x73a8879191739740a37197417031))).map Grid.toRows)
private def box27686_2_gram52_run0 : Option (Grid 12) := box27686_2_gram52_run0Rows.map Grid.ofRows
private theorem box27686_2_gram52_run0_eq : (box27686_2_gram51_left.bind (run row27686Orientation.signs 7 0x73a8879191739740a37197417031)) = box27686_2_gram52_run0 := by decide +kernel

private theorem box27686_2_gram52_run : box27686_2_gram51_left.bind (run row27686Orientation.signs 7 0x73a8879191739740a37197417031) = box27686_2_gram52_run0 :=
  box27686_2_gram52_run0_eq

def box27686_2_gram52 : Tree 12 := .close 7 0x73a8879191739740a37197417031
private theorem box27686_2_gram52_checked : box27686_2_gram52.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram51_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram52_run (by decide +kernel)

private def box27686_2_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram51_right.bind (run row27686Orientation.signs 7 0x73a8879191739740a37197417031))).map Grid.toRows)
private def box27686_2_gram53_run0 : Option (Grid 12) := box27686_2_gram53_run0Rows.map Grid.ofRows
private theorem box27686_2_gram53_run0_eq : (box27686_2_gram51_right.bind (run row27686Orientation.signs 7 0x73a8879191739740a37197417031)) = box27686_2_gram53_run0 := by decide +kernel

private theorem box27686_2_gram53_run : box27686_2_gram51_right.bind (run row27686Orientation.signs 7 0x73a8879191739740a37197417031) = box27686_2_gram53_run0 :=
  box27686_2_gram53_run0_eq

def box27686_2_gram53 : Tree 12 := .close 7 0x73a8879191739740a37197417031
private theorem box27686_2_gram53_checked : box27686_2_gram53.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram51_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram53_run (by decide +kernel)

def box27686_2_gram51 : Tree 12 := .split 0 0x0 1 7 (-133219048460435) box27686_2_gram52 box27686_2_gram53
private theorem box27686_2_gram51_checked : box27686_2_gram51.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram50_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram51_run box27686_2_gram51_left_eq box27686_2_gram51_right_eq box27686_2_gram52_checked box27686_2_gram53_checked

private theorem box27686_2_gram54_run : box27686_2_gram50_right.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram50_right :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram50_right

private def box27686_2_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram50_right 0 0 1 7 (-133219048460435) false).map Grid.toRows)
private def box27686_2_gram54_left : Option (Grid 12) := box27686_2_gram54_leftRows.map Grid.ofRows
private theorem box27686_2_gram54_left_eq : splitChild? row27686Orientation.signs box27686_2_gram50_right 0 0 1 7 (-133219048460435) false = box27686_2_gram54_left := by decide +kernel

private def box27686_2_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram50_right 0 0 1 7 (-133219048460435) true).map Grid.toRows)
private def box27686_2_gram54_right : Option (Grid 12) := box27686_2_gram54_rightRows.map Grid.ofRows
private theorem box27686_2_gram54_right_eq : splitChild? row27686Orientation.signs box27686_2_gram50_right 0 0 1 7 (-133219048460435) true = box27686_2_gram54_right := by decide +kernel

private def box27686_2_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram54_left.bind (run row27686Orientation.signs 29 0x73a88793983173a89173879197409173703173a8879197409173703173a88791917397409073a341403197409073437143709740a47197417031))).map Grid.toRows)
private def box27686_2_gram55_run0 : Option (Grid 12) := box27686_2_gram55_run0Rows.map Grid.ofRows
private theorem box27686_2_gram55_run0_eq : (box27686_2_gram54_left.bind (run row27686Orientation.signs 29 0x73a88793983173a89173879197409173703173a8879197409173703173a88791917397409073a341403197409073437143709740a47197417031)) = box27686_2_gram55_run0 := by decide +kernel

private theorem box27686_2_gram55_run : box27686_2_gram54_left.bind (run row27686Orientation.signs 29 0x73a88793983173a89173879197409173703173a8879197409173703173a88791917397409073a341403197409073437143709740a47197417031) = box27686_2_gram55_run0 :=
  box27686_2_gram55_run0_eq

def box27686_2_gram55 : Tree 12 := .close 29 0x73a88793983173a89173879197409173703173a8879197409173703173a88791917397409073a341403197409073437143709740a47197417031
private theorem box27686_2_gram55_checked : box27686_2_gram55.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram54_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram55_run (by decide +kernel)

private def box27686_2_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram54_right.bind (run row27686Orientation.signs 9 0x4371439198319173a9419740a47197417031))).map Grid.toRows)
private def box27686_2_gram56_run0 : Option (Grid 12) := box27686_2_gram56_run0Rows.map Grid.ofRows
private theorem box27686_2_gram56_run0_eq : (box27686_2_gram54_right.bind (run row27686Orientation.signs 9 0x4371439198319173a9419740a47197417031)) = box27686_2_gram56_run0 := by decide +kernel

private theorem box27686_2_gram56_run : box27686_2_gram54_right.bind (run row27686Orientation.signs 9 0x4371439198319173a9419740a47197417031) = box27686_2_gram56_run0 :=
  box27686_2_gram56_run0_eq

private def box27686_2_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram56_run0 0 0 1 10 (38388397075799) false).map Grid.toRows)
private def box27686_2_gram56_left : Option (Grid 12) := box27686_2_gram56_leftRows.map Grid.ofRows
private theorem box27686_2_gram56_left_eq : splitChild? row27686Orientation.signs box27686_2_gram56_run0 0 0 1 10 (38388397075799) false = box27686_2_gram56_left := by decide +kernel

private def box27686_2_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram56_run0 0 0 1 10 (38388397075799) true).map Grid.toRows)
private def box27686_2_gram56_right : Option (Grid 12) := box27686_2_gram56_rightRows.map Grid.ofRows
private theorem box27686_2_gram56_right_eq : splitChild? row27686Orientation.signs box27686_2_gram56_run0 0 0 1 10 (38388397075799) true = box27686_2_gram56_right := by decide +kernel

private def box27686_2_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram56_left.bind (run row27686Orientation.signs 6 0x987398a187a187a3a983a341))).map Grid.toRows)
private def box27686_2_gram57_run0 : Option (Grid 12) := box27686_2_gram57_run0Rows.map Grid.ofRows
private theorem box27686_2_gram57_run0_eq : (box27686_2_gram56_left.bind (run row27686Orientation.signs 6 0x987398a187a187a3a983a341)) = box27686_2_gram57_run0 := by decide +kernel

private theorem box27686_2_gram57_run : box27686_2_gram56_left.bind (run row27686Orientation.signs 6 0x987398a187a187a3a983a341) = box27686_2_gram57_run0 :=
  box27686_2_gram57_run0_eq

def box27686_2_gram57 : Tree 12 := .close 6 0x987398a187a187a3a983a341
private theorem box27686_2_gram57_checked : box27686_2_gram57.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram56_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram57_run (by decide +kernel)

private def box27686_2_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram56_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341))).map Grid.toRows)
private def box27686_2_gram58_run0 : Option (Grid 12) := box27686_2_gram58_run0Rows.map Grid.ofRows
private theorem box27686_2_gram58_run0_eq : (box27686_2_gram56_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341)) = box27686_2_gram58_run0 := by decide +kernel

private theorem box27686_2_gram58_run : box27686_2_gram56_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341) = box27686_2_gram58_run0 :=
  box27686_2_gram58_run0_eq

def box27686_2_gram58 : Tree 12 := .close 5 0x987387a1987187a3a341
private theorem box27686_2_gram58_checked : box27686_2_gram58.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram56_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram58_run (by decide +kernel)

def box27686_2_gram56 : Tree 12 := .split 9 0x4371439198319173a9419740a47197417031 1 10 (38388397075799) box27686_2_gram57 box27686_2_gram58
private theorem box27686_2_gram56_checked : box27686_2_gram56.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram54_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram56_run box27686_2_gram56_left_eq box27686_2_gram56_right_eq box27686_2_gram57_checked box27686_2_gram58_checked

def box27686_2_gram54 : Tree 12 := .split 0 0x0 1 7 (-133219048460435) box27686_2_gram55 box27686_2_gram56
private theorem box27686_2_gram54_checked : box27686_2_gram54.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram50_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram54_run box27686_2_gram54_left_eq box27686_2_gram54_right_eq box27686_2_gram55_checked box27686_2_gram56_checked

def box27686_2_gram50 : Tree 12 := .split 0 0x0 3 7 (-14002409233223) box27686_2_gram51 box27686_2_gram54
private theorem box27686_2_gram50_checked : box27686_2_gram50.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram49_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram50_run box27686_2_gram50_left_eq box27686_2_gram50_right_eq box27686_2_gram51_checked box27686_2_gram54_checked

private def box27686_2_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram49_right.bind (run row27686Orientation.signs 2 0xa941a471))).map Grid.toRows)
private def box27686_2_gram59_run0 : Option (Grid 12) := box27686_2_gram59_run0Rows.map Grid.ofRows
private theorem box27686_2_gram59_run0_eq : (box27686_2_gram49_right.bind (run row27686Orientation.signs 2 0xa941a471)) = box27686_2_gram59_run0 := by decide +kernel

private theorem box27686_2_gram59_run : box27686_2_gram49_right.bind (run row27686Orientation.signs 2 0xa941a471) = box27686_2_gram59_run0 :=
  box27686_2_gram59_run0_eq

private def box27686_2_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram59_run0 0 0 3 7 (-14002409233223) false).map Grid.toRows)
private def box27686_2_gram59_left : Option (Grid 12) := box27686_2_gram59_leftRows.map Grid.ofRows
private theorem box27686_2_gram59_left_eq : splitChild? row27686Orientation.signs box27686_2_gram59_run0 0 0 3 7 (-14002409233223) false = box27686_2_gram59_left := by decide +kernel

private def box27686_2_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram59_run0 0 0 3 7 (-14002409233223) true).map Grid.toRows)
private def box27686_2_gram59_right : Option (Grid 12) := box27686_2_gram59_rightRows.map Grid.ofRows
private theorem box27686_2_gram59_right_eq : splitChild? row27686Orientation.signs box27686_2_gram59_run0 0 0 3 7 (-14002409233223) true = box27686_2_gram59_right := by decide +kernel

private theorem box27686_2_gram60_run : box27686_2_gram59_left.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram59_left :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram59_left

private def box27686_2_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram59_left 0 0 1 7 (-133219048460435) false).map Grid.toRows)
private def box27686_2_gram60_left : Option (Grid 12) := box27686_2_gram60_leftRows.map Grid.ofRows
private theorem box27686_2_gram60_left_eq : splitChild? row27686Orientation.signs box27686_2_gram59_left 0 0 1 7 (-133219048460435) false = box27686_2_gram60_left := by decide +kernel

private def box27686_2_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram59_left 0 0 1 7 (-133219048460435) true).map Grid.toRows)
private def box27686_2_gram60_right : Option (Grid 12) := box27686_2_gram60_rightRows.map Grid.ofRows
private theorem box27686_2_gram60_right_eq : splitChild? row27686Orientation.signs box27686_2_gram59_left 0 0 1 7 (-133219048460435) true = box27686_2_gram60_right := by decide +kernel

private def box27686_2_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram60_left.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031))).map Grid.toRows)
private def box27686_2_gram61_run0 : Option (Grid 12) := box27686_2_gram61_run0Rows.map Grid.ofRows
private theorem box27686_2_gram61_run0_eq : (box27686_2_gram60_left.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031)) = box27686_2_gram61_run0 := by decide +kernel

private theorem box27686_2_gram61_run : box27686_2_gram60_left.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031) = box27686_2_gram61_run0 :=
  box27686_2_gram61_run0_eq

def box27686_2_gram61 : Tree 12 := .close 8 0x73a88793983191739740a37197417031
private theorem box27686_2_gram61_checked : box27686_2_gram61.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram60_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram61_run (by decide +kernel)

private def box27686_2_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram60_right.bind (run row27686Orientation.signs 8 0x73a88793a37198319173974097417031))).map Grid.toRows)
private def box27686_2_gram62_run0 : Option (Grid 12) := box27686_2_gram62_run0Rows.map Grid.ofRows
private theorem box27686_2_gram62_run0_eq : (box27686_2_gram60_right.bind (run row27686Orientation.signs 8 0x73a88793a37198319173974097417031)) = box27686_2_gram62_run0 := by decide +kernel

private theorem box27686_2_gram62_run : box27686_2_gram60_right.bind (run row27686Orientation.signs 8 0x73a88793a37198319173974097417031) = box27686_2_gram62_run0 :=
  box27686_2_gram62_run0_eq

def box27686_2_gram62 : Tree 12 := .close 8 0x73a88793a37198319173974097417031
private theorem box27686_2_gram62_checked : box27686_2_gram62.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram60_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram62_run (by decide +kernel)

def box27686_2_gram60 : Tree 12 := .split 0 0x0 1 7 (-133219048460435) box27686_2_gram61 box27686_2_gram62
private theorem box27686_2_gram60_checked : box27686_2_gram60.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram59_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram60_run box27686_2_gram60_left_eq box27686_2_gram60_right_eq box27686_2_gram61_checked box27686_2_gram62_checked

private theorem box27686_2_gram63_run : box27686_2_gram59_right.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram59_right :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram59_right

private def box27686_2_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram59_right 0 0 1 7 (-133219048460435) false).map Grid.toRows)
private def box27686_2_gram63_left : Option (Grid 12) := box27686_2_gram63_leftRows.map Grid.ofRows
private theorem box27686_2_gram63_left_eq : splitChild? row27686Orientation.signs box27686_2_gram59_right 0 0 1 7 (-133219048460435) false = box27686_2_gram63_left := by decide +kernel

private def box27686_2_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram59_right 0 0 1 7 (-133219048460435) true).map Grid.toRows)
private def box27686_2_gram63_right : Option (Grid 12) := box27686_2_gram63_rightRows.map Grid.ofRows
private theorem box27686_2_gram63_right_eq : splitChild? row27686Orientation.signs box27686_2_gram59_right 0 0 1 7 (-133219048460435) true = box27686_2_gram63_right := by decide +kernel

private def box27686_2_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram63_left.bind (run row27686Orientation.signs 9 0x9073437143709740507375a1a47197417031))).map Grid.toRows)
private def box27686_2_gram64_run0 : Option (Grid 12) := box27686_2_gram64_run0Rows.map Grid.ofRows
private theorem box27686_2_gram64_run0_eq : (box27686_2_gram63_left.bind (run row27686Orientation.signs 9 0x9073437143709740507375a1a47197417031)) = box27686_2_gram64_run0 := by decide +kernel

private theorem box27686_2_gram64_run : box27686_2_gram63_left.bind (run row27686Orientation.signs 9 0x9073437143709740507375a1a47197417031) = box27686_2_gram64_run0 :=
  box27686_2_gram64_run0_eq

private def box27686_2_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram64_run0 0 0 1 10 (85803722768117) false).map Grid.toRows)
private def box27686_2_gram64_left : Option (Grid 12) := box27686_2_gram64_leftRows.map Grid.ofRows
private theorem box27686_2_gram64_left_eq : splitChild? row27686Orientation.signs box27686_2_gram64_run0 0 0 1 10 (85803722768117) false = box27686_2_gram64_left := by decide +kernel

private def box27686_2_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram64_run0 0 0 1 10 (85803722768117) true).map Grid.toRows)
private def box27686_2_gram64_right : Option (Grid 12) := box27686_2_gram64_rightRows.map Grid.ofRows
private theorem box27686_2_gram64_right_eq : splitChild? row27686Orientation.signs box27686_2_gram64_run0 0 0 1 10 (85803722768117) true = box27686_2_gram64_right := by decide +kernel

private def box27686_2_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram64_left.bind (run row27686Orientation.signs 5 0x987387a1987087a3a341))).map Grid.toRows)
private def box27686_2_gram65_run0 : Option (Grid 12) := box27686_2_gram65_run0Rows.map Grid.ofRows
private theorem box27686_2_gram65_run0_eq : (box27686_2_gram64_left.bind (run row27686Orientation.signs 5 0x987387a1987087a3a341)) = box27686_2_gram65_run0 := by decide +kernel

private theorem box27686_2_gram65_run : box27686_2_gram64_left.bind (run row27686Orientation.signs 5 0x987387a1987087a3a341) = box27686_2_gram65_run0 :=
  box27686_2_gram65_run0_eq

def box27686_2_gram65 : Tree 12 := .close 5 0x987387a1987087a3a341
private theorem box27686_2_gram65_checked : box27686_2_gram65.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram64_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram65_run (by decide +kernel)

private def box27686_2_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram64_right.bind (run row27686Orientation.signs 11 0xa094a983a341a041987087a380a3a471a051a341a041))).map Grid.toRows)
private def box27686_2_gram66_run0 : Option (Grid 12) := box27686_2_gram66_run0Rows.map Grid.ofRows
private theorem box27686_2_gram66_run0_eq : (box27686_2_gram64_right.bind (run row27686Orientation.signs 11 0xa094a983a341a041987087a380a3a471a051a341a041)) = box27686_2_gram66_run0 := by decide +kernel

private theorem box27686_2_gram66_run : box27686_2_gram64_right.bind (run row27686Orientation.signs 11 0xa094a983a341a041987087a380a3a471a051a341a041) = box27686_2_gram66_run0 :=
  box27686_2_gram66_run0_eq

def box27686_2_gram66 : Tree 12 := .close 11 0xa094a983a341a041987087a380a3a471a051a341a041
private theorem box27686_2_gram66_checked : box27686_2_gram66.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram64_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram66_run (by decide +kernel)

def box27686_2_gram64 : Tree 12 := .split 9 0x9073437143709740507375a1a47197417031 1 10 (85803722768117) box27686_2_gram65 box27686_2_gram66
private theorem box27686_2_gram64_checked : box27686_2_gram64.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram63_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram64_run box27686_2_gram64_left_eq box27686_2_gram64_right_eq box27686_2_gram65_checked box27686_2_gram66_checked

private def box27686_2_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram63_right.bind (run row27686Orientation.signs 10 0x9740403191434371437575a154a1a47197417031))).map Grid.toRows)
private def box27686_2_gram67_run0 : Option (Grid 12) := box27686_2_gram67_run0Rows.map Grid.ofRows
private theorem box27686_2_gram67_run0_eq : (box27686_2_gram63_right.bind (run row27686Orientation.signs 10 0x9740403191434371437575a154a1a47197417031)) = box27686_2_gram67_run0 := by decide +kernel

private theorem box27686_2_gram67_run : box27686_2_gram63_right.bind (run row27686Orientation.signs 10 0x9740403191434371437575a154a1a47197417031) = box27686_2_gram67_run0 :=
  box27686_2_gram67_run0_eq

private def box27686_2_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram67_run0 0 0 1 10 (85803722768117) false).map Grid.toRows)
private def box27686_2_gram67_left : Option (Grid 12) := box27686_2_gram67_leftRows.map Grid.ofRows
private theorem box27686_2_gram67_left_eq : splitChild? row27686Orientation.signs box27686_2_gram67_run0 0 0 1 10 (85803722768117) false = box27686_2_gram67_left := by decide +kernel

private def box27686_2_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram67_run0 0 0 1 10 (85803722768117) true).map Grid.toRows)
private def box27686_2_gram67_right : Option (Grid 12) := box27686_2_gram67_rightRows.map Grid.ofRows
private theorem box27686_2_gram67_right_eq : splitChild? row27686Orientation.signs box27686_2_gram67_run0 0 0 1 10 (85803722768117) true = box27686_2_gram67_right := by decide +kernel

private def box27686_2_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram67_left.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341))).map Grid.toRows)
private def box27686_2_gram68_run0 : Option (Grid 12) := box27686_2_gram68_run0Rows.map Grid.ofRows
private theorem box27686_2_gram68_run0_eq : (box27686_2_gram67_left.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341)) = box27686_2_gram68_run0 := by decide +kernel

private theorem box27686_2_gram68_run : box27686_2_gram67_left.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341) = box27686_2_gram68_run0 :=
  box27686_2_gram68_run0_eq

def box27686_2_gram68 : Tree 12 := .close 5 0x987387a1987187a3a341
private theorem box27686_2_gram68_checked : box27686_2_gram68.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram67_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram68_run (by decide +kernel)

private def box27686_2_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram67_right.bind (run row27686Orientation.signs 15 0x987387a1984084a787a380a3879384939871a341a04187a3a471a051a341))).map Grid.toRows)
private def box27686_2_gram69_run0 : Option (Grid 12) := box27686_2_gram69_run0Rows.map Grid.ofRows
private theorem box27686_2_gram69_run0_eq : (box27686_2_gram67_right.bind (run row27686Orientation.signs 15 0x987387a1984084a787a380a3879384939871a341a04187a3a471a051a341)) = box27686_2_gram69_run0 := by decide +kernel

private theorem box27686_2_gram69_run : box27686_2_gram67_right.bind (run row27686Orientation.signs 15 0x987387a1984084a787a380a3879384939871a341a04187a3a471a051a341) = box27686_2_gram69_run0 :=
  box27686_2_gram69_run0_eq

def box27686_2_gram69 : Tree 12 := .close 15 0x987387a1984084a787a380a3879384939871a341a04187a3a471a051a341
private theorem box27686_2_gram69_checked : box27686_2_gram69.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram67_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram69_run (by decide +kernel)

def box27686_2_gram67 : Tree 12 := .split 10 0x9740403191434371437575a154a1a47197417031 1 10 (85803722768117) box27686_2_gram68 box27686_2_gram69
private theorem box27686_2_gram67_checked : box27686_2_gram67.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram63_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram67_run box27686_2_gram67_left_eq box27686_2_gram67_right_eq box27686_2_gram68_checked box27686_2_gram69_checked

def box27686_2_gram63 : Tree 12 := .split 0 0x0 1 7 (-133219048460435) box27686_2_gram64 box27686_2_gram67
private theorem box27686_2_gram63_checked : box27686_2_gram63.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram59_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram63_run box27686_2_gram63_left_eq box27686_2_gram63_right_eq box27686_2_gram64_checked box27686_2_gram67_checked

def box27686_2_gram59 : Tree 12 := .split 2 0xa941a471 3 7 (-14002409233223) box27686_2_gram60 box27686_2_gram63
private theorem box27686_2_gram59_checked : box27686_2_gram59.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram49_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram59_run box27686_2_gram59_left_eq box27686_2_gram59_right_eq box27686_2_gram60_checked box27686_2_gram63_checked

def box27686_2_gram49 : Tree 12 := .split 0 0x0 1 10 (62096059921958) box27686_2_gram50 box27686_2_gram59
private theorem box27686_2_gram49_checked : box27686_2_gram49.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram33_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram49_run box27686_2_gram49_left_eq box27686_2_gram49_right_eq box27686_2_gram50_checked box27686_2_gram59_checked

def box27686_2_gram33 : Tree 12 := .split 0 0x0 1 7 (-156926711306594) box27686_2_gram34 box27686_2_gram49
private theorem box27686_2_gram33_checked : box27686_2_gram33.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram17_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram33_run box27686_2_gram33_left_eq box27686_2_gram33_right_eq box27686_2_gram34_checked box27686_2_gram49_checked

def box27686_2_gram17 : Tree 12 := .split 0 0x0 3 7 (-38262903259016) box27686_2_gram18 box27686_2_gram33
theorem box27686_2_gram17_checked : box27686_2_gram17.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram16_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram17_run box27686_2_gram17_left_eq box27686_2_gram17_right_eq box27686_2_gram18_checked box27686_2_gram33_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
