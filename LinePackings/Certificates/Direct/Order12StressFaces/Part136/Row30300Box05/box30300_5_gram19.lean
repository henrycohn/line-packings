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
private def box30300_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram18_left.bind (run row30300Orientation.signs 3 0xa94121949154))).map Grid.toRows)
private def box30300_5_gram19_run0 : Option (Grid 12) := box30300_5_gram19_run0Rows.map Grid.ofRows
private theorem box30300_5_gram19_run0_eq : (box30300_5_gram18_left.bind (run row30300Orientation.signs 3 0xa94121949154)) = box30300_5_gram19_run0 := by decide +kernel

private theorem box30300_5_gram19_run : box30300_5_gram18_left.bind (run row30300Orientation.signs 3 0xa94121949154) = box30300_5_gram19_run0 :=
  box30300_5_gram19_run0_eq

private def box30300_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram19_run0 0 0 5 6 (83958068608856) false).map Grid.toRows)
private def box30300_5_gram19_left : Option (Grid 12) := box30300_5_gram19_leftRows.map Grid.ofRows
private theorem box30300_5_gram19_left_eq : splitChild? row30300Orientation.signs box30300_5_gram19_run0 0 0 5 6 (83958068608856) false = box30300_5_gram19_left := by decide +kernel

private def box30300_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram19_run0 0 0 5 6 (83958068608856) true).map Grid.toRows)
private def box30300_5_gram19_right : Option (Grid 12) := box30300_5_gram19_rightRows.map Grid.ofRows
private theorem box30300_5_gram19_right_eq : splitChild? row30300Orientation.signs box30300_5_gram19_run0 0 0 5 6 (83958068608856) true = box30300_5_gram19_right := by decide +kernel

private def box30300_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram19_left.bind (run row30300Orientation.signs 10 0xa942a254a36196513120a6854265216585646154))).map Grid.toRows)
private def box30300_5_gram20_run0 : Option (Grid 12) := box30300_5_gram20_run0Rows.map Grid.ofRows
private theorem box30300_5_gram20_run0_eq : (box30300_5_gram19_left.bind (run row30300Orientation.signs 10 0xa942a254a36196513120a6854265216585646154)) = box30300_5_gram20_run0 := by decide +kernel

private theorem box30300_5_gram20_run : box30300_5_gram19_left.bind (run row30300Orientation.signs 10 0xa942a254a36196513120a6854265216585646154) = box30300_5_gram20_run0 :=
  box30300_5_gram20_run0_eq

private def box30300_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram20_run0 0 0 4 5 (77427599344693) false).map Grid.toRows)
private def box30300_5_gram20_left : Option (Grid 12) := box30300_5_gram20_leftRows.map Grid.ofRows
private theorem box30300_5_gram20_left_eq : splitChild? row30300Orientation.signs box30300_5_gram20_run0 0 0 4 5 (77427599344693) false = box30300_5_gram20_left := by decide +kernel

private def box30300_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram20_run0 0 0 4 5 (77427599344693) true).map Grid.toRows)
private def box30300_5_gram20_right : Option (Grid 12) := box30300_5_gram20_rightRows.map Grid.ofRows
private theorem box30300_5_gram20_right_eq : splitChild? row30300Orientation.signs box30300_5_gram20_run0 0 0 4 5 (77427599344693) true = box30300_5_gram20_right := by decide +kernel

private def box30300_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram20_left.bind (run row30300Orientation.signs 25 0x635263a1321053a8a3b7a3653165a654ba61b3615361312053a8b19831a6a195a68581652165619498648564a95496549154))).map Grid.toRows)
private def box30300_5_gram21_run0 : Option (Grid 12) := box30300_5_gram21_run0Rows.map Grid.ofRows
private theorem box30300_5_gram21_run0_eq : (box30300_5_gram20_left.bind (run row30300Orientation.signs 25 0x635263a1321053a8a3b7a3653165a654ba61b3615361312053a8b19831a6a195a68581652165619498648564a95496549154)) = box30300_5_gram21_run0 := by decide +kernel

private theorem box30300_5_gram21_run : box30300_5_gram20_left.bind (run row30300Orientation.signs 25 0x635263a1321053a8a3b7a3653165a654ba61b3615361312053a8b19831a6a195a68581652165619498648564a95496549154) = box30300_5_gram21_run0 :=
  box30300_5_gram21_run0_eq

def box30300_5_gram21 : Tree 12 := .close 25 0x635263a1321053a8a3b7a3653165a654ba61b3615361312053a8b19831a6a195a68581652165619498648564a95496549154
private theorem box30300_5_gram21_checked : box30300_5_gram21.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram20_left = true :=
  Tree.checkToFrom_close_eq box30300_5_gram21_run (by decide +kernel)

private def box30300_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram20_right.bind (run row30300Orientation.signs 32 0x53a8a3b7ba95b56353626352b361321053a8a3b7b3a7ba73b163ba61b361b198b3a731658164a6548154ba61a3615361312053a8b19831a6a195a68581652165b194619498648564a95496549154))).map Grid.toRows)
private def box30300_5_gram22_run0 : Option (Grid 12) := box30300_5_gram22_run0Rows.map Grid.ofRows
private theorem box30300_5_gram22_run0_eq : (box30300_5_gram20_right.bind (run row30300Orientation.signs 32 0x53a8a3b7ba95b56353626352b361321053a8a3b7b3a7ba73b163ba61b361b198b3a731658164a6548154ba61a3615361312053a8b19831a6a195a68581652165b194619498648564a95496549154)) = box30300_5_gram22_run0 := by decide +kernel

private def box30300_5_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram22_run0.bind (run row30300Orientation.signs 7 0x53a8a3b7ba95b56353626352b361))).map Grid.toRows)
private def box30300_5_gram22_run32 : Option (Grid 12) := box30300_5_gram22_run32Rows.map Grid.ofRows
private theorem box30300_5_gram22_run32_eq : (box30300_5_gram22_run0.bind (run row30300Orientation.signs 7 0x53a8a3b7ba95b56353626352b361)) = box30300_5_gram22_run32 := by decide +kernel

private theorem box30300_5_gram22_run : box30300_5_gram20_right.bind (run row30300Orientation.signs 39 0x53a8a3b7ba95b56353626352b361321053a8a3b7b3a7ba73b163ba61b361b198b3a731658164a6548154ba61a3615361312053a8b19831a6a195a68581652165b194619498648564a95496549154) = box30300_5_gram22_run32 :=
  run_from_eq row30300Orientation.signs 32 7 0x53a8a3b7ba95b56353626352b361321053a8a3b7b3a7ba73b163ba61b361b198b3a731658164a6548154ba61a3615361312053a8b19831a6a195a68581652165b194619498648564a95496549154 box30300_5_gram22_run0_eq (box30300_5_gram22_run32_eq)

def box30300_5_gram22 : Tree 12 := .close 39 0x53a8a3b7ba95b56353626352b361321053a8a3b7b3a7ba73b163ba61b361b198b3a731658164a6548154ba61a3615361312053a8b19831a6a195a68581652165b194619498648564a95496549154
private theorem box30300_5_gram22_checked : box30300_5_gram22.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram20_right = true :=
  Tree.checkToFrom_close_eq box30300_5_gram22_run (by decide +kernel)

def box30300_5_gram20 : Tree 12 := .split 10 0xa942a254a36196513120a6854265216585646154 4 5 (77427599344693) box30300_5_gram21 box30300_5_gram22
private theorem box30300_5_gram20_checked : box30300_5_gram20.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram19_left = true :=
  Tree.checkToFrom_split_eq box30300_5_gram20_run box30300_5_gram20_left_eq box30300_5_gram20_right_eq box30300_5_gram21_checked box30300_5_gram22_checked

private theorem box30300_5_gram23_run : box30300_5_gram19_right.bind (run row30300Orientation.signs 0 0x0) = box30300_5_gram19_right :=
  run_from_zero row30300Orientation.signs 0 box30300_5_gram19_right

private def box30300_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram19_right 0 0 4 5 (77427599344693) false).map Grid.toRows)
private def box30300_5_gram23_left : Option (Grid 12) := box30300_5_gram23_leftRows.map Grid.ofRows
private theorem box30300_5_gram23_left_eq : splitChild? row30300Orientation.signs box30300_5_gram19_right 0 0 4 5 (77427599344693) false = box30300_5_gram23_left := by decide +kernel

private def box30300_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram19_right 0 0 4 5 (77427599344693) true).map Grid.toRows)
private def box30300_5_gram23_right : Option (Grid 12) := box30300_5_gram23_rightRows.map Grid.ofRows
private theorem box30300_5_gram23_right_eq : splitChild? row30300Orientation.signs box30300_5_gram19_right 0 0 4 5 (77427599344693) true = box30300_5_gram23_right := by decide +kernel

private def box30300_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram23_left.bind (run row30300Orientation.signs 20 0x321031655362321053a831a621656194a65496542154a36196513120a68542652165856491546154))).map Grid.toRows)
private def box30300_5_gram24_run0 : Option (Grid 12) := box30300_5_gram24_run0Rows.map Grid.ofRows
private theorem box30300_5_gram24_run0_eq : (box30300_5_gram23_left.bind (run row30300Orientation.signs 20 0x321031655362321053a831a621656194a65496542154a36196513120a68542652165856491546154)) = box30300_5_gram24_run0 := by decide +kernel

private theorem box30300_5_gram24_run : box30300_5_gram23_left.bind (run row30300Orientation.signs 20 0x321031655362321053a831a621656194a65496542154a36196513120a68542652165856491546154) = box30300_5_gram24_run0 :=
  box30300_5_gram24_run0_eq

private def box30300_5_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram24_run0 0 0 5 6 (94787154337384) false).map Grid.toRows)
private def box30300_5_gram24_left : Option (Grid 12) := box30300_5_gram24_leftRows.map Grid.ofRows
private theorem box30300_5_gram24_left_eq : splitChild? row30300Orientation.signs box30300_5_gram24_run0 0 0 5 6 (94787154337384) false = box30300_5_gram24_left := by decide +kernel

private def box30300_5_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram24_run0 0 0 5 6 (94787154337384) true).map Grid.toRows)
private def box30300_5_gram24_right : Option (Grid 12) := box30300_5_gram24_rightRows.map Grid.ofRows
private theorem box30300_5_gram24_right_eq : splitChild? row30300Orientation.signs box30300_5_gram24_run0 0 0 5 6 (94787154337384) true = box30300_5_gram24_right := by decide +kernel

private def box30300_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram24_left.bind (run row30300Orientation.signs 11 0x865353626352321053a831a6a6852165619485649654))).map Grid.toRows)
private def box30300_5_gram25_run0 : Option (Grid 12) := box30300_5_gram25_run0Rows.map Grid.ofRows
private theorem box30300_5_gram25_run0_eq : (box30300_5_gram24_left.bind (run row30300Orientation.signs 11 0x865353626352321053a831a6a6852165619485649654)) = box30300_5_gram25_run0 := by decide +kernel

private theorem box30300_5_gram25_run : box30300_5_gram24_left.bind (run row30300Orientation.signs 11 0x865353626352321053a831a6a6852165619485649654) = box30300_5_gram25_run0 :=
  box30300_5_gram25_run0_eq

def box30300_5_gram25 : Tree 12 := .close 11 0x865353626352321053a831a6a6852165619485649654
private theorem box30300_5_gram25_checked : box30300_5_gram25.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram24_left = true :=
  Tree.checkToFrom_close_eq box30300_5_gram25_run (by decide +kernel)

private def box30300_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram24_right.bind (run row30300Orientation.signs 13 0x2051503150212130312053863265316521658564615453626352))).map Grid.toRows)
private def box30300_5_gram26_run0 : Option (Grid 12) := box30300_5_gram26_run0Rows.map Grid.ofRows
private theorem box30300_5_gram26_run0_eq : (box30300_5_gram24_right.bind (run row30300Orientation.signs 13 0x2051503150212130312053863265316521658564615453626352)) = box30300_5_gram26_run0 := by decide +kernel

private theorem box30300_5_gram26_run : box30300_5_gram24_right.bind (run row30300Orientation.signs 13 0x2051503150212130312053863265316521658564615453626352) = box30300_5_gram26_run0 :=
  box30300_5_gram26_run0_eq

def box30300_5_gram26 : Tree 12 := .close 13 0x2051503150212130312053863265316521658564615453626352
private theorem box30300_5_gram26_checked : box30300_5_gram26.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram24_right = true :=
  Tree.checkToFrom_close_eq box30300_5_gram26_run (by decide +kernel)

def box30300_5_gram24 : Tree 12 := .split 20 0x321031655362321053a831a621656194a65496542154a36196513120a68542652165856491546154 5 6 (94787154337384) box30300_5_gram25 box30300_5_gram26
private theorem box30300_5_gram24_checked : box30300_5_gram24.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram23_left = true :=
  Tree.checkToFrom_split_eq box30300_5_gram24_run box30300_5_gram24_left_eq box30300_5_gram24_right_eq box30300_5_gram25_checked box30300_5_gram26_checked

private def box30300_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram23_right.bind (run row30300Orientation.signs 10 0xa3613120a195a68521658564a954a25491546154))).map Grid.toRows)
private def box30300_5_gram27_run0 : Option (Grid 12) := box30300_5_gram27_run0Rows.map Grid.ofRows
private theorem box30300_5_gram27_run0_eq : (box30300_5_gram23_right.bind (run row30300Orientation.signs 10 0xa3613120a195a68521658564a954a25491546154)) = box30300_5_gram27_run0 := by decide +kernel

private theorem box30300_5_gram27_run : box30300_5_gram23_right.bind (run row30300Orientation.signs 10 0xa3613120a195a68521658564a954a25491546154) = box30300_5_gram27_run0 :=
  box30300_5_gram27_run0_eq

private def box30300_5_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram27_run0 0 0 5 6 (94787154337384) false).map Grid.toRows)
private def box30300_5_gram27_left : Option (Grid 12) := box30300_5_gram27_leftRows.map Grid.ofRows
private theorem box30300_5_gram27_left_eq : splitChild? row30300Orientation.signs box30300_5_gram27_run0 0 0 5 6 (94787154337384) false = box30300_5_gram27_left := by decide +kernel

private def box30300_5_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram27_run0 0 0 5 6 (94787154337384) true).map Grid.toRows)
private def box30300_5_gram27_right : Option (Grid 12) := box30300_5_gram27_rightRows.map Grid.ofRows
private theorem box30300_5_gram27_right_eq : splitChild? row30300Orientation.signs box30300_5_gram27_run0 0 0 5 6 (94787154337384) true = box30300_5_gram27_right := by decide +kernel

private def box30300_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram27_left.bind (run row30300Orientation.signs 13 0x6583536263525320321053a831a6a6852165619485649654a652))).map Grid.toRows)
private def box30300_5_gram28_run0 : Option (Grid 12) := box30300_5_gram28_run0Rows.map Grid.ofRows
private theorem box30300_5_gram28_run0_eq : (box30300_5_gram27_left.bind (run row30300Orientation.signs 13 0x6583536263525320321053a831a6a6852165619485649654a652)) = box30300_5_gram28_run0 := by decide +kernel

private theorem box30300_5_gram28_run : box30300_5_gram27_left.bind (run row30300Orientation.signs 13 0x6583536263525320321053a831a6a6852165619485649654a652) = box30300_5_gram28_run0 :=
  box30300_5_gram28_run0_eq

def box30300_5_gram28 : Tree 12 := .close 13 0x6583536263525320321053a831a6a6852165619485649654a652
private theorem box30300_5_gram28_checked : box30300_5_gram28.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram27_left = true :=
  Tree.checkToFrom_close_eq box30300_5_gram28_run (by decide +kernel)

private def box30300_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram27_right.bind (run row30300Orientation.signs 24 0x3285826585646583856353626352321031655362321053a831655362a3613120321053a831a6a68521658564a6546154))).map Grid.toRows)
private def box30300_5_gram29_run0 : Option (Grid 12) := box30300_5_gram29_run0Rows.map Grid.ofRows
private theorem box30300_5_gram29_run0_eq : (box30300_5_gram27_right.bind (run row30300Orientation.signs 24 0x3285826585646583856353626352321031655362321053a831655362a3613120321053a831a6a68521658564a6546154)) = box30300_5_gram29_run0 := by decide +kernel

private theorem box30300_5_gram29_run : box30300_5_gram27_right.bind (run row30300Orientation.signs 24 0x3285826585646583856353626352321031655362321053a831655362a3613120321053a831a6a68521658564a6546154) = box30300_5_gram29_run0 :=
  box30300_5_gram29_run0_eq

def box30300_5_gram29 : Tree 12 := .close 24 0x3285826585646583856353626352321031655362321053a831655362a3613120321053a831a6a68521658564a6546154
private theorem box30300_5_gram29_checked : box30300_5_gram29.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram27_right = true :=
  Tree.checkToFrom_close_eq box30300_5_gram29_run (by decide +kernel)

def box30300_5_gram27 : Tree 12 := .split 10 0xa3613120a195a68521658564a954a25491546154 5 6 (94787154337384) box30300_5_gram28 box30300_5_gram29
private theorem box30300_5_gram27_checked : box30300_5_gram27.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram23_right = true :=
  Tree.checkToFrom_split_eq box30300_5_gram27_run box30300_5_gram27_left_eq box30300_5_gram27_right_eq box30300_5_gram28_checked box30300_5_gram29_checked

def box30300_5_gram23 : Tree 12 := .split 0 0x0 4 5 (77427599344693) box30300_5_gram24 box30300_5_gram27
private theorem box30300_5_gram23_checked : box30300_5_gram23.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram19_right = true :=
  Tree.checkToFrom_split_eq box30300_5_gram23_run box30300_5_gram23_left_eq box30300_5_gram23_right_eq box30300_5_gram24_checked box30300_5_gram27_checked

def box30300_5_gram19 : Tree 12 := .split 3 0xa94121949154 5 6 (83958068608856) box30300_5_gram20 box30300_5_gram23
theorem box30300_5_gram19_checked : box30300_5_gram19.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram18_left = true :=
  Tree.checkToFrom_split_eq box30300_5_gram19_run box30300_5_gram19_left_eq box30300_5_gram19_right_eq box30300_5_gram20_checked box30300_5_gram23_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
