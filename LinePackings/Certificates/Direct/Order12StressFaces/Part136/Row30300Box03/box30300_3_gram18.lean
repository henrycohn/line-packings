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
private theorem box30300_3_gram18_run : box30300_3_gram6_right.bind (run row30300Orientation.signs 0 0x0) = box30300_3_gram6_right :=
  run_from_zero row30300Orientation.signs 0 box30300_3_gram6_right

private def box30300_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram6_right 0 0 4 5 (87492275760242) false).map Grid.toRows)
private def box30300_3_gram18_left : Option (Grid 12) := box30300_3_gram18_leftRows.map Grid.ofRows
private theorem box30300_3_gram18_left_eq : splitChild? row30300Orientation.signs box30300_3_gram6_right 0 0 4 5 (87492275760242) false = box30300_3_gram18_left := by decide +kernel

private def box30300_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram6_right 0 0 4 5 (87492275760242) true).map Grid.toRows)
private def box30300_3_gram18_right : Option (Grid 12) := box30300_3_gram18_rightRows.map Grid.ofRows
private theorem box30300_3_gram18_right_eq : splitChild? row30300Orientation.signs box30300_3_gram6_right 0 0 4 5 (87492275760242) true = box30300_3_gram18_right := by decide +kernel

private def box30300_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram18_left.bind (run row30300Orientation.signs 3 0xa94121949154))).map Grid.toRows)
private def box30300_3_gram19_run0 : Option (Grid 12) := box30300_3_gram19_run0Rows.map Grid.ofRows
private theorem box30300_3_gram19_run0_eq : (box30300_3_gram18_left.bind (run row30300Orientation.signs 3 0xa94121949154)) = box30300_3_gram19_run0 := by decide +kernel

private theorem box30300_3_gram19_run : box30300_3_gram18_left.bind (run row30300Orientation.signs 3 0xa94121949154) = box30300_3_gram19_run0 :=
  box30300_3_gram19_run0_eq

private def box30300_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram19_run0 0 0 5 6 (83141366829539) false).map Grid.toRows)
private def box30300_3_gram19_left : Option (Grid 12) := box30300_3_gram19_leftRows.map Grid.ofRows
private theorem box30300_3_gram19_left_eq : splitChild? row30300Orientation.signs box30300_3_gram19_run0 0 0 5 6 (83141366829539) false = box30300_3_gram19_left := by decide +kernel

private def box30300_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram19_run0 0 0 5 6 (83141366829539) true).map Grid.toRows)
private def box30300_3_gram19_right : Option (Grid 12) := box30300_3_gram19_rightRows.map Grid.ofRows
private theorem box30300_3_gram19_right_eq : splitChild? row30300Orientation.signs box30300_3_gram19_run0 0 0 5 6 (83141366829539) true = box30300_3_gram19_right := by decide +kernel

private def box30300_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram19_left.bind (run row30300Orientation.signs 6 0x53a8a36196515386a6858564))).map Grid.toRows)
private def box30300_3_gram20_run0 : Option (Grid 12) := box30300_3_gram20_run0Rows.map Grid.ofRows
private theorem box30300_3_gram20_run0_eq : (box30300_3_gram19_left.bind (run row30300Orientation.signs 6 0x53a8a36196515386a6858564)) = box30300_3_gram20_run0 := by decide +kernel

private theorem box30300_3_gram20_run : box30300_3_gram19_left.bind (run row30300Orientation.signs 6 0x53a8a36196515386a6858564) = box30300_3_gram20_run0 :=
  box30300_3_gram20_run0_eq

private def box30300_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram20_run0 0 0 4 5 (75714940659642) false).map Grid.toRows)
private def box30300_3_gram20_left : Option (Grid 12) := box30300_3_gram20_leftRows.map Grid.ofRows
private theorem box30300_3_gram20_left_eq : splitChild? row30300Orientation.signs box30300_3_gram20_run0 0 0 4 5 (75714940659642) false = box30300_3_gram20_left := by decide +kernel

private def box30300_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram20_run0 0 0 4 5 (75714940659642) true).map Grid.toRows)
private def box30300_3_gram20_right : Option (Grid 12) := box30300_3_gram20_rightRows.map Grid.ofRows
private theorem box30300_3_gram20_right_eq : splitChild? row30300Orientation.signs box30300_3_gram20_run0 0 0 4 5 (75714940659642) true = box30300_3_gram20_right := by decide +kernel

private def box30300_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram20_left.bind (run row30300Orientation.signs 14 0xa3b7ba61b361a3613120b1983165216561949864a654965491548154))).map Grid.toRows)
private def box30300_3_gram21_run0 : Option (Grid 12) := box30300_3_gram21_run0Rows.map Grid.ofRows
private theorem box30300_3_gram21_run0_eq : (box30300_3_gram20_left.bind (run row30300Orientation.signs 14 0xa3b7ba61b361a3613120b1983165216561949864a654965491548154)) = box30300_3_gram21_run0 := by decide +kernel

private theorem box30300_3_gram21_run : box30300_3_gram20_left.bind (run row30300Orientation.signs 14 0xa3b7ba61b361a3613120b1983165216561949864a654965491548154) = box30300_3_gram21_run0 :=
  box30300_3_gram21_run0_eq

def box30300_3_gram21 : Tree 12 := .close 14 0xa3b7ba61b361a3613120b1983165216561949864a654965491548154
private theorem box30300_3_gram21_checked : box30300_3_gram21.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram20_left = true :=
  Tree.checkToFrom_close_eq box30300_3_gram21_run (by decide +kernel)

private def box30300_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram20_right.bind (run row30300Orientation.signs 19 0x53a8a3b7ba61b361a36153613120b198a19531652165619498648564a954a654965491548154))).map Grid.toRows)
private def box30300_3_gram22_run0 : Option (Grid 12) := box30300_3_gram22_run0Rows.map Grid.ofRows
private theorem box30300_3_gram22_run0_eq : (box30300_3_gram20_right.bind (run row30300Orientation.signs 19 0x53a8a3b7ba61b361a36153613120b198a19531652165619498648564a954a654965491548154)) = box30300_3_gram22_run0 := by decide +kernel

private theorem box30300_3_gram22_run : box30300_3_gram20_right.bind (run row30300Orientation.signs 19 0x53a8a3b7ba61b361a36153613120b198a19531652165619498648564a954a654965491548154) = box30300_3_gram22_run0 :=
  box30300_3_gram22_run0_eq

def box30300_3_gram22 : Tree 12 := .close 19 0x53a8a3b7ba61b361a36153613120b198a19531652165619498648564a954a654965491548154
private theorem box30300_3_gram22_checked : box30300_3_gram22.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram20_right = true :=
  Tree.checkToFrom_close_eq box30300_3_gram22_run (by decide +kernel)

def box30300_3_gram20 : Tree 12 := .split 6 0x53a8a36196515386a6858564 4 5 (75714940659642) box30300_3_gram21 box30300_3_gram22
private theorem box30300_3_gram20_checked : box30300_3_gram20.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram19_left = true :=
  Tree.checkToFrom_split_eq box30300_3_gram20_run box30300_3_gram20_left_eq box30300_3_gram20_right_eq box30300_3_gram21_checked box30300_3_gram22_checked

private theorem box30300_3_gram23_run : box30300_3_gram19_right.bind (run row30300Orientation.signs 0 0x0) = box30300_3_gram19_right :=
  run_from_zero row30300Orientation.signs 0 box30300_3_gram19_right

private def box30300_3_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram19_right 0 0 4 5 (75714940659642) false).map Grid.toRows)
private def box30300_3_gram23_left : Option (Grid 12) := box30300_3_gram23_leftRows.map Grid.ofRows
private theorem box30300_3_gram23_left_eq : splitChild? row30300Orientation.signs box30300_3_gram19_right 0 0 4 5 (75714940659642) false = box30300_3_gram23_left := by decide +kernel

private def box30300_3_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram19_right 0 0 4 5 (75714940659642) true).map Grid.toRows)
private def box30300_3_gram23_right : Option (Grid 12) := box30300_3_gram23_rightRows.map Grid.ofRows
private theorem box30300_3_gram23_right_eq : splitChild? row30300Orientation.signs box30300_3_gram19_right 0 0 4 5 (75714940659642) true = box30300_3_gram23_right := by decide +kernel

private def box30300_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram23_left.bind (run row30300Orientation.signs 25 0x6583536263523210316553626352321053a831a66194a65496542154a36196513120a195a685426521658564a95491546154))).map Grid.toRows)
private def box30300_3_gram24_run0 : Option (Grid 12) := box30300_3_gram24_run0Rows.map Grid.ofRows
private theorem box30300_3_gram24_run0_eq : (box30300_3_gram23_left.bind (run row30300Orientation.signs 25 0x6583536263523210316553626352321053a831a66194a65496542154a36196513120a195a685426521658564a95491546154)) = box30300_3_gram24_run0 := by decide +kernel

private theorem box30300_3_gram24_run : box30300_3_gram23_left.bind (run row30300Orientation.signs 25 0x6583536263523210316553626352321053a831a66194a65496542154a36196513120a195a685426521658564a95491546154) = box30300_3_gram24_run0 :=
  box30300_3_gram24_run0_eq

def box30300_3_gram24 : Tree 12 := .close 25 0x6583536263523210316553626352321053a831a66194a65496542154a36196513120a195a685426521658564a95491546154
private theorem box30300_3_gram24_checked : box30300_3_gram24.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram23_left = true :=
  Tree.checkToFrom_close_eq box30300_3_gram24_run (by decide +kernel)

private def box30300_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram23_right.bind (run row30300Orientation.signs 9 0xa3613120a195a68521658564a95491546154))).map Grid.toRows)
private def box30300_3_gram25_run0 : Option (Grid 12) := box30300_3_gram25_run0Rows.map Grid.ofRows
private theorem box30300_3_gram25_run0_eq : (box30300_3_gram23_right.bind (run row30300Orientation.signs 9 0xa3613120a195a68521658564a95491546154)) = box30300_3_gram25_run0 := by decide +kernel

private theorem box30300_3_gram25_run : box30300_3_gram23_right.bind (run row30300Orientation.signs 9 0xa3613120a195a68521658564a95491546154) = box30300_3_gram25_run0 :=
  box30300_3_gram25_run0_eq

private def box30300_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram25_run0 0 0 5 6 (94193550441688) false).map Grid.toRows)
private def box30300_3_gram25_left : Option (Grid 12) := box30300_3_gram25_leftRows.map Grid.ofRows
private theorem box30300_3_gram25_left_eq : splitChild? row30300Orientation.signs box30300_3_gram25_run0 0 0 5 6 (94193550441688) false = box30300_3_gram25_left := by decide +kernel

private def box30300_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram25_run0 0 0 5 6 (94193550441688) true).map Grid.toRows)
private def box30300_3_gram25_right : Option (Grid 12) := box30300_3_gram25_rightRows.map Grid.ofRows
private theorem box30300_3_gram25_right_eq : splitChild? row30300Orientation.signs box30300_3_gram25_run0 0 0 5 6 (94193550441688) true = box30300_3_gram25_right := by decide +kernel

private def box30300_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram25_left.bind (run row30300Orientation.signs 11 0x86535362635265325361321053a831a6a68521658564))).map Grid.toRows)
private def box30300_3_gram26_run0 : Option (Grid 12) := box30300_3_gram26_run0Rows.map Grid.ofRows
private theorem box30300_3_gram26_run0_eq : (box30300_3_gram25_left.bind (run row30300Orientation.signs 11 0x86535362635265325361321053a831a6a68521658564)) = box30300_3_gram26_run0 := by decide +kernel

private theorem box30300_3_gram26_run : box30300_3_gram25_left.bind (run row30300Orientation.signs 11 0x86535362635265325361321053a831a6a68521658564) = box30300_3_gram26_run0 :=
  box30300_3_gram26_run0_eq

def box30300_3_gram26 : Tree 12 := .close 11 0x86535362635265325361321053a831a6a68521658564
private theorem box30300_3_gram26_checked : box30300_3_gram26.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram25_left = true :=
  Tree.checkToFrom_close_eq box30300_3_gram26_run (by decide +kernel)

private def box30300_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram25_right.bind (run row30300Orientation.signs 15 0x5321213031203210326531655362321053a831a6a68521658564a6546154))).map Grid.toRows)
private def box30300_3_gram27_run0 : Option (Grid 12) := box30300_3_gram27_run0Rows.map Grid.ofRows
private theorem box30300_3_gram27_run0_eq : (box30300_3_gram25_right.bind (run row30300Orientation.signs 15 0x5321213031203210326531655362321053a831a6a68521658564a6546154)) = box30300_3_gram27_run0 := by decide +kernel

private theorem box30300_3_gram27_run : box30300_3_gram25_right.bind (run row30300Orientation.signs 15 0x5321213031203210326531655362321053a831a6a68521658564a6546154) = box30300_3_gram27_run0 :=
  box30300_3_gram27_run0_eq

def box30300_3_gram27 : Tree 12 := .close 15 0x5321213031203210326531655362321053a831a6a68521658564a6546154
private theorem box30300_3_gram27_checked : box30300_3_gram27.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram25_right = true :=
  Tree.checkToFrom_close_eq box30300_3_gram27_run (by decide +kernel)

def box30300_3_gram25 : Tree 12 := .split 9 0xa3613120a195a68521658564a95491546154 5 6 (94193550441688) box30300_3_gram26 box30300_3_gram27
private theorem box30300_3_gram25_checked : box30300_3_gram25.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram23_right = true :=
  Tree.checkToFrom_split_eq box30300_3_gram25_run box30300_3_gram25_left_eq box30300_3_gram25_right_eq box30300_3_gram26_checked box30300_3_gram27_checked

def box30300_3_gram23 : Tree 12 := .split 0 0x0 4 5 (75714940659642) box30300_3_gram24 box30300_3_gram25
private theorem box30300_3_gram23_checked : box30300_3_gram23.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram19_right = true :=
  Tree.checkToFrom_split_eq box30300_3_gram23_run box30300_3_gram23_left_eq box30300_3_gram23_right_eq box30300_3_gram24_checked box30300_3_gram25_checked

def box30300_3_gram19 : Tree 12 := .split 3 0xa94121949154 5 6 (83141366829539) box30300_3_gram20 box30300_3_gram23
private theorem box30300_3_gram19_checked : box30300_3_gram19.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram18_left = true :=
  Tree.checkToFrom_split_eq box30300_3_gram19_run box30300_3_gram19_left_eq box30300_3_gram19_right_eq box30300_3_gram20_checked box30300_3_gram23_checked

private def box30300_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram18_right.bind (run row30300Orientation.signs 3 0x2194b5649154))).map Grid.toRows)
private def box30300_3_gram28_run0 : Option (Grid 12) := box30300_3_gram28_run0Rows.map Grid.ofRows
private theorem box30300_3_gram28_run0_eq : (box30300_3_gram18_right.bind (run row30300Orientation.signs 3 0x2194b5649154)) = box30300_3_gram28_run0 := by decide +kernel

private theorem box30300_3_gram28_run : box30300_3_gram18_right.bind (run row30300Orientation.signs 3 0x2194b5649154) = box30300_3_gram28_run0 :=
  box30300_3_gram28_run0_eq

private def box30300_3_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram28_run0 0 0 5 6 (83141366829539) false).map Grid.toRows)
private def box30300_3_gram28_left : Option (Grid 12) := box30300_3_gram28_leftRows.map Grid.ofRows
private theorem box30300_3_gram28_left_eq : splitChild? row30300Orientation.signs box30300_3_gram28_run0 0 0 5 6 (83141366829539) false = box30300_3_gram28_left := by decide +kernel

private def box30300_3_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram28_run0 0 0 5 6 (83141366829539) true).map Grid.toRows)
private def box30300_3_gram28_right : Option (Grid 12) := box30300_3_gram28_rightRows.map Grid.ofRows
private theorem box30300_3_gram28_right_eq : splitChild? row30300Orientation.signs box30300_3_gram28_run0 0 0 5 6 (83141366829539) true = box30300_3_gram28_right := by decide +kernel

private theorem box30300_3_gram29_run : box30300_3_gram28_left.bind (run row30300Orientation.signs 0 0x0) = box30300_3_gram28_left :=
  run_from_zero row30300Orientation.signs 0 box30300_3_gram28_left

private def box30300_3_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram28_left 0 0 4 5 (99269610860842) false).map Grid.toRows)
private def box30300_3_gram29_left : Option (Grid 12) := box30300_3_gram29_leftRows.map Grid.ofRows
private theorem box30300_3_gram29_left_eq : splitChild? row30300Orientation.signs box30300_3_gram28_left 0 0 4 5 (99269610860842) false = box30300_3_gram29_left := by decide +kernel

private def box30300_3_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram28_left 0 0 4 5 (99269610860842) true).map Grid.toRows)
private def box30300_3_gram29_right : Option (Grid 12) := box30300_3_gram29_rightRows.map Grid.ofRows
private theorem box30300_3_gram29_right_eq : splitChild? row30300Orientation.signs box30300_3_gram28_left 0 0 4 5 (99269610860842) true = box30300_3_gram29_right := by decide +kernel

private def box30300_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram29_left.bind (run row30300Orientation.signs 19 0x5362321031655361312053a8b5982165619498649654a36196513120a6852165856491546154))).map Grid.toRows)
private def box30300_3_gram30_run0 : Option (Grid 12) := box30300_3_gram30_run0Rows.map Grid.ofRows
private theorem box30300_3_gram30_run0_eq : (box30300_3_gram29_left.bind (run row30300Orientation.signs 19 0x5362321031655361312053a8b5982165619498649654a36196513120a6852165856491546154)) = box30300_3_gram30_run0 := by decide +kernel

private theorem box30300_3_gram30_run : box30300_3_gram29_left.bind (run row30300Orientation.signs 19 0x5362321031655361312053a8b5982165619498649654a36196513120a6852165856491546154) = box30300_3_gram30_run0 :=
  box30300_3_gram30_run0_eq

private def box30300_3_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram30_run0 0 0 5 6 (72089183217389) false).map Grid.toRows)
private def box30300_3_gram30_left : Option (Grid 12) := box30300_3_gram30_leftRows.map Grid.ofRows
private theorem box30300_3_gram30_left_eq : splitChild? row30300Orientation.signs box30300_3_gram30_run0 0 0 5 6 (72089183217389) false = box30300_3_gram30_left := by decide +kernel

private def box30300_3_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram30_run0 0 0 5 6 (72089183217389) true).map Grid.toRows)
private def box30300_3_gram30_right : Option (Grid 12) := box30300_3_gram30_rightRows.map Grid.ofRows
private theorem box30300_3_gram30_right_eq : splitChild? row30300Orientation.signs box30300_3_gram30_run0 0 0 5 6 (72089183217389) true = box30300_3_gram30_right := by decide +kernel

private def box30300_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram30_left.bind (run row30300Orientation.signs 5 0x53a8a3b7ba85b3658564))).map Grid.toRows)
private def box30300_3_gram31_run0 : Option (Grid 12) := box30300_3_gram31_run0Rows.map Grid.ofRows
private theorem box30300_3_gram31_run0_eq : (box30300_3_gram30_left.bind (run row30300Orientation.signs 5 0x53a8a3b7ba85b3658564)) = box30300_3_gram31_run0 := by decide +kernel

private theorem box30300_3_gram31_run : box30300_3_gram30_left.bind (run row30300Orientation.signs 5 0x53a8a3b7ba85b3658564) = box30300_3_gram31_run0 :=
  box30300_3_gram31_run0_eq

def box30300_3_gram31 : Tree 12 := .close 5 0x53a8a3b7ba85b3658564
private theorem box30300_3_gram31_checked : box30300_3_gram31.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram30_left = true :=
  Tree.checkToFrom_close_eq box30300_3_gram31_run (by decide +kernel)

private def box30300_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram30_right.bind (run row30300Orientation.signs 3 0x856353626352))).map Grid.toRows)
private def box30300_3_gram32_run0 : Option (Grid 12) := box30300_3_gram32_run0Rows.map Grid.ofRows
private theorem box30300_3_gram32_run0_eq : (box30300_3_gram30_right.bind (run row30300Orientation.signs 3 0x856353626352)) = box30300_3_gram32_run0 := by decide +kernel

private theorem box30300_3_gram32_run : box30300_3_gram30_right.bind (run row30300Orientation.signs 3 0x856353626352) = box30300_3_gram32_run0 :=
  box30300_3_gram32_run0_eq

def box30300_3_gram32 : Tree 12 := .close 3 0x856353626352
private theorem box30300_3_gram32_checked : box30300_3_gram32.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram30_right = true :=
  Tree.checkToFrom_close_eq box30300_3_gram32_run (by decide +kernel)

def box30300_3_gram30 : Tree 12 := .split 19 0x5362321031655361312053a8b5982165619498649654a36196513120a6852165856491546154 5 6 (72089183217389) box30300_3_gram31 box30300_3_gram32
private theorem box30300_3_gram30_checked : box30300_3_gram30.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram29_left = true :=
  Tree.checkToFrom_split_eq box30300_3_gram30_run box30300_3_gram30_left_eq box30300_3_gram30_right_eq box30300_3_gram31_checked box30300_3_gram32_checked

private def box30300_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram29_right.bind (run row30300Orientation.signs 22 0x536153a8a6b153a1ba61a3613120b598a1952165b19461949864a95496549651a941b4658564a65491546154))).map Grid.toRows)
private def box30300_3_gram33_run0 : Option (Grid 12) := box30300_3_gram33_run0Rows.map Grid.ofRows
private theorem box30300_3_gram33_run0_eq : (box30300_3_gram29_right.bind (run row30300Orientation.signs 22 0x536153a8a6b153a1ba61a3613120b598a1952165b19461949864a95496549651a941b4658564a65491546154)) = box30300_3_gram33_run0 := by decide +kernel

private theorem box30300_3_gram33_run : box30300_3_gram29_right.bind (run row30300Orientation.signs 22 0x536153a8a6b153a1ba61a3613120b598a1952165b19461949864a95496549651a941b4658564a65491546154) = box30300_3_gram33_run0 :=
  box30300_3_gram33_run0_eq

private def box30300_3_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram33_run0 0 0 5 6 (72089183217389) false).map Grid.toRows)
private def box30300_3_gram33_left : Option (Grid 12) := box30300_3_gram33_leftRows.map Grid.ofRows
private theorem box30300_3_gram33_left_eq : splitChild? row30300Orientation.signs box30300_3_gram33_run0 0 0 5 6 (72089183217389) false = box30300_3_gram33_left := by decide +kernel

private def box30300_3_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram33_run0 0 0 5 6 (72089183217389) true).map Grid.toRows)
private def box30300_3_gram33_right : Option (Grid 12) := box30300_3_gram33_rightRows.map Grid.ofRows
private theorem box30300_3_gram33_right_eq : splitChild? row30300Orientation.signs box30300_3_gram33_run0 0 0 5 6 (72089183217389) true = box30300_3_gram33_right := by decide +kernel

private def box30300_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram33_left.bind (run row30300Orientation.signs 17 0xa65353626352653263a1a3613120321053a831a6a195a6852165619485649654a941))).map Grid.toRows)
private def box30300_3_gram34_run0 : Option (Grid 12) := box30300_3_gram34_run0Rows.map Grid.ofRows
private theorem box30300_3_gram34_run0_eq : (box30300_3_gram33_left.bind (run row30300Orientation.signs 17 0xa65353626352653263a1a3613120321053a831a6a195a6852165619485649654a941)) = box30300_3_gram34_run0 := by decide +kernel

private theorem box30300_3_gram34_run : box30300_3_gram33_left.bind (run row30300Orientation.signs 17 0xa65353626352653263a1a3613120321053a831a6a195a6852165619485649654a941) = box30300_3_gram34_run0 :=
  box30300_3_gram34_run0_eq

def box30300_3_gram34 : Tree 12 := .close 17 0xa65353626352653263a1a3613120321053a831a6a195a6852165619485649654a941
private theorem box30300_3_gram34_checked : box30300_3_gram34.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram33_left = true :=
  Tree.checkToFrom_close_eq box30300_3_gram34_run (by decide +kernel)

private def box30300_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram33_right.bind (run row30300Orientation.signs 32 0x63a5a685859385639382536263529361321093b7b3a793a797b5b3856385316521949254ba735362a3613120321075ba53a8b598b3a7a195a685b3858265426531652165986485649654a361a941))).map Grid.toRows)
private def box30300_3_gram35_run0 : Option (Grid 12) := box30300_3_gram35_run0Rows.map Grid.ofRows
private theorem box30300_3_gram35_run0_eq : (box30300_3_gram33_right.bind (run row30300Orientation.signs 32 0x63a5a685859385639382536263529361321093b7b3a793a797b5b3856385316521949254ba735362a3613120321075ba53a8b598b3a7a195a685b3858265426531652165986485649654a361a941)) = box30300_3_gram35_run0 := by decide +kernel

private def box30300_3_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram35_run0.bind (run row30300Orientation.signs 7 0x63a5a68585938563938253626352))).map Grid.toRows)
private def box30300_3_gram35_run32 : Option (Grid 12) := box30300_3_gram35_run32Rows.map Grid.ofRows
private theorem box30300_3_gram35_run32_eq : (box30300_3_gram35_run0.bind (run row30300Orientation.signs 7 0x63a5a68585938563938253626352)) = box30300_3_gram35_run32 := by decide +kernel

private theorem box30300_3_gram35_run : box30300_3_gram33_right.bind (run row30300Orientation.signs 39 0x63a5a685859385639382536263529361321093b7b3a793a797b5b3856385316521949254ba735362a3613120321075ba53a8b598b3a7a195a685b3858265426531652165986485649654a361a941) = box30300_3_gram35_run32 :=
  run_from_eq row30300Orientation.signs 32 7 0x63a5a685859385639382536263529361321093b7b3a793a797b5b3856385316521949254ba735362a3613120321075ba53a8b598b3a7a195a685b3858265426531652165986485649654a361a941 box30300_3_gram35_run0_eq (box30300_3_gram35_run32_eq)

def box30300_3_gram35 : Tree 12 := .close 39 0x63a5a685859385639382536263529361321093b7b3a793a797b5b3856385316521949254ba735362a3613120321075ba53a8b598b3a7a195a685b3858265426531652165986485649654a361a941
private theorem box30300_3_gram35_checked : box30300_3_gram35.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram33_right = true :=
  Tree.checkToFrom_close_eq box30300_3_gram35_run (by decide +kernel)

def box30300_3_gram33 : Tree 12 := .split 22 0x536153a8a6b153a1ba61a3613120b598a1952165b19461949864a95496549651a941b4658564a65491546154 5 6 (72089183217389) box30300_3_gram34 box30300_3_gram35
private theorem box30300_3_gram33_checked : box30300_3_gram33.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram29_right = true :=
  Tree.checkToFrom_split_eq box30300_3_gram33_run box30300_3_gram33_left_eq box30300_3_gram33_right_eq box30300_3_gram34_checked box30300_3_gram35_checked

def box30300_3_gram29 : Tree 12 := .split 0 0x0 4 5 (99269610860842) box30300_3_gram30 box30300_3_gram33
private theorem box30300_3_gram29_checked : box30300_3_gram29.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram28_left = true :=
  Tree.checkToFrom_split_eq box30300_3_gram29_run box30300_3_gram29_left_eq box30300_3_gram29_right_eq box30300_3_gram30_checked box30300_3_gram33_checked

private theorem box30300_3_gram36_run : box30300_3_gram28_right.bind (run row30300Orientation.signs 0 0x0) = box30300_3_gram28_right :=
  run_from_zero row30300Orientation.signs 0 box30300_3_gram28_right

private def box30300_3_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram28_right 0 0 4 5 (99269610860842) false).map Grid.toRows)
private def box30300_3_gram36_left : Option (Grid 12) := box30300_3_gram36_leftRows.map Grid.ofRows
private theorem box30300_3_gram36_left_eq : splitChild? row30300Orientation.signs box30300_3_gram28_right 0 0 4 5 (99269610860842) false = box30300_3_gram36_left := by decide +kernel

private def box30300_3_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram28_right 0 0 4 5 (99269610860842) true).map Grid.toRows)
private def box30300_3_gram36_right : Option (Grid 12) := box30300_3_gram36_rightRows.map Grid.ofRows
private theorem box30300_3_gram36_right_eq : splitChild? row30300Orientation.signs box30300_3_gram28_right 0 0 4 5 (99269610860842) true = box30300_3_gram36_right := by decide +kernel

private def box30300_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram36_left.bind (run row30300Orientation.signs 7 0xa361a195a954a941312091542154))).map Grid.toRows)
private def box30300_3_gram37_run0 : Option (Grid 12) := box30300_3_gram37_run0Rows.map Grid.ofRows
private theorem box30300_3_gram37_run0_eq : (box30300_3_gram36_left.bind (run row30300Orientation.signs 7 0xa361a195a954a941312091542154)) = box30300_3_gram37_run0 := by decide +kernel

private theorem box30300_3_gram37_run : box30300_3_gram36_left.bind (run row30300Orientation.signs 7 0xa361a195a954a941312091542154) = box30300_3_gram37_run0 :=
  box30300_3_gram37_run0_eq

private def box30300_3_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram37_run0 0 0 5 6 (94193550441688) false).map Grid.toRows)
private def box30300_3_gram37_left : Option (Grid 12) := box30300_3_gram37_leftRows.map Grid.ofRows
private theorem box30300_3_gram37_left_eq : splitChild? row30300Orientation.signs box30300_3_gram37_run0 0 0 5 6 (94193550441688) false = box30300_3_gram37_left := by decide +kernel

private def box30300_3_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram37_run0 0 0 5 6 (94193550441688) true).map Grid.toRows)
private def box30300_3_gram37_right : Option (Grid 12) := box30300_3_gram37_rightRows.map Grid.ofRows
private theorem box30300_3_gram37_right_eq : splitChild? row30300Orientation.signs box30300_3_gram37_run0 0 0 5 6 (94193550441688) true = box30300_3_gram37_right := by decide +kernel

private def box30300_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram37_left.bind (run row30300Orientation.signs 16 0x856353626352321053a831655362a3613120321053a831a6a685216585646154))).map Grid.toRows)
private def box30300_3_gram38_run0 : Option (Grid 12) := box30300_3_gram38_run0Rows.map Grid.ofRows
private theorem box30300_3_gram38_run0_eq : (box30300_3_gram37_left.bind (run row30300Orientation.signs 16 0x856353626352321053a831655362a3613120321053a831a6a685216585646154)) = box30300_3_gram38_run0 := by decide +kernel

private theorem box30300_3_gram38_run : box30300_3_gram37_left.bind (run row30300Orientation.signs 16 0x856353626352321053a831655362a3613120321053a831a6a685216585646154) = box30300_3_gram38_run0 :=
  box30300_3_gram38_run0_eq

def box30300_3_gram38 : Tree 12 := .close 16 0x856353626352321053a831655362a3613120321053a831a6a685216585646154
private theorem box30300_3_gram38_checked : box30300_3_gram38.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram37_left = true :=
  Tree.checkToFrom_close_eq box30300_3_gram38_run (by decide +kernel)

private def box30300_3_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram37_right.bind (run row30300Orientation.signs 15 0xa6b1ba61b3613120b194618481548196b286b465826521658564a6549654))).map Grid.toRows)
private def box30300_3_gram39_run0 : Option (Grid 12) := box30300_3_gram39_run0Rows.map Grid.ofRows
private theorem box30300_3_gram39_run0_eq : (box30300_3_gram37_right.bind (run row30300Orientation.signs 15 0xa6b1ba61b3613120b194618481548196b286b465826521658564a6549654)) = box30300_3_gram39_run0 := by decide +kernel

private theorem box30300_3_gram39_run : box30300_3_gram37_right.bind (run row30300Orientation.signs 15 0xa6b1ba61b3613120b194618481548196b286b465826521658564a6549654) = box30300_3_gram39_run0 :=
  box30300_3_gram39_run0_eq

private def box30300_3_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram39_run0 0 0 4 5 (93380943310542) false).map Grid.toRows)
private def box30300_3_gram39_left : Option (Grid 12) := box30300_3_gram39_leftRows.map Grid.ofRows
private theorem box30300_3_gram39_left_eq : splitChild? row30300Orientation.signs box30300_3_gram39_run0 0 0 4 5 (93380943310542) false = box30300_3_gram39_left := by decide +kernel

private def box30300_3_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram39_run0 0 0 4 5 (93380943310542) true).map Grid.toRows)
private def box30300_3_gram39_right : Option (Grid 12) := box30300_3_gram39_rightRows.map Grid.ofRows
private theorem box30300_3_gram39_right_eq : splitChild? row30300Orientation.signs box30300_3_gram39_run0 0 0 4 5 (93380943310542) true = box30300_3_gram39_right := by decide +kernel

private def box30300_3_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram39_left.bind (run row30300Orientation.signs 30 0x32103298319893b7b3a797b5b385925481545362a36193613120321075ba93b853a8b59831a6a195a685826542652165619498648564a95496549154))).map Grid.toRows)
private def box30300_3_gram40_run0 : Option (Grid 12) := box30300_3_gram40_run0Rows.map Grid.ofRows
private theorem box30300_3_gram40_run0_eq : (box30300_3_gram39_left.bind (run row30300Orientation.signs 30 0x32103298319893b7b3a797b5b385925481545362a36193613120321075ba93b853a8b59831a6a195a685826542652165619498648564a95496549154)) = box30300_3_gram40_run0 := by decide +kernel

private theorem box30300_3_gram40_run : box30300_3_gram39_left.bind (run row30300Orientation.signs 30 0x32103298319893b7b3a797b5b385925481545362a36193613120321075ba93b853a8b59831a6a195a685826542652165619498648564a95496549154) = box30300_3_gram40_run0 :=
  box30300_3_gram40_run0_eq

def box30300_3_gram40 : Tree 12 := .close 30 0x32103298319893b7b3a797b5b385925481545362a36193613120321075ba93b853a8b59831a6a195a685826542652165619498648564a95496549154
private theorem box30300_3_gram40_checked : box30300_3_gram40.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram39_left = true :=
  Tree.checkToFrom_close_eq box30300_3_gram40_run (by decide +kernel)

private def box30300_3_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram39_right.bind (run row30300Orientation.signs 32 0x3298319893b7b3a792a597329761b361a361936131607130a210321063a872a893b7b3a7709692a5b38531a48763a04343825362a6526052a6b176a140a1a36150413160a210321063a8a19531a4a0434382a652605240a1a9415041a2103210a19531a4a043438240a1321031a4a043438240a1321031a4a0434382a941a0213210319663a893b7b3a797b571a5a195b3854365a0835362a6b1a361a941321075ba3196a195a94163a893b7b3a7809697b5a195b38580926052a6b1ba61a36153619061506190514051a94175ba96b863a853a8539872b6a195b265b594b19498548154a0526052a6b1ba61a36193615061a9415021312093b8a195b46582652165b1948564a954a6549654a254925491546154))).map Grid.toRows)
private def box30300_3_gram41_run0 : Option (Grid 12) := box30300_3_gram41_run0Rows.map Grid.ofRows
private theorem box30300_3_gram41_run0_eq : (box30300_3_gram39_right.bind (run row30300Orientation.signs 32 0x3298319893b7b3a792a597329761b361a361936131607130a210321063a872a893b7b3a7709692a5b38531a48763a04343825362a6526052a6b176a140a1a36150413160a210321063a8a19531a4a0434382a652605240a1a9415041a2103210a19531a4a043438240a1321031a4a043438240a1321031a4a0434382a941a0213210319663a893b7b3a797b571a5a195b3854365a0835362a6b1a361a941321075ba3196a195a94163a893b7b3a7809697b5a195b38580926052a6b1ba61a36153619061506190514051a94175ba96b863a853a8539872b6a195b265b594b19498548154a0526052a6b1ba61a36193615061a9415021312093b8a195b46582652165b1948564a954a6549654a254925491546154)) = box30300_3_gram41_run0 := by decide +kernel

private def box30300_3_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram41_run0.bind (run row30300Orientation.signs 32 0x3298319893b7b3a792a597329761b361a361936131607130a210321063a872a893b7b3a7709692a5b38531a48763a04343825362a6526052a6b176a140a1a36150413160a210321063a8a19531a4a0434382a652605240a1a9415041a2103210a19531a4a043438240a1321031a4a043438240a1321031a4a0434382a941a0213210319663a893b7b3a797b571a5a195b3854365a0835362a6b1a361a941321075ba3196a195a94163a893b7b3a7809697b5a195b38580926052a6b1ba61a36153619061506190514051a94175ba96b863a853a8))).map Grid.toRows)
private def box30300_3_gram41_run32 : Option (Grid 12) := box30300_3_gram41_run32Rows.map Grid.ofRows
private theorem box30300_3_gram41_run32_eq : (box30300_3_gram41_run0.bind (run row30300Orientation.signs 32 0x3298319893b7b3a792a597329761b361a361936131607130a210321063a872a893b7b3a7709692a5b38531a48763a04343825362a6526052a6b176a140a1a36150413160a210321063a8a19531a4a0434382a652605240a1a9415041a2103210a19531a4a043438240a1321031a4a043438240a1321031a4a0434382a941a0213210319663a893b7b3a797b571a5a195b3854365a0835362a6b1a361a941321075ba3196a195a94163a893b7b3a7809697b5a195b38580926052a6b1ba61a36153619061506190514051a94175ba96b863a853a8)) = box30300_3_gram41_run32 := by decide +kernel

private def box30300_3_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram41_run32.bind (run row30300Orientation.signs 32 0x3298319893b7b3a792a597329761b361a361936131607130a210321063a872a893b7b3a7709692a5b38531a48763a04343825362a6526052a6b176a140a1a36150413160a210321063a8a19531a4a0434382a652605240a1a9415041a2103210a19531a4a043438240a1321031a4a043438240a1321031a4a0434382a941a0213210319663a893b7b3a797b571a5a195b3854365))).map Grid.toRows)
private def box30300_3_gram41_run64 : Option (Grid 12) := box30300_3_gram41_run64Rows.map Grid.ofRows
private theorem box30300_3_gram41_run64_eq : (box30300_3_gram41_run32.bind (run row30300Orientation.signs 32 0x3298319893b7b3a792a597329761b361a361936131607130a210321063a872a893b7b3a7709692a5b38531a48763a04343825362a6526052a6b176a140a1a36150413160a210321063a8a19531a4a0434382a652605240a1a9415041a2103210a19531a4a043438240a1321031a4a043438240a1321031a4a0434382a941a0213210319663a893b7b3a797b571a5a195b3854365)) = box30300_3_gram41_run64 := by decide +kernel

private def box30300_3_gram41_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram41_run64.bind (run row30300Orientation.signs 32 0x3298319893b7b3a792a597329761b361a361936131607130a210321063a872a893b7b3a7709692a5b38531a48763a04343825362a6526052a6b176a140a1a36150413160a210321063a8a19531a4a0434382a652))).map Grid.toRows)
private def box30300_3_gram41_run96 : Option (Grid 12) := box30300_3_gram41_run96Rows.map Grid.ofRows
private theorem box30300_3_gram41_run96_eq : (box30300_3_gram41_run64.bind (run row30300Orientation.signs 32 0x3298319893b7b3a792a597329761b361a361936131607130a210321063a872a893b7b3a7709692a5b38531a48763a04343825362a6526052a6b176a140a1a36150413160a210321063a8a19531a4a0434382a652)) = box30300_3_gram41_run96 := by decide +kernel

private def box30300_3_gram41_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram41_run96.bind (run row30300Orientation.signs 10 0x3298319893b7b3a792a597329761b361a3619361))).map Grid.toRows)
private def box30300_3_gram41_run128 : Option (Grid 12) := box30300_3_gram41_run128Rows.map Grid.ofRows
private theorem box30300_3_gram41_run128_eq : (box30300_3_gram41_run96.bind (run row30300Orientation.signs 10 0x3298319893b7b3a792a597329761b361a3619361)) = box30300_3_gram41_run128 := by decide +kernel

private theorem box30300_3_gram41_run : box30300_3_gram39_right.bind (run row30300Orientation.signs 138 0x3298319893b7b3a792a597329761b361a361936131607130a210321063a872a893b7b3a7709692a5b38531a48763a04343825362a6526052a6b176a140a1a36150413160a210321063a8a19531a4a0434382a652605240a1a9415041a2103210a19531a4a043438240a1321031a4a043438240a1321031a4a0434382a941a0213210319663a893b7b3a797b571a5a195b3854365a0835362a6b1a361a941321075ba3196a195a94163a893b7b3a7809697b5a195b38580926052a6b1ba61a36153619061506190514051a94175ba96b863a853a8539872b6a195b265b594b19498548154a0526052a6b1ba61a36193615061a9415021312093b8a195b46582652165b1948564a954a6549654a254925491546154) = box30300_3_gram41_run128 :=
  run_from_eq row30300Orientation.signs 32 106 0x3298319893b7b3a792a597329761b361a361936131607130a210321063a872a893b7b3a7709692a5b38531a48763a04343825362a6526052a6b176a140a1a36150413160a210321063a8a19531a4a0434382a652605240a1a9415041a2103210a19531a4a043438240a1321031a4a043438240a1321031a4a0434382a941a0213210319663a893b7b3a797b571a5a195b3854365a0835362a6b1a361a941321075ba3196a195a94163a893b7b3a7809697b5a195b38580926052a6b1ba61a36153619061506190514051a94175ba96b863a853a8539872b6a195b265b594b19498548154a0526052a6b1ba61a36193615061a9415021312093b8a195b46582652165b1948564a954a6549654a254925491546154 box30300_3_gram41_run0_eq (run_from_eq row30300Orientation.signs 32 74 0x3298319893b7b3a792a597329761b361a361936131607130a210321063a872a893b7b3a7709692a5b38531a48763a04343825362a6526052a6b176a140a1a36150413160a210321063a8a19531a4a0434382a652605240a1a9415041a2103210a19531a4a043438240a1321031a4a043438240a1321031a4a0434382a941a0213210319663a893b7b3a797b571a5a195b3854365a0835362a6b1a361a941321075ba3196a195a94163a893b7b3a7809697b5a195b38580926052a6b1ba61a36153619061506190514051a94175ba96b863a853a8 box30300_3_gram41_run32_eq (run_from_eq row30300Orientation.signs 32 42 0x3298319893b7b3a792a597329761b361a361936131607130a210321063a872a893b7b3a7709692a5b38531a48763a04343825362a6526052a6b176a140a1a36150413160a210321063a8a19531a4a0434382a652605240a1a9415041a2103210a19531a4a043438240a1321031a4a043438240a1321031a4a0434382a941a0213210319663a893b7b3a797b571a5a195b3854365 box30300_3_gram41_run64_eq (run_from_eq row30300Orientation.signs 32 10 0x3298319893b7b3a792a597329761b361a361936131607130a210321063a872a893b7b3a7709692a5b38531a48763a04343825362a6526052a6b176a140a1a36150413160a210321063a8a19531a4a0434382a652 box30300_3_gram41_run96_eq (box30300_3_gram41_run128_eq))))

private def box30300_3_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram41_run128 0 0 5 6 (99719642247763) false).map Grid.toRows)
private def box30300_3_gram41_left : Option (Grid 12) := box30300_3_gram41_leftRows.map Grid.ofRows
private theorem box30300_3_gram41_left_eq : splitChild? row30300Orientation.signs box30300_3_gram41_run128 0 0 5 6 (99719642247763) false = box30300_3_gram41_left := by decide +kernel

private def box30300_3_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram41_run128 0 0 5 6 (99719642247763) true).map Grid.toRows)
private def box30300_3_gram41_right : Option (Grid 12) := box30300_3_gram41_rightRows.map Grid.ofRows
private theorem box30300_3_gram41_right_eq : splitChild? row30300Orientation.signs box30300_3_gram41_run128 0 0 5 6 (99719642247763) true = box30300_3_gram41_right := by decide +kernel

private def box30300_3_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram41_left.bind (run row30300Orientation.signs 1 0x3120))).map Grid.toRows)
private def box30300_3_gram42_run0 : Option (Grid 12) := box30300_3_gram42_run0Rows.map Grid.ofRows
private theorem box30300_3_gram42_run0_eq : (box30300_3_gram41_left.bind (run row30300Orientation.signs 1 0x3120)) = box30300_3_gram42_run0 := by decide +kernel

private theorem box30300_3_gram42_run : box30300_3_gram41_left.bind (run row30300Orientation.signs 1 0x3120) = box30300_3_gram42_run0 :=
  box30300_3_gram42_run0_eq

def box30300_3_gram42 : Tree 12 := .close 1 0x3120
private theorem box30300_3_gram42_checked : box30300_3_gram42.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram41_left = true :=
  Tree.checkToFrom_close_eq box30300_3_gram42_run (by decide +kernel)

private def box30300_3_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram41_right.bind (run row30300Orientation.signs 1 0x3120))).map Grid.toRows)
private def box30300_3_gram43_run0 : Option (Grid 12) := box30300_3_gram43_run0Rows.map Grid.ofRows
private theorem box30300_3_gram43_run0_eq : (box30300_3_gram41_right.bind (run row30300Orientation.signs 1 0x3120)) = box30300_3_gram43_run0 := by decide +kernel

private theorem box30300_3_gram43_run : box30300_3_gram41_right.bind (run row30300Orientation.signs 1 0x3120) = box30300_3_gram43_run0 :=
  box30300_3_gram43_run0_eq

def box30300_3_gram43 : Tree 12 := .close 1 0x3120
private theorem box30300_3_gram43_checked : box30300_3_gram43.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram41_right = true :=
  Tree.checkToFrom_close_eq box30300_3_gram43_run (by decide +kernel)

def box30300_3_gram41 : Tree 12 := .split 138 0x3298319893b7b3a792a597329761b361a361936131607130a210321063a872a893b7b3a7709692a5b38531a48763a04343825362a6526052a6b176a140a1a36150413160a210321063a8a19531a4a0434382a652605240a1a9415041a2103210a19531a4a043438240a1321031a4a043438240a1321031a4a0434382a941a0213210319663a893b7b3a797b571a5a195b3854365a0835362a6b1a361a941321075ba3196a195a94163a893b7b3a7809697b5a195b38580926052a6b1ba61a36153619061506190514051a94175ba96b863a853a8539872b6a195b265b594b19498548154a0526052a6b1ba61a36193615061a9415021312093b8a195b46582652165b1948564a954a6549654a254925491546154 5 6 (99719642247763) box30300_3_gram42 box30300_3_gram43
private theorem box30300_3_gram41_checked : box30300_3_gram41.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram39_right = true :=
  Tree.checkToFrom_split_eq box30300_3_gram41_run box30300_3_gram41_left_eq box30300_3_gram41_right_eq box30300_3_gram42_checked box30300_3_gram43_checked

def box30300_3_gram39 : Tree 12 := .split 15 0xa6b1ba61b3613120b194618481548196b286b465826521658564a6549654 4 5 (93380943310542) box30300_3_gram40 box30300_3_gram41
private theorem box30300_3_gram39_checked : box30300_3_gram39.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram37_right = true :=
  Tree.checkToFrom_split_eq box30300_3_gram39_run box30300_3_gram39_left_eq box30300_3_gram39_right_eq box30300_3_gram40_checked box30300_3_gram41_checked

def box30300_3_gram37 : Tree 12 := .split 7 0xa361a195a954a941312091542154 5 6 (94193550441688) box30300_3_gram38 box30300_3_gram39
private theorem box30300_3_gram37_checked : box30300_3_gram37.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram36_left = true :=
  Tree.checkToFrom_split_eq box30300_3_gram37_run box30300_3_gram37_left_eq box30300_3_gram37_right_eq box30300_3_gram38_checked box30300_3_gram39_checked

private def box30300_3_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram36_right.bind (run row30300Orientation.signs 15 0xa195a941a195a941a195a941a195b194a9549051a941b465965491545042))).map Grid.toRows)
private def box30300_3_gram44_run0 : Option (Grid 12) := box30300_3_gram44_run0Rows.map Grid.ofRows
private theorem box30300_3_gram44_run0_eq : (box30300_3_gram36_right.bind (run row30300Orientation.signs 15 0xa195a941a195a941a195a941a195b194a9549051a941b465965491545042)) = box30300_3_gram44_run0 := by decide +kernel

private theorem box30300_3_gram44_run : box30300_3_gram36_right.bind (run row30300Orientation.signs 15 0xa195a941a195a941a195a941a195b194a9549051a941b465965491545042) = box30300_3_gram44_run0 :=
  box30300_3_gram44_run0_eq

private def box30300_3_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram44_run0 0 0 5 6 (94193550441688) false).map Grid.toRows)
private def box30300_3_gram44_left : Option (Grid 12) := box30300_3_gram44_leftRows.map Grid.ofRows
private theorem box30300_3_gram44_left_eq : splitChild? row30300Orientation.signs box30300_3_gram44_run0 0 0 5 6 (94193550441688) false = box30300_3_gram44_left := by decide +kernel

private def box30300_3_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram44_run0 0 0 5 6 (94193550441688) true).map Grid.toRows)
private def box30300_3_gram44_right : Option (Grid 12) := box30300_3_gram44_rightRows.map Grid.ofRows
private theorem box30300_3_gram44_right_eq : splitChild? row30300Orientation.signs box30300_3_gram44_run0 0 0 5 6 (94193550441688) true = box30300_3_gram44_right := by decide +kernel

private def box30300_3_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram44_left.bind (run row30300Orientation.signs 8 0xa361936193b8b3613120b1652165a6b1))).map Grid.toRows)
private def box30300_3_gram45_run0 : Option (Grid 12) := box30300_3_gram45_run0Rows.map Grid.ofRows
private theorem box30300_3_gram45_run0_eq : (box30300_3_gram44_left.bind (run row30300Orientation.signs 8 0xa361936193b8b3613120b1652165a6b1)) = box30300_3_gram45_run0 := by decide +kernel

private theorem box30300_3_gram45_run : box30300_3_gram44_left.bind (run row30300Orientation.signs 8 0xa361936193b8b3613120b1652165a6b1) = box30300_3_gram45_run0 :=
  box30300_3_gram45_run0_eq

private def box30300_3_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram45_run0 0 0 4 5 (105158278411142) false).map Grid.toRows)
private def box30300_3_gram45_left : Option (Grid 12) := box30300_3_gram45_leftRows.map Grid.ofRows
private theorem box30300_3_gram45_left_eq : splitChild? row30300Orientation.signs box30300_3_gram45_run0 0 0 4 5 (105158278411142) false = box30300_3_gram45_left := by decide +kernel

private def box30300_3_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram45_run0 0 0 4 5 (105158278411142) true).map Grid.toRows)
private def box30300_3_gram45_right : Option (Grid 12) := box30300_3_gram45_rightRows.map Grid.ofRows
private theorem box30300_3_gram45_right_eq : splitChild? row30300Orientation.signs box30300_3_gram45_run0 0 0 4 5 (105158278411142) true = box30300_3_gram45_right := by decide +kernel

private def box30300_3_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram45_left.bind (run row30300Orientation.signs 28 0xa2858265856465838563a253a243438253626352321031652165619421949654925453619651312053a85398826542652165856491546154))).map Grid.toRows)
private def box30300_3_gram46_run0 : Option (Grid 12) := box30300_3_gram46_run0Rows.map Grid.ofRows
private theorem box30300_3_gram46_run0_eq : (box30300_3_gram45_left.bind (run row30300Orientation.signs 28 0xa2858265856465838563a253a243438253626352321031652165619421949654925453619651312053a85398826542652165856491546154)) = box30300_3_gram46_run0 := by decide +kernel

private theorem box30300_3_gram46_run : box30300_3_gram45_left.bind (run row30300Orientation.signs 28 0xa2858265856465838563a253a243438253626352321031652165619421949654925453619651312053a85398826542652165856491546154) = box30300_3_gram46_run0 :=
  box30300_3_gram46_run0_eq

def box30300_3_gram46 : Tree 12 := .close 28 0xa2858265856465838563a253a243438253626352321031652165619421949654925453619651312053a85398826542652165856491546154
private theorem box30300_3_gram46_checked : box30300_3_gram46.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram45_left = true :=
  Tree.checkToFrom_close_eq box30300_3_gram46_run (by decide +kernel)

private def box30300_3_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram45_right.bind (run row30300Orientation.signs 32 0x93b7b3a7a395536297329761b3619361a9417130321063a893b73196a195219472637063a6b176a1b361321097ba93b7b3a7319697b592a571a56052ba61b361a361a9415021312075ba96b863a8b59893a797b5a1952165b594b1942194618498548154a6b1ba61a361a941a195b4658165b1948564a6549654a25491546154))).map Grid.toRows)
private def box30300_3_gram47_run0 : Option (Grid 12) := box30300_3_gram47_run0Rows.map Grid.ofRows
private theorem box30300_3_gram47_run0_eq : (box30300_3_gram45_right.bind (run row30300Orientation.signs 32 0x93b7b3a7a395536297329761b3619361a9417130321063a893b73196a195219472637063a6b176a1b361321097ba93b7b3a7319697b592a571a56052ba61b361a361a9415021312075ba96b863a8b59893a797b5a1952165b594b1942194618498548154a6b1ba61a361a941a195b4658165b1948564a6549654a25491546154)) = box30300_3_gram47_run0 := by decide +kernel

private def box30300_3_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram47_run0.bind (run row30300Orientation.signs 32 0x93b7b3a7a395536297329761b3619361a9417130321063a893b73196a195219472637063a6b176a1b361321097ba93b7b3a7319697b592a571a56052ba61b361))).map Grid.toRows)
private def box30300_3_gram47_run32 : Option (Grid 12) := box30300_3_gram47_run32Rows.map Grid.ofRows
private theorem box30300_3_gram47_run32_eq : (box30300_3_gram47_run0.bind (run row30300Orientation.signs 32 0x93b7b3a7a395536297329761b3619361a9417130321063a893b73196a195219472637063a6b176a1b361321097ba93b7b3a7319697b592a571a56052ba61b361)) = box30300_3_gram47_run32 := by decide +kernel

private theorem box30300_3_gram47_run : box30300_3_gram45_right.bind (run row30300Orientation.signs 64 0x93b7b3a7a395536297329761b3619361a9417130321063a893b73196a195219472637063a6b176a1b361321097ba93b7b3a7319697b592a571a56052ba61b361a361a9415021312075ba96b863a8b59893a797b5a1952165b594b1942194618498548154a6b1ba61a361a941a195b4658165b1948564a6549654a25491546154) = box30300_3_gram47_run32 :=
  run_from_eq row30300Orientation.signs 32 32 0x93b7b3a7a395536297329761b3619361a9417130321063a893b73196a195219472637063a6b176a1b361321097ba93b7b3a7319697b592a571a56052ba61b361a361a9415021312075ba96b863a8b59893a797b5a1952165b594b1942194618498548154a6b1ba61a361a941a195b4658165b1948564a6549654a25491546154 box30300_3_gram47_run0_eq (box30300_3_gram47_run32_eq)

def box30300_3_gram47 : Tree 12 := .close 64 0x93b7b3a7a395536297329761b3619361a9417130321063a893b73196a195219472637063a6b176a1b361321097ba93b7b3a7319697b592a571a56052ba61b361a361a9415021312075ba96b863a8b59893a797b5a1952165b594b1942194618498548154a6b1ba61a361a941a195b4658165b1948564a6549654a25491546154
private theorem box30300_3_gram47_checked : box30300_3_gram47.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram45_right = true :=
  Tree.checkToFrom_close_eq box30300_3_gram47_run (by decide +kernel)

def box30300_3_gram45 : Tree 12 := .split 8 0xa361936193b8b3613120b1652165a6b1 4 5 (105158278411142) box30300_3_gram46 box30300_3_gram47
private theorem box30300_3_gram45_checked : box30300_3_gram45.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram44_left = true :=
  Tree.checkToFrom_split_eq box30300_3_gram45_run box30300_3_gram45_left_eq box30300_3_gram45_right_eq box30300_3_gram46_checked box30300_3_gram47_checked

private def box30300_3_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram44_right.bind (run row30300Orientation.signs 32 0x532121303120321053983298319893b7b3a7b3a592a5a36598649354a243a38243825362976171303210319670969063439276a19361906196b863a893b7b3a7319697b571a575a4986460525042a6b1ba61b361a361312075ba96b863a893a742b697b5a1957465b265216575a4b594b1946184b8648154ba61a361a941312093b853a8b286a1958195b4657465a2658265b165216598648564a6549654a6b1a941))).map Grid.toRows)
private def box30300_3_gram48_run0 : Option (Grid 12) := box30300_3_gram48_run0Rows.map Grid.ofRows
private theorem box30300_3_gram48_run0_eq : (box30300_3_gram44_right.bind (run row30300Orientation.signs 32 0x532121303120321053983298319893b7b3a7b3a592a5a36598649354a243a38243825362976171303210319670969063439276a19361906196b863a893b7b3a7319697b571a575a4986460525042a6b1ba61b361a361312075ba96b863a893a742b697b5a1957465b265216575a4b594b1946184b8648154ba61a361a941312093b853a8b286a1958195b4657465a2658265b165216598648564a6549654a6b1a941)) = box30300_3_gram48_run0 := by decide +kernel

private def box30300_3_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram48_run0.bind (run row30300Orientation.signs 32 0x532121303120321053983298319893b7b3a7b3a592a5a36598649354a243a38243825362976171303210319670969063439276a19361906196b863a893b7b3a7319697b571a575a4986460525042a6b1ba61b361a361312075ba96b863a893a742b6))).map Grid.toRows)
private def box30300_3_gram48_run32 : Option (Grid 12) := box30300_3_gram48_run32Rows.map Grid.ofRows
private theorem box30300_3_gram48_run32_eq : (box30300_3_gram48_run0.bind (run row30300Orientation.signs 32 0x532121303120321053983298319893b7b3a7b3a592a5a36598649354a243a38243825362976171303210319670969063439276a19361906196b863a893b7b3a7319697b571a575a4986460525042a6b1ba61b361a361312075ba96b863a893a742b6)) = box30300_3_gram48_run32 := by decide +kernel

private def box30300_3_gram48_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram48_run32.bind (run row30300Orientation.signs 17 0x532121303120321053983298319893b7b3a7b3a592a5a36598649354a243a3824382))).map Grid.toRows)
private def box30300_3_gram48_run64 : Option (Grid 12) := box30300_3_gram48_run64Rows.map Grid.ofRows
private theorem box30300_3_gram48_run64_eq : (box30300_3_gram48_run32.bind (run row30300Orientation.signs 17 0x532121303120321053983298319893b7b3a7b3a592a5a36598649354a243a3824382)) = box30300_3_gram48_run64 := by decide +kernel

private theorem box30300_3_gram48_run : box30300_3_gram44_right.bind (run row30300Orientation.signs 81 0x532121303120321053983298319893b7b3a7b3a592a5a36598649354a243a38243825362976171303210319670969063439276a19361906196b863a893b7b3a7319697b571a575a4986460525042a6b1ba61b361a361312075ba96b863a893a742b697b5a1957465b265216575a4b594b1946184b8648154ba61a361a941312093b853a8b286a1958195b4657465a2658265b165216598648564a6549654a6b1a941) = box30300_3_gram48_run64 :=
  run_from_eq row30300Orientation.signs 32 49 0x532121303120321053983298319893b7b3a7b3a592a5a36598649354a243a38243825362976171303210319670969063439276a19361906196b863a893b7b3a7319697b571a575a4986460525042a6b1ba61b361a361312075ba96b863a893a742b697b5a1957465b265216575a4b594b1946184b8648154ba61a361a941312093b853a8b286a1958195b4657465a2658265b165216598648564a6549654a6b1a941 box30300_3_gram48_run0_eq (run_from_eq row30300Orientation.signs 32 17 0x532121303120321053983298319893b7b3a7b3a592a5a36598649354a243a38243825362976171303210319670969063439276a19361906196b863a893b7b3a7319697b571a575a4986460525042a6b1ba61b361a361312075ba96b863a893a742b6 box30300_3_gram48_run32_eq (box30300_3_gram48_run64_eq))

def box30300_3_gram48 : Tree 12 := .close 81 0x532121303120321053983298319893b7b3a7b3a592a5a36598649354a243a38243825362976171303210319670969063439276a19361906196b863a893b7b3a7319697b571a575a4986460525042a6b1ba61b361a361312075ba96b863a893a742b697b5a1957465b265216575a4b594b1946184b8648154ba61a361a941312093b853a8b286a1958195b4657465a2658265b165216598648564a6549654a6b1a941
private theorem box30300_3_gram48_checked : box30300_3_gram48.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram44_right = true :=
  Tree.checkToFrom_close_eq box30300_3_gram48_run (by decide +kernel)

def box30300_3_gram44 : Tree 12 := .split 15 0xa195a941a195a941a195a941a195b194a9549051a941b465965491545042 5 6 (94193550441688) box30300_3_gram45 box30300_3_gram48
private theorem box30300_3_gram44_checked : box30300_3_gram44.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram36_right = true :=
  Tree.checkToFrom_split_eq box30300_3_gram44_run box30300_3_gram44_left_eq box30300_3_gram44_right_eq box30300_3_gram45_checked box30300_3_gram48_checked

def box30300_3_gram36 : Tree 12 := .split 0 0x0 4 5 (99269610860842) box30300_3_gram37 box30300_3_gram44
private theorem box30300_3_gram36_checked : box30300_3_gram36.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram28_right = true :=
  Tree.checkToFrom_split_eq box30300_3_gram36_run box30300_3_gram36_left_eq box30300_3_gram36_right_eq box30300_3_gram37_checked box30300_3_gram44_checked

def box30300_3_gram28 : Tree 12 := .split 3 0x2194b5649154 5 6 (83141366829539) box30300_3_gram29 box30300_3_gram36
private theorem box30300_3_gram28_checked : box30300_3_gram28.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram18_right = true :=
  Tree.checkToFrom_split_eq box30300_3_gram28_run box30300_3_gram28_left_eq box30300_3_gram28_right_eq box30300_3_gram29_checked box30300_3_gram36_checked

def box30300_3_gram18 : Tree 12 := .split 0 0x0 4 5 (87492275760242) box30300_3_gram19 box30300_3_gram28
theorem box30300_3_gram18_checked : box30300_3_gram18.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram6_right = true :=
  Tree.checkToFrom_split_eq box30300_3_gram18_run box30300_3_gram18_left_eq box30300_3_gram18_right_eq box30300_3_gram19_checked box30300_3_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
