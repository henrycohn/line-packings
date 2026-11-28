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
private theorem box30300_4_gram18_run : box30300_4_gram6_right.bind (run row30300Orientation.signs 0 0x0) = box30300_4_gram6_right :=
  run_from_zero row30300Orientation.signs 0 box30300_4_gram6_right

private def box30300_4_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram6_right 0 0 4 5 (88303735957384) false).map Grid.toRows)
private def box30300_4_gram18_left : Option (Grid 12) := box30300_4_gram18_leftRows.map Grid.ofRows
private theorem box30300_4_gram18_left_eq : splitChild? row30300Orientation.signs box30300_4_gram6_right 0 0 4 5 (88303735957384) false = box30300_4_gram18_left := by decide +kernel

private def box30300_4_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram6_right 0 0 4 5 (88303735957384) true).map Grid.toRows)
private def box30300_4_gram18_right : Option (Grid 12) := box30300_4_gram18_rightRows.map Grid.ofRows
private theorem box30300_4_gram18_right_eq : splitChild? row30300Orientation.signs box30300_4_gram6_right 0 0 4 5 (88303735957384) true = box30300_4_gram18_right := by decide +kernel

private def box30300_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram18_left.bind (run row30300Orientation.signs 3 0xa94121949154))).map Grid.toRows)
private def box30300_4_gram19_run0 : Option (Grid 12) := box30300_4_gram19_run0Rows.map Grid.ofRows
private theorem box30300_4_gram19_run0_eq : (box30300_4_gram18_left.bind (run row30300Orientation.signs 3 0xa94121949154)) = box30300_4_gram19_run0 := by decide +kernel

private theorem box30300_4_gram19_run : box30300_4_gram18_left.bind (run row30300Orientation.signs 3 0xa94121949154) = box30300_4_gram19_run0 :=
  box30300_4_gram19_run0_eq

private def box30300_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram19_run0 0 0 5 6 (83551233910168) false).map Grid.toRows)
private def box30300_4_gram19_left : Option (Grid 12) := box30300_4_gram19_leftRows.map Grid.ofRows
private theorem box30300_4_gram19_left_eq : splitChild? row30300Orientation.signs box30300_4_gram19_run0 0 0 5 6 (83551233910168) false = box30300_4_gram19_left := by decide +kernel

private def box30300_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram19_run0 0 0 5 6 (83551233910168) true).map Grid.toRows)
private def box30300_4_gram19_right : Option (Grid 12) := box30300_4_gram19_rightRows.map Grid.ofRows
private theorem box30300_4_gram19_right_eq : splitChild? row30300Orientation.signs box30300_4_gram19_run0 0 0 5 6 (83551233910168) true = box30300_4_gram19_right := by decide +kernel

private def box30300_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram19_left.bind (run row30300Orientation.signs 7 0x53a8a36196515386a68585646154))).map Grid.toRows)
private def box30300_4_gram20_run0 : Option (Grid 12) := box30300_4_gram20_run0Rows.map Grid.ofRows
private theorem box30300_4_gram20_run0_eq : (box30300_4_gram19_left.bind (run row30300Orientation.signs 7 0x53a8a36196515386a68585646154)) = box30300_4_gram20_run0 := by decide +kernel

private theorem box30300_4_gram20_run : box30300_4_gram19_left.bind (run row30300Orientation.signs 7 0x53a8a36196515386a68585646154) = box30300_4_gram20_run0 :=
  box30300_4_gram20_run0_eq

private def box30300_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram20_run0 0 0 4 5 (76570603285805) false).map Grid.toRows)
private def box30300_4_gram20_left : Option (Grid 12) := box30300_4_gram20_leftRows.map Grid.ofRows
private theorem box30300_4_gram20_left_eq : splitChild? row30300Orientation.signs box30300_4_gram20_run0 0 0 4 5 (76570603285805) false = box30300_4_gram20_left := by decide +kernel

private def box30300_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram20_run0 0 0 4 5 (76570603285805) true).map Grid.toRows)
private def box30300_4_gram20_right : Option (Grid 12) := box30300_4_gram20_rightRows.map Grid.ofRows
private theorem box30300_4_gram20_right_eq : splitChild? row30300Orientation.signs box30300_4_gram20_run0 0 0 4 5 (76570603285805) true = box30300_4_gram20_right := by decide +kernel

private def box30300_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram20_left.bind (run row30300Orientation.signs 15 0xa3b7ba61b361a3613120b198816531652165619498648564a65496549154))).map Grid.toRows)
private def box30300_4_gram21_run0 : Option (Grid 12) := box30300_4_gram21_run0Rows.map Grid.ofRows
private theorem box30300_4_gram21_run0_eq : (box30300_4_gram20_left.bind (run row30300Orientation.signs 15 0xa3b7ba61b361a3613120b198816531652165619498648564a65496549154)) = box30300_4_gram21_run0 := by decide +kernel

private theorem box30300_4_gram21_run : box30300_4_gram20_left.bind (run row30300Orientation.signs 15 0xa3b7ba61b361a3613120b198816531652165619498648564a65496549154) = box30300_4_gram21_run0 :=
  box30300_4_gram21_run0_eq

def box30300_4_gram21 : Tree 12 := .close 15 0xa3b7ba61b361a3613120b198816531652165619498648564a65496549154
private theorem box30300_4_gram21_checked : box30300_4_gram21.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram20_left = true :=
  Tree.checkToFrom_close_eq box30300_4_gram21_run (by decide +kernel)

private def box30300_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram20_right.bind (run row30300Orientation.signs 27 0xa65353626352a631321053a8a3b73165ba61b361a3615361312053a8b198a195316521658194619498648564a954a654965491548154))).map Grid.toRows)
private def box30300_4_gram22_run0 : Option (Grid 12) := box30300_4_gram22_run0Rows.map Grid.ofRows
private theorem box30300_4_gram22_run0_eq : (box30300_4_gram20_right.bind (run row30300Orientation.signs 27 0xa65353626352a631321053a8a3b73165ba61b361a3615361312053a8b198a195316521658194619498648564a954a654965491548154)) = box30300_4_gram22_run0 := by decide +kernel

private theorem box30300_4_gram22_run : box30300_4_gram20_right.bind (run row30300Orientation.signs 27 0xa65353626352a631321053a8a3b73165ba61b361a3615361312053a8b198a195316521658194619498648564a954a654965491548154) = box30300_4_gram22_run0 :=
  box30300_4_gram22_run0_eq

def box30300_4_gram22 : Tree 12 := .close 27 0xa65353626352a631321053a8a3b73165ba61b361a3615361312053a8b198a195316521658194619498648564a954a654965491548154
private theorem box30300_4_gram22_checked : box30300_4_gram22.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram20_right = true :=
  Tree.checkToFrom_close_eq box30300_4_gram22_run (by decide +kernel)

def box30300_4_gram20 : Tree 12 := .split 7 0x53a8a36196515386a68585646154 4 5 (76570603285805) box30300_4_gram21 box30300_4_gram22
private theorem box30300_4_gram20_checked : box30300_4_gram20.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram19_left = true :=
  Tree.checkToFrom_split_eq box30300_4_gram20_run box30300_4_gram20_left_eq box30300_4_gram20_right_eq box30300_4_gram21_checked box30300_4_gram22_checked

private theorem box30300_4_gram23_run : box30300_4_gram19_right.bind (run row30300Orientation.signs 0 0x0) = box30300_4_gram19_right :=
  run_from_zero row30300Orientation.signs 0 box30300_4_gram19_right

private def box30300_4_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram19_right 0 0 4 5 (76570603285805) false).map Grid.toRows)
private def box30300_4_gram23_left : Option (Grid 12) := box30300_4_gram23_leftRows.map Grid.ofRows
private theorem box30300_4_gram23_left_eq : splitChild? row30300Orientation.signs box30300_4_gram19_right 0 0 4 5 (76570603285805) false = box30300_4_gram23_left := by decide +kernel

private def box30300_4_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram19_right 0 0 4 5 (76570603285805) true).map Grid.toRows)
private def box30300_4_gram23_right : Option (Grid 12) := box30300_4_gram23_rightRows.map Grid.ofRows
private theorem box30300_4_gram23_right_eq : splitChild? row30300Orientation.signs box30300_4_gram19_right 0 0 4 5 (76570603285805) true = box30300_4_gram23_right := by decide +kernel

private def box30300_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram23_left.bind (run row30300Orientation.signs 32 0x6532321053a831a6a6858563536263523210a3653165536263523210316553623120321053a831a6a19521656194a954a65496542154a3619651a9413120a68542658564915461542154))).map Grid.toRows)
private def box30300_4_gram24_run0 : Option (Grid 12) := box30300_4_gram24_run0Rows.map Grid.ofRows
private theorem box30300_4_gram24_run0_eq : (box30300_4_gram23_left.bind (run row30300Orientation.signs 32 0x6532321053a831a6a6858563536263523210a3653165536263523210316553623120321053a831a6a19521656194a954a65496542154a3619651a9413120a68542658564915461542154)) = box30300_4_gram24_run0 := by decide +kernel

private def box30300_4_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram24_run0.bind (run row30300Orientation.signs 5 0x6532321053a831a6a685))).map Grid.toRows)
private def box30300_4_gram24_run32 : Option (Grid 12) := box30300_4_gram24_run32Rows.map Grid.ofRows
private theorem box30300_4_gram24_run32_eq : (box30300_4_gram24_run0.bind (run row30300Orientation.signs 5 0x6532321053a831a6a685)) = box30300_4_gram24_run32 := by decide +kernel

private theorem box30300_4_gram24_run : box30300_4_gram23_left.bind (run row30300Orientation.signs 37 0x6532321053a831a6a6858563536263523210a3653165536263523210316553623120321053a831a6a19521656194a954a65496542154a3619651a9413120a68542658564915461542154) = box30300_4_gram24_run32 :=
  run_from_eq row30300Orientation.signs 32 5 0x6532321053a831a6a6858563536263523210a3653165536263523210316553623120321053a831a6a19521656194a954a65496542154a3619651a9413120a68542658564915461542154 box30300_4_gram24_run0_eq (box30300_4_gram24_run32_eq)

def box30300_4_gram24 : Tree 12 := .close 37 0x6532321053a831a6a6858563536263523210a3653165536263523210316553623120321053a831a6a19521656194a954a65496542154a3619651a9413120a68542658564915461542154
private theorem box30300_4_gram24_checked : box30300_4_gram24.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram23_left = true :=
  Tree.checkToFrom_close_eq box30300_4_gram24_run (by decide +kernel)

private def box30300_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram23_right.bind (run row30300Orientation.signs 10 0xa3613120a195a68521658564a954a65491546154))).map Grid.toRows)
private def box30300_4_gram25_run0 : Option (Grid 12) := box30300_4_gram25_run0Rows.map Grid.ofRows
private theorem box30300_4_gram25_run0_eq : (box30300_4_gram23_right.bind (run row30300Orientation.signs 10 0xa3613120a195a68521658564a954a65491546154)) = box30300_4_gram25_run0 := by decide +kernel

private theorem box30300_4_gram25_run : box30300_4_gram23_right.bind (run row30300Orientation.signs 10 0xa3613120a195a68521658564a954a65491546154) = box30300_4_gram25_run0 :=
  box30300_4_gram25_run0_eq

private def box30300_4_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram25_run0 0 0 5 6 (94492282907211) false).map Grid.toRows)
private def box30300_4_gram25_left : Option (Grid 12) := box30300_4_gram25_leftRows.map Grid.ofRows
private theorem box30300_4_gram25_left_eq : splitChild? row30300Orientation.signs box30300_4_gram25_run0 0 0 5 6 (94492282907211) false = box30300_4_gram25_left := by decide +kernel

private def box30300_4_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram25_run0 0 0 5 6 (94492282907211) true).map Grid.toRows)
private def box30300_4_gram25_right : Option (Grid 12) := box30300_4_gram25_rightRows.map Grid.ofRows
private theorem box30300_4_gram25_right_eq : splitChild? row30300Orientation.signs box30300_4_gram25_run0 0 0 5 6 (94492282907211) true = box30300_4_gram25_right := by decide +kernel

private def box30300_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram25_left.bind (run row30300Orientation.signs 13 0xa65353626352a3615361321053a831a6a6852165619485649654))).map Grid.toRows)
private def box30300_4_gram26_run0 : Option (Grid 12) := box30300_4_gram26_run0Rows.map Grid.ofRows
private theorem box30300_4_gram26_run0_eq : (box30300_4_gram25_left.bind (run row30300Orientation.signs 13 0xa65353626352a3615361321053a831a6a6852165619485649654)) = box30300_4_gram26_run0 := by decide +kernel

private theorem box30300_4_gram26_run : box30300_4_gram25_left.bind (run row30300Orientation.signs 13 0xa65353626352a3615361321053a831a6a6852165619485649654) = box30300_4_gram26_run0 :=
  box30300_4_gram26_run0_eq

def box30300_4_gram26 : Tree 12 := .close 13 0xa65353626352a3615361321053a831a6a6852165619485649654
private theorem box30300_4_gram26_checked : box30300_4_gram26.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram25_left = true :=
  Tree.checkToFrom_close_eq box30300_4_gram26_run (by decide +kernel)

private def box30300_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram25_right.bind (run row30300Orientation.signs 19 0xa253a2434382536232104365a265316553623120321053a831a6a68582654265216585646154))).map Grid.toRows)
private def box30300_4_gram27_run0 : Option (Grid 12) := box30300_4_gram27_run0Rows.map Grid.ofRows
private theorem box30300_4_gram27_run0_eq : (box30300_4_gram25_right.bind (run row30300Orientation.signs 19 0xa253a2434382536232104365a265316553623120321053a831a6a68582654265216585646154)) = box30300_4_gram27_run0 := by decide +kernel

private theorem box30300_4_gram27_run : box30300_4_gram25_right.bind (run row30300Orientation.signs 19 0xa253a2434382536232104365a265316553623120321053a831a6a68582654265216585646154) = box30300_4_gram27_run0 :=
  box30300_4_gram27_run0_eq

def box30300_4_gram27 : Tree 12 := .close 19 0xa253a2434382536232104365a265316553623120321053a831a6a68582654265216585646154
private theorem box30300_4_gram27_checked : box30300_4_gram27.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram25_right = true :=
  Tree.checkToFrom_close_eq box30300_4_gram27_run (by decide +kernel)

def box30300_4_gram25 : Tree 12 := .split 10 0xa3613120a195a68521658564a954a65491546154 5 6 (94492282907211) box30300_4_gram26 box30300_4_gram27
private theorem box30300_4_gram25_checked : box30300_4_gram25.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram23_right = true :=
  Tree.checkToFrom_split_eq box30300_4_gram25_run box30300_4_gram25_left_eq box30300_4_gram25_right_eq box30300_4_gram26_checked box30300_4_gram27_checked

def box30300_4_gram23 : Tree 12 := .split 0 0x0 4 5 (76570603285805) box30300_4_gram24 box30300_4_gram25
private theorem box30300_4_gram23_checked : box30300_4_gram23.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram19_right = true :=
  Tree.checkToFrom_split_eq box30300_4_gram23_run box30300_4_gram23_left_eq box30300_4_gram23_right_eq box30300_4_gram24_checked box30300_4_gram25_checked

def box30300_4_gram19 : Tree 12 := .split 3 0xa94121949154 5 6 (83551233910168) box30300_4_gram20 box30300_4_gram23
private theorem box30300_4_gram19_checked : box30300_4_gram19.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram18_left = true :=
  Tree.checkToFrom_split_eq box30300_4_gram19_run box30300_4_gram19_left_eq box30300_4_gram19_right_eq box30300_4_gram20_checked box30300_4_gram23_checked

private def box30300_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram18_right.bind (run row30300Orientation.signs 4 0xa9412194b5649154))).map Grid.toRows)
private def box30300_4_gram28_run0 : Option (Grid 12) := box30300_4_gram28_run0Rows.map Grid.ofRows
private theorem box30300_4_gram28_run0_eq : (box30300_4_gram18_right.bind (run row30300Orientation.signs 4 0xa9412194b5649154)) = box30300_4_gram28_run0 := by decide +kernel

private theorem box30300_4_gram28_run : box30300_4_gram18_right.bind (run row30300Orientation.signs 4 0xa9412194b5649154) = box30300_4_gram28_run0 :=
  box30300_4_gram28_run0_eq

private def box30300_4_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram28_run0 0 0 5 6 (83551233910168) false).map Grid.toRows)
private def box30300_4_gram28_left : Option (Grid 12) := box30300_4_gram28_leftRows.map Grid.ofRows
private theorem box30300_4_gram28_left_eq : splitChild? row30300Orientation.signs box30300_4_gram28_run0 0 0 5 6 (83551233910168) false = box30300_4_gram28_left := by decide +kernel

private def box30300_4_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram28_run0 0 0 5 6 (83551233910168) true).map Grid.toRows)
private def box30300_4_gram28_right : Option (Grid 12) := box30300_4_gram28_rightRows.map Grid.ofRows
private theorem box30300_4_gram28_right_eq : splitChild? row30300Orientation.signs box30300_4_gram28_run0 0 0 5 6 (83551233910168) true = box30300_4_gram28_right := by decide +kernel

private theorem box30300_4_gram29_run : box30300_4_gram28_left.bind (run row30300Orientation.signs 0 0x0) = box30300_4_gram28_left :=
  run_from_zero row30300Orientation.signs 0 box30300_4_gram28_left

private def box30300_4_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram28_left 0 0 4 5 (100036868628963) false).map Grid.toRows)
private def box30300_4_gram29_left : Option (Grid 12) := box30300_4_gram29_leftRows.map Grid.ofRows
private theorem box30300_4_gram29_left_eq : splitChild? row30300Orientation.signs box30300_4_gram28_left 0 0 4 5 (100036868628963) false = box30300_4_gram29_left := by decide +kernel

private def box30300_4_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram28_left 0 0 4 5 (100036868628963) true).map Grid.toRows)
private def box30300_4_gram29_right : Option (Grid 12) := box30300_4_gram29_rightRows.map Grid.ofRows
private theorem box30300_4_gram29_right_eq : splitChild? row30300Orientation.signs box30300_4_gram28_left 0 0 4 5 (100036868628963) true = box30300_4_gram29_right := by decide +kernel

private def box30300_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram29_left.bind (run row30300Orientation.signs 23 0x536232103165536153203120321053a8b5982165619498649654a36196515021312031a6a6852165856491546154))).map Grid.toRows)
private def box30300_4_gram30_run0 : Option (Grid 12) := box30300_4_gram30_run0Rows.map Grid.ofRows
private theorem box30300_4_gram30_run0_eq : (box30300_4_gram29_left.bind (run row30300Orientation.signs 23 0x536232103165536153203120321053a8b5982165619498649654a36196515021312031a6a6852165856491546154)) = box30300_4_gram30_run0 := by decide +kernel

private theorem box30300_4_gram30_run : box30300_4_gram29_left.bind (run row30300Orientation.signs 23 0x536232103165536153203120321053a8b5982165619498649654a36196515021312031a6a6852165856491546154) = box30300_4_gram30_run0 :=
  box30300_4_gram30_run0_eq

private def box30300_4_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram30_run0 0 0 5 6 (72610184913125) false).map Grid.toRows)
private def box30300_4_gram30_left : Option (Grid 12) := box30300_4_gram30_leftRows.map Grid.ofRows
private theorem box30300_4_gram30_left_eq : splitChild? row30300Orientation.signs box30300_4_gram30_run0 0 0 5 6 (72610184913125) false = box30300_4_gram30_left := by decide +kernel

private def box30300_4_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram30_run0 0 0 5 6 (72610184913125) true).map Grid.toRows)
private def box30300_4_gram30_right : Option (Grid 12) := box30300_4_gram30_rightRows.map Grid.ofRows
private theorem box30300_4_gram30_right_eq : splitChild? row30300Orientation.signs box30300_4_gram30_run0 0 0 5 6 (72610184913125) true = box30300_4_gram30_right := by decide +kernel

private def box30300_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram30_left.bind (run row30300Orientation.signs 11 0x65326351312053a8a3b7ba85b3652165619485649654))).map Grid.toRows)
private def box30300_4_gram31_run0 : Option (Grid 12) := box30300_4_gram31_run0Rows.map Grid.ofRows
private theorem box30300_4_gram31_run0_eq : (box30300_4_gram30_left.bind (run row30300Orientation.signs 11 0x65326351312053a8a3b7ba85b3652165619485649654)) = box30300_4_gram31_run0 := by decide +kernel

private theorem box30300_4_gram31_run : box30300_4_gram30_left.bind (run row30300Orientation.signs 11 0x65326351312053a8a3b7ba85b3652165619485649654) = box30300_4_gram31_run0 :=
  box30300_4_gram31_run0_eq

def box30300_4_gram31 : Tree 12 := .close 11 0x65326351312053a8a3b7ba85b3652165619485649654
private theorem box30300_4_gram31_checked : box30300_4_gram31.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram30_left = true :=
  Tree.checkToFrom_close_eq box30300_4_gram31_run (by decide +kernel)

private def box30300_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram30_right.bind (run row30300Orientation.signs 4 0x5386856453626352))).map Grid.toRows)
private def box30300_4_gram32_run0 : Option (Grid 12) := box30300_4_gram32_run0Rows.map Grid.ofRows
private theorem box30300_4_gram32_run0_eq : (box30300_4_gram30_right.bind (run row30300Orientation.signs 4 0x5386856453626352)) = box30300_4_gram32_run0 := by decide +kernel

private theorem box30300_4_gram32_run : box30300_4_gram30_right.bind (run row30300Orientation.signs 4 0x5386856453626352) = box30300_4_gram32_run0 :=
  box30300_4_gram32_run0_eq

def box30300_4_gram32 : Tree 12 := .close 4 0x5386856453626352
private theorem box30300_4_gram32_checked : box30300_4_gram32.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram30_right = true :=
  Tree.checkToFrom_close_eq box30300_4_gram32_run (by decide +kernel)

def box30300_4_gram30 : Tree 12 := .split 23 0x536232103165536153203120321053a8b5982165619498649654a36196515021312031a6a6852165856491546154 5 6 (72610184913125) box30300_4_gram31 box30300_4_gram32
private theorem box30300_4_gram30_checked : box30300_4_gram30.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram29_left = true :=
  Tree.checkToFrom_split_eq box30300_4_gram30_run box30300_4_gram30_left_eq box30300_4_gram30_right_eq box30300_4_gram31_checked box30300_4_gram32_checked

private def box30300_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram29_right.bind (run row30300Orientation.signs 30 0xb3a7a941a195816453a1ba61a361a941312053a8b298a1952165b19461949864a9549654a3619651a94174a5a195b46582658564a954a65491546154))).map Grid.toRows)
private def box30300_4_gram33_run0 : Option (Grid 12) := box30300_4_gram33_run0Rows.map Grid.ofRows
private theorem box30300_4_gram33_run0_eq : (box30300_4_gram29_right.bind (run row30300Orientation.signs 30 0xb3a7a941a195816453a1ba61a361a941312053a8b298a1952165b19461949864a9549654a3619651a94174a5a195b46582658564a954a65491546154)) = box30300_4_gram33_run0 := by decide +kernel

private theorem box30300_4_gram33_run : box30300_4_gram29_right.bind (run row30300Orientation.signs 30 0xb3a7a941a195816453a1ba61a361a941312053a8b298a1952165b19461949864a9549654a3619651a94174a5a195b46582658564a954a65491546154) = box30300_4_gram33_run0 :=
  box30300_4_gram33_run0_eq

private def box30300_4_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram33_run0 0 0 5 6 (72610184913125) false).map Grid.toRows)
private def box30300_4_gram33_left : Option (Grid 12) := box30300_4_gram33_leftRows.map Grid.ofRows
private theorem box30300_4_gram33_left_eq : splitChild? row30300Orientation.signs box30300_4_gram33_run0 0 0 5 6 (72610184913125) false = box30300_4_gram33_left := by decide +kernel

private def box30300_4_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram33_run0 0 0 5 6 (72610184913125) true).map Grid.toRows)
private def box30300_4_gram33_right : Option (Grid 12) := box30300_4_gram33_rightRows.map Grid.ofRows
private theorem box30300_4_gram33_right_eq : splitChild? row30300Orientation.signs box30300_4_gram33_run0 0 0 5 6 (72610184913125) true = box30300_4_gram33_right := by decide +kernel

private def box30300_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram33_left.bind (run row30300Orientation.signs 23 0xb3a7b365ba73536263a1ba61b361a3613120321053a8b59831a6b196a195a985a685b16521656194986485649654))).map Grid.toRows)
private def box30300_4_gram34_run0 : Option (Grid 12) := box30300_4_gram34_run0Rows.map Grid.ofRows
private theorem box30300_4_gram34_run0_eq : (box30300_4_gram33_left.bind (run row30300Orientation.signs 23 0xb3a7b365ba73536263a1ba61b361a3613120321053a8b59831a6b196a195a985a685b16521656194986485649654)) = box30300_4_gram34_run0 := by decide +kernel

private theorem box30300_4_gram34_run : box30300_4_gram33_left.bind (run row30300Orientation.signs 23 0xb3a7b365ba73536263a1ba61b361a3613120321053a8b59831a6b196a195a985a685b16521656194986485649654) = box30300_4_gram34_run0 :=
  box30300_4_gram34_run0_eq

def box30300_4_gram34 : Tree 12 := .close 23 0xb3a7b365ba73536263a1ba61b361a3613120321053a8b59831a6b196a195a985a685b16521656194986485649654
private theorem box30300_4_gram34_checked : box30300_4_gram34.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram33_left = true :=
  Tree.checkToFrom_close_eq box30300_4_gram34_run (by decide +kernel)

private def box30300_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram33_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7a395b3859382536297329361321093b7b3a793a772b697b5b385b265316572a42194a2549254a3615361312075ba53a8b598a685746582654265816531652165986485649654))).map Grid.toRows)
private def box30300_4_gram35_run0 : Option (Grid 12) := box30300_4_gram35_run0Rows.map Grid.ofRows
private theorem box30300_4_gram35_run0_eq : (box30300_4_gram33_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7a395b3859382536297329361321093b7b3a793a772b697b5b385b265316572a42194a2549254a3615361312075ba53a8b598a685746582654265816531652165986485649654)) = box30300_4_gram35_run0 := by decide +kernel

private def box30300_4_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram35_run0.bind (run row30300Orientation.signs 8 0x32103298319893b7b3a7a395b3859382))).map Grid.toRows)
private def box30300_4_gram35_run32 : Option (Grid 12) := box30300_4_gram35_run32Rows.map Grid.ofRows
private theorem box30300_4_gram35_run32_eq : (box30300_4_gram35_run0.bind (run row30300Orientation.signs 8 0x32103298319893b7b3a7a395b3859382)) = box30300_4_gram35_run32 := by decide +kernel

private theorem box30300_4_gram35_run : box30300_4_gram33_right.bind (run row30300Orientation.signs 40 0x32103298319893b7b3a7a395b3859382536297329361321093b7b3a793a772b697b5b385b265316572a42194a2549254a3615361312075ba53a8b598a685746582654265816531652165986485649654) = box30300_4_gram35_run32 :=
  run_from_eq row30300Orientation.signs 32 8 0x32103298319893b7b3a7a395b3859382536297329361321093b7b3a793a772b697b5b385b265316572a42194a2549254a3615361312075ba53a8b598a685746582654265816531652165986485649654 box30300_4_gram35_run0_eq (box30300_4_gram35_run32_eq)

def box30300_4_gram35 : Tree 12 := .close 40 0x32103298319893b7b3a7a395b3859382536297329361321093b7b3a793a772b697b5b385b265316572a42194a2549254a3615361312075ba53a8b598a685746582654265816531652165986485649654
private theorem box30300_4_gram35_checked : box30300_4_gram35.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram33_right = true :=
  Tree.checkToFrom_close_eq box30300_4_gram35_run (by decide +kernel)

def box30300_4_gram33 : Tree 12 := .split 30 0xb3a7a941a195816453a1ba61a361a941312053a8b298a1952165b19461949864a9549654a3619651a94174a5a195b46582658564a954a65491546154 5 6 (72610184913125) box30300_4_gram34 box30300_4_gram35
private theorem box30300_4_gram33_checked : box30300_4_gram33.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram29_right = true :=
  Tree.checkToFrom_split_eq box30300_4_gram33_run box30300_4_gram33_left_eq box30300_4_gram33_right_eq box30300_4_gram34_checked box30300_4_gram35_checked

def box30300_4_gram29 : Tree 12 := .split 0 0x0 4 5 (100036868628963) box30300_4_gram30 box30300_4_gram33
private theorem box30300_4_gram29_checked : box30300_4_gram29.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram28_left = true :=
  Tree.checkToFrom_split_eq box30300_4_gram29_run box30300_4_gram29_left_eq box30300_4_gram29_right_eq box30300_4_gram30_checked box30300_4_gram33_checked

private def box30300_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram28_right.bind (run row30300Orientation.signs 2 0xb465a654))).map Grid.toRows)
private def box30300_4_gram36_run0 : Option (Grid 12) := box30300_4_gram36_run0Rows.map Grid.ofRows
private theorem box30300_4_gram36_run0_eq : (box30300_4_gram28_right.bind (run row30300Orientation.signs 2 0xb465a654)) = box30300_4_gram36_run0 := by decide +kernel

private theorem box30300_4_gram36_run : box30300_4_gram28_right.bind (run row30300Orientation.signs 2 0xb465a654) = box30300_4_gram36_run0 :=
  box30300_4_gram36_run0_eq

private def box30300_4_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram36_run0 0 0 4 5 (100036868628963) false).map Grid.toRows)
private def box30300_4_gram36_left : Option (Grid 12) := box30300_4_gram36_leftRows.map Grid.ofRows
private theorem box30300_4_gram36_left_eq : splitChild? row30300Orientation.signs box30300_4_gram36_run0 0 0 4 5 (100036868628963) false = box30300_4_gram36_left := by decide +kernel

private def box30300_4_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram36_run0 0 0 4 5 (100036868628963) true).map Grid.toRows)
private def box30300_4_gram36_right : Option (Grid 12) := box30300_4_gram36_rightRows.map Grid.ofRows
private theorem box30300_4_gram36_right_eq : splitChild? row30300Orientation.signs box30300_4_gram36_run0 0 0 4 5 (100036868628963) true = box30300_4_gram36_right := by decide +kernel

private def box30300_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram36_left.bind (run row30300Orientation.signs 10 0xa361a6b1a195a954a9413120b194915481542154))).map Grid.toRows)
private def box30300_4_gram37_run0 : Option (Grid 12) := box30300_4_gram37_run0Rows.map Grid.ofRows
private theorem box30300_4_gram37_run0_eq : (box30300_4_gram36_left.bind (run row30300Orientation.signs 10 0xa361a6b1a195a954a9413120b194915481542154)) = box30300_4_gram37_run0 := by decide +kernel

private theorem box30300_4_gram37_run : box30300_4_gram36_left.bind (run row30300Orientation.signs 10 0xa361a6b1a195a954a9413120b194915481542154) = box30300_4_gram37_run0 :=
  box30300_4_gram37_run0_eq

private def box30300_4_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram37_run0 0 0 5 6 (94492282907211) false).map Grid.toRows)
private def box30300_4_gram37_left : Option (Grid 12) := box30300_4_gram37_leftRows.map Grid.ofRows
private theorem box30300_4_gram37_left_eq : splitChild? row30300Orientation.signs box30300_4_gram37_run0 0 0 5 6 (94492282907211) false = box30300_4_gram37_left := by decide +kernel

private def box30300_4_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram37_run0 0 0 5 6 (94492282907211) true).map Grid.toRows)
private def box30300_4_gram37_right : Option (Grid 12) := box30300_4_gram37_rightRows.map Grid.ofRows
private theorem box30300_4_gram37_right_eq : splitChild? row30300Orientation.signs box30300_4_gram37_run0 0 0 5 6 (94492282907211) true = box30300_4_gram37_right := by decide +kernel

private def box30300_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram37_left.bind (run row30300Orientation.signs 28 0xa2535362321063a83165a653536263523120321053a8a2653165216561949654a2545362a36196513120321053a831a6a685216585646154))).map Grid.toRows)
private def box30300_4_gram38_run0 : Option (Grid 12) := box30300_4_gram38_run0Rows.map Grid.ofRows
private theorem box30300_4_gram38_run0_eq : (box30300_4_gram37_left.bind (run row30300Orientation.signs 28 0xa2535362321063a83165a653536263523120321053a8a2653165216561949654a2545362a36196513120321053a831a6a685216585646154)) = box30300_4_gram38_run0 := by decide +kernel

private theorem box30300_4_gram38_run : box30300_4_gram37_left.bind (run row30300Orientation.signs 28 0xa2535362321063a83165a653536263523120321053a8a2653165216561949654a2545362a36196513120321053a831a6a685216585646154) = box30300_4_gram38_run0 :=
  box30300_4_gram38_run0_eq

def box30300_4_gram38 : Tree 12 := .close 28 0xa2535362321063a83165a653536263523120321053a8a2653165216561949654a2545362a36196513120321053a831a6a685216585646154
private theorem box30300_4_gram38_checked : box30300_4_gram38.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram37_left = true :=
  Tree.checkToFrom_close_eq box30300_4_gram38_run (by decide +kernel)

private def box30300_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram37_right.bind (run row30300Orientation.signs 14 0xa3616184a6b1ba613120b194b2988196b465826521658564a6549654))).map Grid.toRows)
private def box30300_4_gram39_run0 : Option (Grid 12) := box30300_4_gram39_run0Rows.map Grid.ofRows
private theorem box30300_4_gram39_run0_eq : (box30300_4_gram37_right.bind (run row30300Orientation.signs 14 0xa3616184a6b1ba613120b194b2988196b465826521658564a6549654)) = box30300_4_gram39_run0 := by decide +kernel

private theorem box30300_4_gram39_run : box30300_4_gram37_right.bind (run row30300Orientation.signs 14 0xa3616184a6b1ba613120b194b2988196b465826521658564a6549654) = box30300_4_gram39_run0 :=
  box30300_4_gram39_run0_eq

private def box30300_4_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram39_run0 0 0 4 5 (94170302293173) false).map Grid.toRows)
private def box30300_4_gram39_left : Option (Grid 12) := box30300_4_gram39_leftRows.map Grid.ofRows
private theorem box30300_4_gram39_left_eq : splitChild? row30300Orientation.signs box30300_4_gram39_run0 0 0 4 5 (94170302293173) false = box30300_4_gram39_left := by decide +kernel

private def box30300_4_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram39_run0 0 0 4 5 (94170302293173) true).map Grid.toRows)
private def box30300_4_gram39_right : Option (Grid 12) := box30300_4_gram39_rightRows.map Grid.ofRows
private theorem box30300_4_gram39_right_eq : splitChild? row30300Orientation.signs box30300_4_gram39_run0 0 0 4 5 (94170302293173) true = box30300_4_gram39_right := by decide +kernel

private def box30300_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram39_left.bind (run row30300Orientation.signs 32 0x93b7b3a797b593a5a985b3859385ba65a36575a474a3748385638753a6534392a382438253626352321075ba63a853a893b7b3a797b5a265316592545362ba61b361a36193613120321075ba93b853a8b59831a6a195a685826542652165619498648564a95496549154))).map Grid.toRows)
private def box30300_4_gram40_run0 : Option (Grid 12) := box30300_4_gram40_run0Rows.map Grid.ofRows
private theorem box30300_4_gram40_run0_eq : (box30300_4_gram39_left.bind (run row30300Orientation.signs 32 0x93b7b3a797b593a5a985b3859385ba65a36575a474a3748385638753a6534392a382438253626352321075ba63a853a893b7b3a797b5a265316592545362ba61b361a36193613120321075ba93b853a8b59831a6a195a685826542652165619498648564a95496549154)) = box30300_4_gram40_run0 := by decide +kernel

private def box30300_4_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram40_run0.bind (run row30300Orientation.signs 21 0x93b7b3a797b593a5a985b3859385ba65a36575a474a3748385638753a6534392a3824382536263523210))).map Grid.toRows)
private def box30300_4_gram40_run32 : Option (Grid 12) := box30300_4_gram40_run32Rows.map Grid.ofRows
private theorem box30300_4_gram40_run32_eq : (box30300_4_gram40_run0.bind (run row30300Orientation.signs 21 0x93b7b3a797b593a5a985b3859385ba65a36575a474a3748385638753a6534392a3824382536263523210)) = box30300_4_gram40_run32 := by decide +kernel

private theorem box30300_4_gram40_run : box30300_4_gram39_left.bind (run row30300Orientation.signs 53 0x93b7b3a797b593a5a985b3859385ba65a36575a474a3748385638753a6534392a382438253626352321075ba63a853a893b7b3a797b5a265316592545362ba61b361a36193613120321075ba93b853a8b59831a6a195a685826542652165619498648564a95496549154) = box30300_4_gram40_run32 :=
  run_from_eq row30300Orientation.signs 32 21 0x93b7b3a797b593a5a985b3859385ba65a36575a474a3748385638753a6534392a382438253626352321075ba63a853a893b7b3a797b5a265316592545362ba61b361a36193613120321075ba93b853a8b59831a6a195a685826542652165619498648564a95496549154 box30300_4_gram40_run0_eq (box30300_4_gram40_run32_eq)

def box30300_4_gram40 : Tree 12 := .close 53 0x93b7b3a797b593a5a985b3859385ba65a36575a474a3748385638753a6534392a382438253626352321075ba63a853a893b7b3a797b5a265316592545362ba61b361a36193613120321075ba93b853a8b59831a6a195a685826542652165619498648564a95496549154
private theorem box30300_4_gram40_checked : box30300_4_gram40.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram39_left = true :=
  Tree.checkToFrom_close_eq box30300_4_gram40_run (by decide +kernel)

private def box30300_4_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram39_right.bind (run row30300Orientation.signs 32 0x93b7b3a7b361a361319693b7b3a797b571a5a195a361a6b1b36190619051a94175ba63a8a1956052a6b1ba61a3615061a9413120a1952165b594b19461848154a94196b893b8a195b46598648564a954a65496549154))).map Grid.toRows)
private def box30300_4_gram41_run0 : Option (Grid 12) := box30300_4_gram41_run0Rows.map Grid.ofRows
private theorem box30300_4_gram41_run0_eq : (box30300_4_gram39_right.bind (run row30300Orientation.signs 32 0x93b7b3a7b361a361319693b7b3a797b571a5a195a361a6b1b36190619051a94175ba63a8a1956052a6b1ba61a3615061a9413120a1952165b594b19461848154a94196b893b8a195b46598648564a954a65496549154)) = box30300_4_gram41_run0 := by decide +kernel

private def box30300_4_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram41_run0.bind (run row30300Orientation.signs 11 0x93b7b3a7b361a361319693b7b3a797b571a5a195a361))).map Grid.toRows)
private def box30300_4_gram41_run32 : Option (Grid 12) := box30300_4_gram41_run32Rows.map Grid.ofRows
private theorem box30300_4_gram41_run32_eq : (box30300_4_gram41_run0.bind (run row30300Orientation.signs 11 0x93b7b3a7b361a361319693b7b3a797b571a5a195a361)) = box30300_4_gram41_run32 := by decide +kernel

private theorem box30300_4_gram41_run : box30300_4_gram39_right.bind (run row30300Orientation.signs 43 0x93b7b3a7b361a361319693b7b3a797b571a5a195a361a6b1b36190619051a94175ba63a8a1956052a6b1ba61a3615061a9413120a1952165b594b19461848154a94196b893b8a195b46598648564a954a65496549154) = box30300_4_gram41_run32 :=
  run_from_eq row30300Orientation.signs 32 11 0x93b7b3a7b361a361319693b7b3a797b571a5a195a361a6b1b36190619051a94175ba63a8a1956052a6b1ba61a3615061a9413120a1952165b594b19461848154a94196b893b8a195b46598648564a954a65496549154 box30300_4_gram41_run0_eq (box30300_4_gram41_run32_eq)

private def box30300_4_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram41_run32 0 0 5 6 (99962807405732) false).map Grid.toRows)
private def box30300_4_gram41_left : Option (Grid 12) := box30300_4_gram41_leftRows.map Grid.ofRows
private theorem box30300_4_gram41_left_eq : splitChild? row30300Orientation.signs box30300_4_gram41_run32 0 0 5 6 (99962807405732) false = box30300_4_gram41_left := by decide +kernel

private def box30300_4_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram41_run32 0 0 5 6 (99962807405732) true).map Grid.toRows)
private def box30300_4_gram41_right : Option (Grid 12) := box30300_4_gram41_rightRows.map Grid.ofRows
private theorem box30300_4_gram41_right_eq : splitChild? row30300Orientation.signs box30300_4_gram41_run32 0 0 5 6 (99962807405732) true = box30300_4_gram41_right := by decide +kernel

private def box30300_4_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram41_left.bind (run row30300Orientation.signs 23 0x93b7b3a7b3859761a361936153617130312063a853a8b59831a67096a68521656194986485649654536276a13210))).map Grid.toRows)
private def box30300_4_gram42_run0 : Option (Grid 12) := box30300_4_gram42_run0Rows.map Grid.ofRows
private theorem box30300_4_gram42_run0_eq : (box30300_4_gram41_left.bind (run row30300Orientation.signs 23 0x93b7b3a7b3859761a361936153617130312063a853a8b59831a67096a68521656194986485649654536276a13210)) = box30300_4_gram42_run0 := by decide +kernel

private theorem box30300_4_gram42_run : box30300_4_gram41_left.bind (run row30300Orientation.signs 23 0x93b7b3a7b3859761a361936153617130312063a853a8b59831a67096a68521656194986485649654536276a13210) = box30300_4_gram42_run0 :=
  box30300_4_gram42_run0_eq

def box30300_4_gram42 : Tree 12 := .close 23 0x93b7b3a7b3859761a361936153617130312063a853a8b59831a67096a68521656194986485649654536276a13210
private theorem box30300_4_gram42_checked : box30300_4_gram42.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram41_left = true :=
  Tree.checkToFrom_close_eq box30300_4_gram42_run (by decide +kernel)

private def box30300_4_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram41_right.bind (run row30300Orientation.signs 32 0x31203298319893b7b3a721656184985492548154a3829761b3619361316071303120321063a842b631967096b265a2658265b16521658564a65496546154605276a15061))).map Grid.toRows)
private def box30300_4_gram43_run0 : Option (Grid 12) := box30300_4_gram43_run0Rows.map Grid.ofRows
private theorem box30300_4_gram43_run0_eq : (box30300_4_gram41_right.bind (run row30300Orientation.signs 32 0x31203298319893b7b3a721656184985492548154a3829761b3619361316071303120321063a842b631967096b265a2658265b16521658564a65496546154605276a15061)) = box30300_4_gram43_run0 := by decide +kernel

private def box30300_4_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram43_run0.bind (run row30300Orientation.signs 2 0x31203298))).map Grid.toRows)
private def box30300_4_gram43_run32 : Option (Grid 12) := box30300_4_gram43_run32Rows.map Grid.ofRows
private theorem box30300_4_gram43_run32_eq : (box30300_4_gram43_run0.bind (run row30300Orientation.signs 2 0x31203298)) = box30300_4_gram43_run32 := by decide +kernel

private theorem box30300_4_gram43_run : box30300_4_gram41_right.bind (run row30300Orientation.signs 34 0x31203298319893b7b3a721656184985492548154a3829761b3619361316071303120321063a842b631967096b265a2658265b16521658564a65496546154605276a15061) = box30300_4_gram43_run32 :=
  run_from_eq row30300Orientation.signs 32 2 0x31203298319893b7b3a721656184985492548154a3829761b3619361316071303120321063a842b631967096b265a2658265b16521658564a65496546154605276a15061 box30300_4_gram43_run0_eq (box30300_4_gram43_run32_eq)

def box30300_4_gram43 : Tree 12 := .close 34 0x31203298319893b7b3a721656184985492548154a3829761b3619361316071303120321063a842b631967096b265a2658265b16521658564a65496546154605276a15061
private theorem box30300_4_gram43_checked : box30300_4_gram43.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram41_right = true :=
  Tree.checkToFrom_close_eq box30300_4_gram43_run (by decide +kernel)

def box30300_4_gram41 : Tree 12 := .split 43 0x93b7b3a7b361a361319693b7b3a797b571a5a195a361a6b1b36190619051a94175ba63a8a1956052a6b1ba61a3615061a9413120a1952165b594b19461848154a94196b893b8a195b46598648564a954a65496549154 5 6 (99962807405732) box30300_4_gram42 box30300_4_gram43
private theorem box30300_4_gram41_checked : box30300_4_gram41.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram39_right = true :=
  Tree.checkToFrom_split_eq box30300_4_gram41_run box30300_4_gram41_left_eq box30300_4_gram41_right_eq box30300_4_gram42_checked box30300_4_gram43_checked

def box30300_4_gram39 : Tree 12 := .split 14 0xa3616184a6b1ba613120b194b2988196b465826521658564a6549654 4 5 (94170302293173) box30300_4_gram40 box30300_4_gram41
private theorem box30300_4_gram39_checked : box30300_4_gram39.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram37_right = true :=
  Tree.checkToFrom_split_eq box30300_4_gram39_run box30300_4_gram39_left_eq box30300_4_gram39_right_eq box30300_4_gram40_checked box30300_4_gram41_checked

def box30300_4_gram37 : Tree 12 := .split 10 0xa361a6b1a195a954a9413120b194915481542154 5 6 (94492282907211) box30300_4_gram38 box30300_4_gram39
private theorem box30300_4_gram37_checked : box30300_4_gram37.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram36_left = true :=
  Tree.checkToFrom_split_eq box30300_4_gram37_run box30300_4_gram37_left_eq box30300_4_gram37_right_eq box30300_4_gram38_checked box30300_4_gram39_checked

private def box30300_4_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram36_right.bind (run row30300Orientation.signs 12 0xa195a6b1a941a195b194a954a9418196a195a95496549154))).map Grid.toRows)
private def box30300_4_gram44_run0 : Option (Grid 12) := box30300_4_gram44_run0Rows.map Grid.ofRows
private theorem box30300_4_gram44_run0_eq : (box30300_4_gram36_right.bind (run row30300Orientation.signs 12 0xa195a6b1a941a195b194a954a9418196a195a95496549154)) = box30300_4_gram44_run0 := by decide +kernel

private theorem box30300_4_gram44_run : box30300_4_gram36_right.bind (run row30300Orientation.signs 12 0xa195a6b1a941a195b194a954a9418196a195a95496549154) = box30300_4_gram44_run0 :=
  box30300_4_gram44_run0_eq

private def box30300_4_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram44_run0 0 0 5 6 (94492282907211) false).map Grid.toRows)
private def box30300_4_gram44_left : Option (Grid 12) := box30300_4_gram44_leftRows.map Grid.ofRows
private theorem box30300_4_gram44_left_eq : splitChild? row30300Orientation.signs box30300_4_gram44_run0 0 0 5 6 (94492282907211) false = box30300_4_gram44_left := by decide +kernel

private def box30300_4_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram44_run0 0 0 5 6 (94492282907211) true).map Grid.toRows)
private def box30300_4_gram44_right : Option (Grid 12) := box30300_4_gram44_rightRows.map Grid.ofRows
private theorem box30300_4_gram44_right_eq : splitChild? row30300Orientation.signs box30300_4_gram44_run0 0 0 5 6 (94492282907211) true = box30300_4_gram44_right := by decide +kernel

private def box30300_4_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram44_left.bind (run row30300Orientation.signs 8 0x53a1a361312093b82165618481548564))).map Grid.toRows)
private def box30300_4_gram45_run0 : Option (Grid 12) := box30300_4_gram45_run0Rows.map Grid.ofRows
private theorem box30300_4_gram45_run0_eq : (box30300_4_gram44_left.bind (run row30300Orientation.signs 8 0x53a1a361312093b82165618481548564)) = box30300_4_gram45_run0 := by decide +kernel

private theorem box30300_4_gram45_run : box30300_4_gram44_left.bind (run row30300Orientation.signs 8 0x53a1a361312093b82165618481548564) = box30300_4_gram45_run0 :=
  box30300_4_gram45_run0_eq

private def box30300_4_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram45_run0 0 0 4 5 (105903434964753) false).map Grid.toRows)
private def box30300_4_gram45_left : Option (Grid 12) := box30300_4_gram45_leftRows.map Grid.ofRows
private theorem box30300_4_gram45_left_eq : splitChild? row30300Orientation.signs box30300_4_gram45_run0 0 0 4 5 (105903434964753) false = box30300_4_gram45_left := by decide +kernel

private def box30300_4_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram45_run0 0 0 4 5 (105903434964753) true).map Grid.toRows)
private def box30300_4_gram45_right : Option (Grid 12) := box30300_4_gram45_rightRows.map Grid.ofRows
private theorem box30300_4_gram45_right_eq : splitChild? row30300Orientation.signs box30300_4_gram45_run0 0 0 4 5 (105903434964753) true = box30300_4_gram45_right := by decide +kernel

private def box30300_4_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram45_left.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a797b5b3855362a36193613120321075bab598a19531652165619421949864965492548154a6b1ba619651a941312053a8826542652165b194856491546154))).map Grid.toRows)
private def box30300_4_gram46_run0 : Option (Grid 12) := box30300_4_gram46_run0Rows.map Grid.ofRows
private theorem box30300_4_gram46_run0_eq : (box30300_4_gram45_left.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a797b5b3855362a36193613120321075bab598a19531652165619421949864965492548154a6b1ba619651a941312053a8826542652165b194856491546154)) = box30300_4_gram46_run0 := by decide +kernel

private def box30300_4_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram46_run0.bind (run row30300Orientation.signs 4 0x32103298319893b7))).map Grid.toRows)
private def box30300_4_gram46_run32 : Option (Grid 12) := box30300_4_gram46_run32Rows.map Grid.ofRows
private theorem box30300_4_gram46_run32_eq : (box30300_4_gram46_run0.bind (run row30300Orientation.signs 4 0x32103298319893b7)) = box30300_4_gram46_run32 := by decide +kernel

private theorem box30300_4_gram46_run : box30300_4_gram45_left.bind (run row30300Orientation.signs 36 0x32103298319893b7b3a797b5b3855362a36193613120321075bab598a19531652165619421949864965492548154a6b1ba619651a941312053a8826542652165b194856491546154) = box30300_4_gram46_run32 :=
  run_from_eq row30300Orientation.signs 32 4 0x32103298319893b7b3a797b5b3855362a36193613120321075bab598a19531652165619421949864965492548154a6b1ba619651a941312053a8826542652165b194856491546154 box30300_4_gram46_run0_eq (box30300_4_gram46_run32_eq)

def box30300_4_gram46 : Tree 12 := .close 36 0x32103298319893b7b3a797b5b3855362a36193613120321075bab598a19531652165619421949864965492548154a6b1ba619651a941312053a8826542652165b194856491546154
private theorem box30300_4_gram46_checked : box30300_4_gram46.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram45_left = true :=
  Tree.checkToFrom_close_eq box30300_4_gram46_run (by decide +kernel)

private def box30300_4_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram45_right.bind (run row30300Orientation.signs 32 0x93b7b3a7a397976376b197619361713063a893b7b3a73196709697b571a5a19575a47063605290425042a6b176a1b361a361425190514051a9415021312075ba96b863a8b59893a797b571a5a1957465216575a4b594b19421946184985481545042ba61a941a195b46574658564a954a65496549154))).map Grid.toRows)
private def box30300_4_gram47_run0 : Option (Grid 12) := box30300_4_gram47_run0Rows.map Grid.ofRows
private theorem box30300_4_gram47_run0_eq : (box30300_4_gram45_right.bind (run row30300Orientation.signs 32 0x93b7b3a7a397976376b197619361713063a893b7b3a73196709697b571a5a19575a47063605290425042a6b176a1b361a361425190514051a9415021312075ba96b863a8b59893a797b571a5a1957465216575a4b594b19421946184985481545042ba61a941a195b46574658564a954a65496549154)) = box30300_4_gram47_run0 := by decide +kernel

private def box30300_4_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram47_run0.bind (run row30300Orientation.signs 27 0x93b7b3a7a397976376b197619361713063a893b7b3a73196709697b571a5a19575a47063605290425042a6b176a1b361a36142519051))).map Grid.toRows)
private def box30300_4_gram47_run32 : Option (Grid 12) := box30300_4_gram47_run32Rows.map Grid.ofRows
private theorem box30300_4_gram47_run32_eq : (box30300_4_gram47_run0.bind (run row30300Orientation.signs 27 0x93b7b3a7a397976376b197619361713063a893b7b3a73196709697b571a5a19575a47063605290425042a6b176a1b361a36142519051)) = box30300_4_gram47_run32 := by decide +kernel

private theorem box30300_4_gram47_run : box30300_4_gram45_right.bind (run row30300Orientation.signs 59 0x93b7b3a7a397976376b197619361713063a893b7b3a73196709697b571a5a19575a47063605290425042a6b176a1b361a361425190514051a9415021312075ba96b863a8b59893a797b571a5a1957465216575a4b594b19421946184985481545042ba61a941a195b46574658564a954a65496549154) = box30300_4_gram47_run32 :=
  run_from_eq row30300Orientation.signs 32 27 0x93b7b3a7a397976376b197619361713063a893b7b3a73196709697b571a5a19575a47063605290425042a6b176a1b361a361425190514051a9415021312075ba96b863a8b59893a797b571a5a1957465216575a4b594b19421946184985481545042ba61a941a195b46574658564a954a65496549154 box30300_4_gram47_run0_eq (box30300_4_gram47_run32_eq)

def box30300_4_gram47 : Tree 12 := .close 59 0x93b7b3a7a397976376b197619361713063a893b7b3a73196709697b571a5a19575a47063605290425042a6b176a1b361a361425190514051a9415021312075ba96b863a8b59893a797b571a5a1957465216575a4b594b19421946184985481545042ba61a941a195b46574658564a954a65496549154
private theorem box30300_4_gram47_checked : box30300_4_gram47.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram45_right = true :=
  Tree.checkToFrom_close_eq box30300_4_gram47_run (by decide +kernel)

def box30300_4_gram45 : Tree 12 := .split 8 0x53a1a361312093b82165618481548564 4 5 (105903434964753) box30300_4_gram46 box30300_4_gram47
private theorem box30300_4_gram45_checked : box30300_4_gram45.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram44_left = true :=
  Tree.checkToFrom_split_eq box30300_4_gram45_run box30300_4_gram45_left_eq box30300_4_gram45_right_eq box30300_4_gram46_checked box30300_4_gram47_checked

private def box30300_4_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram44_right.bind (run row30300Orientation.signs 32 0x93b7b3a7b3a593a5a39593544382536253613210319696b863a893b7b3a797b575a4a6b1b361a3619361312075ba63a87465216575a4b594b1946184b8648154ba61a361312093b8b46574658265216598648564a6549654))).map Grid.toRows)
private def box30300_4_gram48_run0 : Option (Grid 12) := box30300_4_gram48_run0Rows.map Grid.ofRows
private theorem box30300_4_gram48_run0_eq : (box30300_4_gram44_right.bind (run row30300Orientation.signs 32 0x93b7b3a7b3a593a5a39593544382536253613210319696b863a893b7b3a797b575a4a6b1b361a3619361312075ba63a87465216575a4b594b1946184b8648154ba61a361312093b8b46574658265216598648564a6549654)) = box30300_4_gram48_run0 := by decide +kernel

private def box30300_4_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram48_run0.bind (run row30300Orientation.signs 12 0x93b7b3a7b3a593a5a39593544382536253613210319696b8))).map Grid.toRows)
private def box30300_4_gram48_run32 : Option (Grid 12) := box30300_4_gram48_run32Rows.map Grid.ofRows
private theorem box30300_4_gram48_run32_eq : (box30300_4_gram48_run0.bind (run row30300Orientation.signs 12 0x93b7b3a7b3a593a5a39593544382536253613210319696b8)) = box30300_4_gram48_run32 := by decide +kernel

private theorem box30300_4_gram48_run : box30300_4_gram44_right.bind (run row30300Orientation.signs 44 0x93b7b3a7b3a593a5a39593544382536253613210319696b863a893b7b3a797b575a4a6b1b361a3619361312075ba63a87465216575a4b594b1946184b8648154ba61a361312093b8b46574658265216598648564a6549654) = box30300_4_gram48_run32 :=
  run_from_eq row30300Orientation.signs 32 12 0x93b7b3a7b3a593a5a39593544382536253613210319696b863a893b7b3a797b575a4a6b1b361a3619361312075ba63a87465216575a4b594b1946184b8648154ba61a361312093b8b46574658265216598648564a6549654 box30300_4_gram48_run0_eq (box30300_4_gram48_run32_eq)

def box30300_4_gram48 : Tree 12 := .close 44 0x93b7b3a7b3a593a5a39593544382536253613210319696b863a893b7b3a797b575a4a6b1b361a3619361312075ba63a87465216575a4b594b1946184b8648154ba61a361312093b8b46574658265216598648564a6549654
private theorem box30300_4_gram48_checked : box30300_4_gram48.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram44_right = true :=
  Tree.checkToFrom_close_eq box30300_4_gram48_run (by decide +kernel)

def box30300_4_gram44 : Tree 12 := .split 12 0xa195a6b1a941a195b194a954a9418196a195a95496549154 5 6 (94492282907211) box30300_4_gram45 box30300_4_gram48
private theorem box30300_4_gram44_checked : box30300_4_gram44.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram36_right = true :=
  Tree.checkToFrom_split_eq box30300_4_gram44_run box30300_4_gram44_left_eq box30300_4_gram44_right_eq box30300_4_gram45_checked box30300_4_gram48_checked

def box30300_4_gram36 : Tree 12 := .split 2 0xb465a654 4 5 (100036868628963) box30300_4_gram37 box30300_4_gram44
private theorem box30300_4_gram36_checked : box30300_4_gram36.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram28_right = true :=
  Tree.checkToFrom_split_eq box30300_4_gram36_run box30300_4_gram36_left_eq box30300_4_gram36_right_eq box30300_4_gram37_checked box30300_4_gram44_checked

def box30300_4_gram28 : Tree 12 := .split 4 0xa9412194b5649154 5 6 (83551233910168) box30300_4_gram29 box30300_4_gram36
private theorem box30300_4_gram28_checked : box30300_4_gram28.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram18_right = true :=
  Tree.checkToFrom_split_eq box30300_4_gram28_run box30300_4_gram28_left_eq box30300_4_gram28_right_eq box30300_4_gram29_checked box30300_4_gram36_checked

def box30300_4_gram18 : Tree 12 := .split 0 0x0 4 5 (88303735957384) box30300_4_gram19 box30300_4_gram28
theorem box30300_4_gram18_checked : box30300_4_gram18.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram6_right = true :=
  Tree.checkToFrom_split_eq box30300_4_gram18_run box30300_4_gram18_left_eq box30300_4_gram18_right_eq box30300_4_gram19_checked box30300_4_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
