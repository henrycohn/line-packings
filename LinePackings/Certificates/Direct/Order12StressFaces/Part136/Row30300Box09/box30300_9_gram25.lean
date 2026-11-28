module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box09.Bounds

/-! # Gram checks for row 30300 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30300_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram24_left.bind (run row30300Orientation.signs 2 0x21949154))).map Grid.toRows)
private def box30300_9_gram25_run0 : Option (Grid 12) := box30300_9_gram25_run0Rows.map Grid.ofRows
private theorem box30300_9_gram25_run0_eq : (box30300_9_gram24_left.bind (run row30300Orientation.signs 2 0x21949154)) = box30300_9_gram25_run0 := by decide +kernel

private theorem box30300_9_gram25_run : box30300_9_gram24_left.bind (run row30300Orientation.signs 2 0x21949154) = box30300_9_gram25_run0 :=
  box30300_9_gram25_run0_eq

private def box30300_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram25_run0 0 0 5 6 (85553168844910) false).map Grid.toRows)
private def box30300_9_gram25_left : Option (Grid 12) := box30300_9_gram25_leftRows.map Grid.ofRows
private theorem box30300_9_gram25_left_eq : splitChild? row30300Orientation.signs box30300_9_gram25_run0 0 0 5 6 (85553168844910) false = box30300_9_gram25_left := by decide +kernel

private def box30300_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram25_run0 0 0 5 6 (85553168844910) true).map Grid.toRows)
private def box30300_9_gram25_right : Option (Grid 12) := box30300_9_gram25_rightRows.map Grid.ofRows
private theorem box30300_9_gram25_right_eq : splitChild? row30300Orientation.signs box30300_9_gram25_run0 0 0 5 6 (85553168844910) true = box30300_9_gram25_right := by decide +kernel

private def box30300_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram25_left.bind (run row30300Orientation.signs 2 0x96516154))).map Grid.toRows)
private def box30300_9_gram26_run0 : Option (Grid 12) := box30300_9_gram26_run0Rows.map Grid.ofRows
private theorem box30300_9_gram26_run0_eq : (box30300_9_gram25_left.bind (run row30300Orientation.signs 2 0x96516154)) = box30300_9_gram26_run0 := by decide +kernel

private theorem box30300_9_gram26_run : box30300_9_gram25_left.bind (run row30300Orientation.signs 2 0x96516154) = box30300_9_gram26_run0 :=
  box30300_9_gram26_run0_eq

private def box30300_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram26_run0 0 0 4 5 (80340604592045) false).map Grid.toRows)
private def box30300_9_gram26_left : Option (Grid 12) := box30300_9_gram26_leftRows.map Grid.ofRows
private theorem box30300_9_gram26_left_eq : splitChild? row30300Orientation.signs box30300_9_gram26_run0 0 0 4 5 (80340604592045) false = box30300_9_gram26_left := by decide +kernel

private def box30300_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram26_run0 0 0 4 5 (80340604592045) true).map Grid.toRows)
private def box30300_9_gram26_right : Option (Grid 12) := box30300_9_gram26_rightRows.map Grid.ofRows
private theorem box30300_9_gram26_right_eq : splitChild? row30300Orientation.signs box30300_9_gram26_run0 0 0 4 5 (80340604592045) true = box30300_9_gram26_right := by decide +kernel

private def box30300_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram26_left.bind (run row30300Orientation.signs 13 0x5361a195a95453a8a964a3613120a68521656194856496549154))).map Grid.toRows)
private def box30300_9_gram27_run0 : Option (Grid 12) := box30300_9_gram27_run0Rows.map Grid.ofRows
private theorem box30300_9_gram27_run0_eq : (box30300_9_gram26_left.bind (run row30300Orientation.signs 13 0x5361a195a95453a8a964a3613120a68521656194856496549154)) = box30300_9_gram27_run0 := by decide +kernel

private theorem box30300_9_gram27_run : box30300_9_gram26_left.bind (run row30300Orientation.signs 13 0x5361a195a95453a8a964a3613120a68521656194856496549154) = box30300_9_gram27_run0 :=
  box30300_9_gram27_run0_eq

private def box30300_9_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram27_run0 0 0 5 6 (75180541847744) false).map Grid.toRows)
private def box30300_9_gram27_left : Option (Grid 12) := box30300_9_gram27_leftRows.map Grid.ofRows
private theorem box30300_9_gram27_left_eq : splitChild? row30300Orientation.signs box30300_9_gram27_run0 0 0 5 6 (75180541847744) false = box30300_9_gram27_left := by decide +kernel

private def box30300_9_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram27_run0 0 0 5 6 (75180541847744) true).map Grid.toRows)
private def box30300_9_gram27_right : Option (Grid 12) := box30300_9_gram27_rightRows.map Grid.ofRows
private theorem box30300_9_gram27_right_eq : splitChild? row30300Orientation.signs box30300_9_gram27_run0 0 0 5 6 (75180541847744) true = box30300_9_gram27_right := by decide +kernel

private def box30300_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram27_left.bind (run row30300Orientation.signs 13 0xa3b7a365ba61b36153613120b198a68581653165216598648564))).map Grid.toRows)
private def box30300_9_gram28_run0 : Option (Grid 12) := box30300_9_gram28_run0Rows.map Grid.ofRows
private theorem box30300_9_gram28_run0_eq : (box30300_9_gram27_left.bind (run row30300Orientation.signs 13 0xa3b7a365ba61b36153613120b198a68581653165216598648564)) = box30300_9_gram28_run0 := by decide +kernel

private theorem box30300_9_gram28_run : box30300_9_gram27_left.bind (run row30300Orientation.signs 13 0xa3b7a365ba61b36153613120b198a68581653165216598648564) = box30300_9_gram28_run0 :=
  box30300_9_gram28_run0_eq

def box30300_9_gram28 : Tree 12 := .close 13 0xa3b7a365ba61b36153613120b198a68581653165216598648564
private theorem box30300_9_gram28_checked : box30300_9_gram28.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram27_left = true :=
  Tree.checkToFrom_close_eq box30300_9_gram28_run (by decide +kernel)

private def box30300_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram27_right.bind (run row30300Orientation.signs 19 0xa3b7a36553626352ba61b3613120321053a8b198a685816531652165619498648564a6549654))).map Grid.toRows)
private def box30300_9_gram29_run0 : Option (Grid 12) := box30300_9_gram29_run0Rows.map Grid.ofRows
private theorem box30300_9_gram29_run0_eq : (box30300_9_gram27_right.bind (run row30300Orientation.signs 19 0xa3b7a36553626352ba61b3613120321053a8b198a685816531652165619498648564a6549654)) = box30300_9_gram29_run0 := by decide +kernel

private theorem box30300_9_gram29_run : box30300_9_gram27_right.bind (run row30300Orientation.signs 19 0xa3b7a36553626352ba61b3613120321053a8b198a685816531652165619498648564a6549654) = box30300_9_gram29_run0 :=
  box30300_9_gram29_run0_eq

def box30300_9_gram29 : Tree 12 := .close 19 0xa3b7a36553626352ba61b3613120321053a8b198a685816531652165619498648564a6549654
private theorem box30300_9_gram29_checked : box30300_9_gram29.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram27_right = true :=
  Tree.checkToFrom_close_eq box30300_9_gram29_run (by decide +kernel)

def box30300_9_gram27 : Tree 12 := .split 13 0x5361a195a95453a8a964a3613120a68521656194856496549154 5 6 (75180541847744) box30300_9_gram28 box30300_9_gram29
private theorem box30300_9_gram27_checked : box30300_9_gram27.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram26_left = true :=
  Tree.checkToFrom_split_eq box30300_9_gram27_run box30300_9_gram27_left_eq box30300_9_gram27_right_eq box30300_9_gram28_checked box30300_9_gram29_checked

private def box30300_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram26_right.bind (run row30300Orientation.signs 15 0xa361a195a954a94253a8a2549254a36131205386a6854265216585649154))).map Grid.toRows)
private def box30300_9_gram30_run0 : Option (Grid 12) := box30300_9_gram30_run0Rows.map Grid.ofRows
private theorem box30300_9_gram30_run0_eq : (box30300_9_gram26_right.bind (run row30300Orientation.signs 15 0xa361a195a954a94253a8a2549254a36131205386a6854265216585649154)) = box30300_9_gram30_run0 := by decide +kernel

private theorem box30300_9_gram30_run : box30300_9_gram26_right.bind (run row30300Orientation.signs 15 0xa361a195a954a94253a8a2549254a36131205386a6854265216585649154) = box30300_9_gram30_run0 :=
  box30300_9_gram30_run0_eq

private def box30300_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram30_run0 0 0 5 6 (75180541847744) false).map Grid.toRows)
private def box30300_9_gram30_left : Option (Grid 12) := box30300_9_gram30_leftRows.map Grid.ofRows
private theorem box30300_9_gram30_left_eq : splitChild? row30300Orientation.signs box30300_9_gram30_run0 0 0 5 6 (75180541847744) false = box30300_9_gram30_left := by decide +kernel

private def box30300_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram30_run0 0 0 5 6 (75180541847744) true).map Grid.toRows)
private def box30300_9_gram30_right : Option (Grid 12) := box30300_9_gram30_rightRows.map Grid.ofRows
private theorem box30300_9_gram30_right_eq : splitChild? row30300Orientation.signs box30300_9_gram30_run0 0 0 5 6 (75180541847744) true = box30300_9_gram30_right := by decide +kernel

private def box30300_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram30_left.bind (run row30300Orientation.signs 20 0x3251321053a8a3b7a3653165ba61b3615361312053a8b198a6858165316521656194986485649654))).map Grid.toRows)
private def box30300_9_gram31_run0 : Option (Grid 12) := box30300_9_gram31_run0Rows.map Grid.ofRows
private theorem box30300_9_gram31_run0_eq : (box30300_9_gram30_left.bind (run row30300Orientation.signs 20 0x3251321053a8a3b7a3653165ba61b3615361312053a8b198a6858165316521656194986485649654)) = box30300_9_gram31_run0 := by decide +kernel

private theorem box30300_9_gram31_run : box30300_9_gram30_left.bind (run row30300Orientation.signs 20 0x3251321053a8a3b7a3653165ba61b3615361312053a8b198a6858165316521656194986485649654) = box30300_9_gram31_run0 :=
  box30300_9_gram31_run0_eq

def box30300_9_gram31 : Tree 12 := .close 20 0x3251321053a8a3b7a3653165ba61b3615361312053a8b198a6858165316521656194986485649654
private theorem box30300_9_gram31_checked : box30300_9_gram31.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram30_left = true :=
  Tree.checkToFrom_close_eq box30300_9_gram31_run (by decide +kernel)

private def box30300_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram30_right.bind (run row30300Orientation.signs 14 0x6583536263523210316553623120321053a831652165619485649654))).map Grid.toRows)
private def box30300_9_gram32_run0 : Option (Grid 12) := box30300_9_gram32_run0Rows.map Grid.ofRows
private theorem box30300_9_gram32_run0_eq : (box30300_9_gram30_right.bind (run row30300Orientation.signs 14 0x6583536263523210316553623120321053a831652165619485649654)) = box30300_9_gram32_run0 := by decide +kernel

private theorem box30300_9_gram32_run : box30300_9_gram30_right.bind (run row30300Orientation.signs 14 0x6583536263523210316553623120321053a831652165619485649654) = box30300_9_gram32_run0 :=
  box30300_9_gram32_run0_eq

def box30300_9_gram32 : Tree 12 := .close 14 0x6583536263523210316553623120321053a831652165619485649654
private theorem box30300_9_gram32_checked : box30300_9_gram32.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram30_right = true :=
  Tree.checkToFrom_close_eq box30300_9_gram32_run (by decide +kernel)

def box30300_9_gram30 : Tree 12 := .split 15 0xa361a195a954a94253a8a2549254a36131205386a6854265216585649154 5 6 (75180541847744) box30300_9_gram31 box30300_9_gram32
private theorem box30300_9_gram30_checked : box30300_9_gram30.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram26_right = true :=
  Tree.checkToFrom_split_eq box30300_9_gram30_run box30300_9_gram30_left_eq box30300_9_gram30_right_eq box30300_9_gram31_checked box30300_9_gram32_checked

def box30300_9_gram26 : Tree 12 := .split 2 0x96516154 4 5 (80340604592045) box30300_9_gram27 box30300_9_gram30
private theorem box30300_9_gram26_checked : box30300_9_gram26.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram25_left = true :=
  Tree.checkToFrom_split_eq box30300_9_gram26_run box30300_9_gram26_left_eq box30300_9_gram26_right_eq box30300_9_gram27_checked box30300_9_gram30_checked

private theorem box30300_9_gram33_run : box30300_9_gram25_right.bind (run row30300Orientation.signs 0 0x0) = box30300_9_gram25_right :=
  run_from_zero row30300Orientation.signs 0 box30300_9_gram25_right

private def box30300_9_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram25_right 0 0 4 5 (80340604592045) false).map Grid.toRows)
private def box30300_9_gram33_left : Option (Grid 12) := box30300_9_gram33_leftRows.map Grid.ofRows
private theorem box30300_9_gram33_left_eq : splitChild? row30300Orientation.signs box30300_9_gram25_right 0 0 4 5 (80340604592045) false = box30300_9_gram33_left := by decide +kernel

private def box30300_9_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram25_right 0 0 4 5 (80340604592045) true).map Grid.toRows)
private def box30300_9_gram33_right : Option (Grid 12) := box30300_9_gram33_rightRows.map Grid.ofRows
private theorem box30300_9_gram33_right_eq : splitChild? row30300Orientation.signs box30300_9_gram25_right 0 0 4 5 (80340604592045) true = box30300_9_gram33_right := by decide +kernel

private def box30300_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram33_left.bind (run row30300Orientation.signs 6 0xa3613120a685216585646154))).map Grid.toRows)
private def box30300_9_gram34_run0 : Option (Grid 12) := box30300_9_gram34_run0Rows.map Grid.ofRows
private theorem box30300_9_gram34_run0_eq : (box30300_9_gram33_left.bind (run row30300Orientation.signs 6 0xa3613120a685216585646154)) = box30300_9_gram34_run0 := by decide +kernel

private theorem box30300_9_gram34_run : box30300_9_gram33_left.bind (run row30300Orientation.signs 6 0xa3613120a685216585646154) = box30300_9_gram34_run0 :=
  box30300_9_gram34_run0_eq

private def box30300_9_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram34_run0 0 0 5 6 (95925795842076) false).map Grid.toRows)
private def box30300_9_gram34_left : Option (Grid 12) := box30300_9_gram34_leftRows.map Grid.ofRows
private theorem box30300_9_gram34_left_eq : splitChild? row30300Orientation.signs box30300_9_gram34_run0 0 0 5 6 (95925795842076) false = box30300_9_gram34_left := by decide +kernel

private def box30300_9_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram34_run0 0 0 5 6 (95925795842076) true).map Grid.toRows)
private def box30300_9_gram34_right : Option (Grid 12) := box30300_9_gram34_rightRows.map Grid.ofRows
private theorem box30300_9_gram34_right_eq : splitChild? row30300Orientation.signs box30300_9_gram34_run0 0 0 5 6 (95925795842076) true = box30300_9_gram34_right := by decide +kernel

private def box30300_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram34_left.bind (run row30300Orientation.signs 15 0x658353626352321053a8a3653165536153a831a65386a685216585646154))).map Grid.toRows)
private def box30300_9_gram35_run0 : Option (Grid 12) := box30300_9_gram35_run0Rows.map Grid.ofRows
private theorem box30300_9_gram35_run0_eq : (box30300_9_gram34_left.bind (run row30300Orientation.signs 15 0x658353626352321053a8a3653165536153a831a65386a685216585646154)) = box30300_9_gram35_run0 := by decide +kernel

private theorem box30300_9_gram35_run : box30300_9_gram34_left.bind (run row30300Orientation.signs 15 0x658353626352321053a8a3653165536153a831a65386a685216585646154) = box30300_9_gram35_run0 :=
  box30300_9_gram35_run0_eq

def box30300_9_gram35 : Tree 12 := .close 15 0x658353626352321053a8a3653165536153a831a65386a685216585646154
private theorem box30300_9_gram35_checked : box30300_9_gram35.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram34_left = true :=
  Tree.checkToFrom_close_eq box30300_9_gram35_run (by decide +kernel)

private def box30300_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram34_right.bind (run row30300Orientation.signs 21 0x538653626352321063a8a36531655362321053a831655362a361321053a831a6a68521658564a6546154))).map Grid.toRows)
private def box30300_9_gram36_run0 : Option (Grid 12) := box30300_9_gram36_run0Rows.map Grid.ofRows
private theorem box30300_9_gram36_run0_eq : (box30300_9_gram34_right.bind (run row30300Orientation.signs 21 0x538653626352321063a8a36531655362321053a831655362a361321053a831a6a68521658564a6546154)) = box30300_9_gram36_run0 := by decide +kernel

private theorem box30300_9_gram36_run : box30300_9_gram34_right.bind (run row30300Orientation.signs 21 0x538653626352321063a8a36531655362321053a831655362a361321053a831a6a68521658564a6546154) = box30300_9_gram36_run0 :=
  box30300_9_gram36_run0_eq

def box30300_9_gram36 : Tree 12 := .close 21 0x538653626352321063a8a36531655362321053a831655362a361321053a831a6a68521658564a6546154
private theorem box30300_9_gram36_checked : box30300_9_gram36.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram34_right = true :=
  Tree.checkToFrom_close_eq box30300_9_gram36_run (by decide +kernel)

def box30300_9_gram34 : Tree 12 := .split 6 0xa3613120a685216585646154 5 6 (95925795842076) box30300_9_gram35 box30300_9_gram36
private theorem box30300_9_gram34_checked : box30300_9_gram34.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram33_left = true :=
  Tree.checkToFrom_split_eq box30300_9_gram34_run box30300_9_gram34_left_eq box30300_9_gram34_right_eq box30300_9_gram35_checked box30300_9_gram36_checked

private def box30300_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram33_right.bind (run row30300Orientation.signs 1 0x9154))).map Grid.toRows)
private def box30300_9_gram37_run0 : Option (Grid 12) := box30300_9_gram37_run0Rows.map Grid.ofRows
private theorem box30300_9_gram37_run0_eq : (box30300_9_gram33_right.bind (run row30300Orientation.signs 1 0x9154)) = box30300_9_gram37_run0 := by decide +kernel

private theorem box30300_9_gram37_run : box30300_9_gram33_right.bind (run row30300Orientation.signs 1 0x9154) = box30300_9_gram37_run0 :=
  box30300_9_gram37_run0_eq

private def box30300_9_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram37_run0 0 0 5 6 (95925795842076) false).map Grid.toRows)
private def box30300_9_gram37_left : Option (Grid 12) := box30300_9_gram37_leftRows.map Grid.ofRows
private theorem box30300_9_gram37_left_eq : splitChild? row30300Orientation.signs box30300_9_gram37_run0 0 0 5 6 (95925795842076) false = box30300_9_gram37_left := by decide +kernel

private def box30300_9_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram37_run0 0 0 5 6 (95925795842076) true).map Grid.toRows)
private def box30300_9_gram37_right : Option (Grid 12) := box30300_9_gram37_rightRows.map Grid.ofRows
private theorem box30300_9_gram37_right_eq : splitChild? row30300Orientation.signs box30300_9_gram37_run0 0 0 5 6 (95925795842076) true = box30300_9_gram37_right := by decide +kernel

private def box30300_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram37_left.bind (run row30300Orientation.signs 17 0x536232103165536232103165532053a8a961a36150213120a6852165856496546154))).map Grid.toRows)
private def box30300_9_gram38_run0 : Option (Grid 12) := box30300_9_gram38_run0Rows.map Grid.ofRows
private theorem box30300_9_gram38_run0_eq : (box30300_9_gram37_left.bind (run row30300Orientation.signs 17 0x536232103165536232103165532053a8a961a36150213120a6852165856496546154)) = box30300_9_gram38_run0 := by decide +kernel

private theorem box30300_9_gram38_run : box30300_9_gram37_left.bind (run row30300Orientation.signs 17 0x536232103165536232103165532053a8a961a36150213120a6852165856496546154) = box30300_9_gram38_run0 :=
  box30300_9_gram38_run0_eq

private def box30300_9_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram38_run0 0 0 4 5 (86042924365058) false).map Grid.toRows)
private def box30300_9_gram38_left : Option (Grid 12) := box30300_9_gram38_leftRows.map Grid.ofRows
private theorem box30300_9_gram38_left_eq : splitChild? row30300Orientation.signs box30300_9_gram38_run0 0 0 4 5 (86042924365058) false = box30300_9_gram38_left := by decide +kernel

private def box30300_9_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram38_run0 0 0 4 5 (86042924365058) true).map Grid.toRows)
private def box30300_9_gram38_right : Option (Grid 12) := box30300_9_gram38_rightRows.map Grid.ofRows
private theorem box30300_9_gram38_right_eq : splitChild? row30300Orientation.signs box30300_9_gram38_run0 0 0 4 5 (86042924365058) true = box30300_9_gram38_right := by decide +kernel

private def box30300_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram38_left.bind (run row30300Orientation.signs 20 0xa253a24343825362321053a831a6a195a6856385a285a3658265426521658564a954a65491546154))).map Grid.toRows)
private def box30300_9_gram39_run0 : Option (Grid 12) := box30300_9_gram39_run0Rows.map Grid.ofRows
private theorem box30300_9_gram39_run0_eq : (box30300_9_gram38_left.bind (run row30300Orientation.signs 20 0xa253a24343825362321053a831a6a195a6856385a285a3658265426521658564a954a65491546154)) = box30300_9_gram39_run0 := by decide +kernel

private theorem box30300_9_gram39_run : box30300_9_gram38_left.bind (run row30300Orientation.signs 20 0xa253a24343825362321053a831a6a195a6856385a285a3658265426521658564a954a65491546154) = box30300_9_gram39_run0 :=
  box30300_9_gram39_run0_eq

def box30300_9_gram39 : Tree 12 := .close 20 0xa253a24343825362321053a831a6a195a6856385a285a3658265426521658564a954a65491546154
private theorem box30300_9_gram39_checked : box30300_9_gram39.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram38_left = true :=
  Tree.checkToFrom_close_eq box30300_9_gram39_run (by decide +kernel)

private def box30300_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram38_right.bind (run row30300Orientation.signs 8 0x85636352321053a83165216585646154))).map Grid.toRows)
private def box30300_9_gram40_run0 : Option (Grid 12) := box30300_9_gram40_run0Rows.map Grid.ofRows
private theorem box30300_9_gram40_run0_eq : (box30300_9_gram38_right.bind (run row30300Orientation.signs 8 0x85636352321053a83165216585646154)) = box30300_9_gram40_run0 := by decide +kernel

private theorem box30300_9_gram40_run : box30300_9_gram38_right.bind (run row30300Orientation.signs 8 0x85636352321053a83165216585646154) = box30300_9_gram40_run0 :=
  box30300_9_gram40_run0_eq

def box30300_9_gram40 : Tree 12 := .close 8 0x85636352321053a83165216585646154
private theorem box30300_9_gram40_checked : box30300_9_gram40.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram38_right = true :=
  Tree.checkToFrom_close_eq box30300_9_gram40_run (by decide +kernel)

def box30300_9_gram38 : Tree 12 := .split 17 0x536232103165536232103165532053a8a961a36150213120a6852165856496546154 4 5 (86042924365058) box30300_9_gram39 box30300_9_gram40
private theorem box30300_9_gram38_checked : box30300_9_gram38.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram37_left = true :=
  Tree.checkToFrom_split_eq box30300_9_gram38_run box30300_9_gram38_left_eq box30300_9_gram38_right_eq box30300_9_gram39_checked box30300_9_gram40_checked

private def box30300_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram37_right.bind (run row30300Orientation.signs 19 0xa361a6b13120a1952165a9546154a942b1946184a254925481548196b46542658564a6549654))).map Grid.toRows)
private def box30300_9_gram41_run0 : Option (Grid 12) := box30300_9_gram41_run0Rows.map Grid.ofRows
private theorem box30300_9_gram41_run0_eq : (box30300_9_gram37_right.bind (run row30300Orientation.signs 19 0xa361a6b13120a1952165a9546154a942b1946184a254925481548196b46542658564a6549654)) = box30300_9_gram41_run0 := by decide +kernel

private theorem box30300_9_gram41_run : box30300_9_gram37_right.bind (run row30300Orientation.signs 19 0xa361a6b13120a1952165a9546154a942b1946184a254925481548196b46542658564a6549654) = box30300_9_gram41_run0 :=
  box30300_9_gram41_run0_eq

private def box30300_9_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram41_run0 0 0 4 5 (86042924365058) false).map Grid.toRows)
private def box30300_9_gram41_left : Option (Grid 12) := box30300_9_gram41_leftRows.map Grid.ofRows
private theorem box30300_9_gram41_left_eq : splitChild? row30300Orientation.signs box30300_9_gram41_run0 0 0 4 5 (86042924365058) false = box30300_9_gram41_left := by decide +kernel

private def box30300_9_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram41_run0 0 0 4 5 (86042924365058) true).map Grid.toRows)
private def box30300_9_gram41_right : Option (Grid 12) := box30300_9_gram41_rightRows.map Grid.ofRows
private theorem box30300_9_gram41_right_eq : splitChild? row30300Orientation.signs box30300_9_gram41_run0 0 0 4 5 (86042924365058) true = box30300_9_gram41_right := by decide +kernel

private def box30300_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram41_left.bind (run row30300Orientation.signs 23 0x63a5a6856583856353626352321063a853a831655362a3613120321053a831a6a195a68521658564a95491546154))).map Grid.toRows)
private def box30300_9_gram42_run0 : Option (Grid 12) := box30300_9_gram42_run0Rows.map Grid.ofRows
private theorem box30300_9_gram42_run0_eq : (box30300_9_gram41_left.bind (run row30300Orientation.signs 23 0x63a5a6856583856353626352321063a853a831655362a3613120321053a831a6a195a68521658564a95491546154)) = box30300_9_gram42_run0 := by decide +kernel

private theorem box30300_9_gram42_run : box30300_9_gram41_left.bind (run row30300Orientation.signs 23 0x63a5a6856583856353626352321063a853a831655362a3613120321053a831a6a195a68521658564a95491546154) = box30300_9_gram42_run0 :=
  box30300_9_gram42_run0_eq

def box30300_9_gram42 : Tree 12 := .close 23 0x63a5a6856583856353626352321063a853a831655362a3613120321053a831a6a195a68521658564a95491546154
private theorem box30300_9_gram42_checked : box30300_9_gram42.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram41_left = true :=
  Tree.checkToFrom_close_eq box30300_9_gram42_run (by decide +kernel)

private def box30300_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram41_right.bind (run row30300Orientation.signs 20 0x32103165a361a6b1ba6153989361312093b853a8a1952165b19498648564a954a654965491546154))).map Grid.toRows)
private def box30300_9_gram43_run0 : Option (Grid 12) := box30300_9_gram43_run0Rows.map Grid.ofRows
private theorem box30300_9_gram43_run0_eq : (box30300_9_gram41_right.bind (run row30300Orientation.signs 20 0x32103165a361a6b1ba6153989361312093b853a8a1952165b19498648564a954a654965491546154)) = box30300_9_gram43_run0 := by decide +kernel

private theorem box30300_9_gram43_run : box30300_9_gram41_right.bind (run row30300Orientation.signs 20 0x32103165a361a6b1ba6153989361312093b853a8a1952165b19498648564a954a654965491546154) = box30300_9_gram43_run0 :=
  box30300_9_gram43_run0_eq

private def box30300_9_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram43_run0 0 0 5 6 (101112109340659) false).map Grid.toRows)
private def box30300_9_gram43_left : Option (Grid 12) := box30300_9_gram43_leftRows.map Grid.ofRows
private theorem box30300_9_gram43_left_eq : splitChild? row30300Orientation.signs box30300_9_gram43_run0 0 0 5 6 (101112109340659) false = box30300_9_gram43_left := by decide +kernel

private def box30300_9_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram43_run0 0 0 5 6 (101112109340659) true).map Grid.toRows)
private def box30300_9_gram43_right : Option (Grid 12) := box30300_9_gram43_rightRows.map Grid.ofRows
private theorem box30300_9_gram43_right_eq : splitChild? row30300Orientation.signs box30300_9_gram43_run0 0 0 5 6 (101112109340659) true = box30300_9_gram43_right := by decide +kernel

private def box30300_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram43_left.bind (run row30300Orientation.signs 15 0x85635362635263a13120321053a832a831a6a685a2858265216585646154))).map Grid.toRows)
private def box30300_9_gram44_run0 : Option (Grid 12) := box30300_9_gram44_run0Rows.map Grid.ofRows
private theorem box30300_9_gram44_run0_eq : (box30300_9_gram43_left.bind (run row30300Orientation.signs 15 0x85635362635263a13120321053a832a831a6a685a2858265216585646154)) = box30300_9_gram44_run0 := by decide +kernel

private theorem box30300_9_gram44_run : box30300_9_gram43_left.bind (run row30300Orientation.signs 15 0x85635362635263a13120321053a832a831a6a685a2858265216585646154) = box30300_9_gram44_run0 :=
  box30300_9_gram44_run0_eq

def box30300_9_gram44 : Tree 12 := .close 15 0x85635362635263a13120321053a832a831a6a685a2858265216585646154
private theorem box30300_9_gram44_checked : box30300_9_gram44.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram43_left = true :=
  Tree.checkToFrom_close_eq box30300_9_gram44_run (by decide +kernel)

private def box30300_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram43_right.bind (run row30300Orientation.signs 30 0x32103298319893b7b3a797b5b385a36575a4925481545362321075ba63a853a8b598b896a6857465826542653165216598648564a654965461545362))).map Grid.toRows)
private def box30300_9_gram45_run0 : Option (Grid 12) := box30300_9_gram45_run0Rows.map Grid.ofRows
private theorem box30300_9_gram45_run0_eq : (box30300_9_gram43_right.bind (run row30300Orientation.signs 30 0x32103298319893b7b3a797b5b385a36575a4925481545362321075ba63a853a8b598b896a6857465826542653165216598648564a654965461545362)) = box30300_9_gram45_run0 := by decide +kernel

private theorem box30300_9_gram45_run : box30300_9_gram43_right.bind (run row30300Orientation.signs 30 0x32103298319893b7b3a797b5b385a36575a4925481545362321075ba63a853a8b598b896a6857465826542653165216598648564a654965461545362) = box30300_9_gram45_run0 :=
  box30300_9_gram45_run0_eq

def box30300_9_gram45 : Tree 12 := .close 30 0x32103298319893b7b3a797b5b385a36575a4925481545362321075ba63a853a8b598b896a6857465826542653165216598648564a654965461545362
private theorem box30300_9_gram45_checked : box30300_9_gram45.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram43_right = true :=
  Tree.checkToFrom_close_eq box30300_9_gram45_run (by decide +kernel)

def box30300_9_gram43 : Tree 12 := .split 20 0x32103165a361a6b1ba6153989361312093b853a8a1952165b19498648564a954a654965491546154 5 6 (101112109340659) box30300_9_gram44 box30300_9_gram45
private theorem box30300_9_gram43_checked : box30300_9_gram43.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram41_right = true :=
  Tree.checkToFrom_split_eq box30300_9_gram43_run box30300_9_gram43_left_eq box30300_9_gram43_right_eq box30300_9_gram44_checked box30300_9_gram45_checked

def box30300_9_gram41 : Tree 12 := .split 19 0xa361a6b13120a1952165a9546154a942b1946184a254925481548196b46542658564a6549654 4 5 (86042924365058) box30300_9_gram42 box30300_9_gram43
private theorem box30300_9_gram41_checked : box30300_9_gram41.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram37_right = true :=
  Tree.checkToFrom_split_eq box30300_9_gram41_run box30300_9_gram41_left_eq box30300_9_gram41_right_eq box30300_9_gram42_checked box30300_9_gram43_checked

def box30300_9_gram37 : Tree 12 := .split 1 0x9154 5 6 (95925795842076) box30300_9_gram38 box30300_9_gram41
private theorem box30300_9_gram37_checked : box30300_9_gram37.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram33_right = true :=
  Tree.checkToFrom_split_eq box30300_9_gram37_run box30300_9_gram37_left_eq box30300_9_gram37_right_eq box30300_9_gram38_checked box30300_9_gram41_checked

def box30300_9_gram33 : Tree 12 := .split 0 0x0 4 5 (80340604592045) box30300_9_gram34 box30300_9_gram37
private theorem box30300_9_gram33_checked : box30300_9_gram33.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram25_right = true :=
  Tree.checkToFrom_split_eq box30300_9_gram33_run box30300_9_gram33_left_eq box30300_9_gram33_right_eq box30300_9_gram34_checked box30300_9_gram37_checked

def box30300_9_gram25 : Tree 12 := .split 2 0x21949154 5 6 (85553168844910) box30300_9_gram26 box30300_9_gram33
theorem box30300_9_gram25_checked : box30300_9_gram25.checkToFrom row30300Orientation.signs (fun _ => false) box30300_9_gram24_left = true :=
  Tree.checkToFrom_split_eq box30300_9_gram25_run box30300_9_gram25_left_eq box30300_9_gram25_right_eq box30300_9_gram26_checked box30300_9_gram33_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
