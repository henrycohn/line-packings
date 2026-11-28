module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box08.Bounds

/-! # Gram checks for row 30300 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30300_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram28_left.bind (run row30300Orientation.signs 2 0x21949154))).map Grid.toRows)
private def box30300_8_gram29_run0 : Option (Grid 12) := box30300_8_gram29_run0Rows.map Grid.ofRows
private theorem box30300_8_gram29_run0_eq : (box30300_8_gram28_left.bind (run row30300Orientation.signs 2 0x21949154)) = box30300_8_gram29_run0 := by decide +kernel

private theorem box30300_8_gram29_run : box30300_8_gram28_left.bind (run row30300Orientation.signs 2 0x21949154) = box30300_8_gram29_run0 :=
  box30300_8_gram29_run0_eq

private def box30300_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram29_run0 0 0 5 6 (85159430561877) false).map Grid.toRows)
private def box30300_8_gram29_left : Option (Grid 12) := box30300_8_gram29_leftRows.map Grid.ofRows
private theorem box30300_8_gram29_left_eq : splitChild? row30300Orientation.signs box30300_8_gram29_run0 0 0 5 6 (85159430561877) false = box30300_8_gram29_left := by decide +kernel

private def box30300_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram29_run0 0 0 5 6 (85159430561877) true).map Grid.toRows)
private def box30300_8_gram29_right : Option (Grid 12) := box30300_8_gram29_rightRows.map Grid.ofRows
private theorem box30300_8_gram29_right_eq : splitChild? row30300Orientation.signs box30300_8_gram29_run0 0 0 5 6 (85159430561877) true = box30300_8_gram29_right := by decide +kernel

private def box30300_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram29_left.bind (run row30300Orientation.signs 2 0x96516154))).map Grid.toRows)
private def box30300_8_gram30_run0 : Option (Grid 12) := box30300_8_gram30_run0Rows.map Grid.ofRows
private theorem box30300_8_gram30_run0_eq : (box30300_8_gram29_left.bind (run row30300Orientation.signs 2 0x96516154)) = box30300_8_gram30_run0 := by decide +kernel

private theorem box30300_8_gram30_run : box30300_8_gram29_left.bind (run row30300Orientation.signs 2 0x96516154) = box30300_8_gram30_run0 :=
  box30300_8_gram30_run0_eq

private def box30300_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram30_run0 0 0 4 5 (80006588117722) false).map Grid.toRows)
private def box30300_8_gram30_left : Option (Grid 12) := box30300_8_gram30_leftRows.map Grid.ofRows
private theorem box30300_8_gram30_left_eq : splitChild? row30300Orientation.signs box30300_8_gram30_run0 0 0 4 5 (80006588117722) false = box30300_8_gram30_left := by decide +kernel

private def box30300_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram30_run0 0 0 4 5 (80006588117722) true).map Grid.toRows)
private def box30300_8_gram30_right : Option (Grid 12) := box30300_8_gram30_rightRows.map Grid.ofRows
private theorem box30300_8_gram30_right_eq : splitChild? row30300Orientation.signs box30300_8_gram30_run0 0 0 4 5 (80006588117722) true = box30300_8_gram30_right := by decide +kernel

private def box30300_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram30_left.bind (run row30300Orientation.signs 32 0x4286429592b3b2938293b263b36193613120321093b8b1983198b3a7a36521658194619498649254215496b381b3ba6193b853a8a3b7b3a742868293ba73b163ba61b36193b8b3a793b6a365ba73b16353623210b3a73165ba73ba61b361a3619361536153a8b198b3a731a6a1958164a954a65481542154ba61a361a9413120b1989386a685826542658165216561949864856496549154))).map Grid.toRows)
private def box30300_8_gram31_run0 : Option (Grid 12) := box30300_8_gram31_run0Rows.map Grid.ofRows
private theorem box30300_8_gram31_run0_eq : (box30300_8_gram30_left.bind (run row30300Orientation.signs 32 0x4286429592b3b2938293b263b36193613120321093b8b1983198b3a7a36521658194619498649254215496b381b3ba6193b853a8a3b7b3a742868293ba73b163ba61b36193b8b3a793b6a365ba73b16353623210b3a73165ba73ba61b361a3619361536153a8b198b3a731a6a1958164a954a65481542154ba61a361a9413120b1989386a685826542658165216561949864856496549154)) = box30300_8_gram31_run0 := by decide +kernel

private def box30300_8_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram31_run0.bind (run row30300Orientation.signs 32 0x4286429592b3b2938293b263b36193613120321093b8b1983198b3a7a36521658194619498649254215496b381b3ba6193b853a8a3b7b3a742868293ba73b163ba61b36193b8b3a793b6a365ba73b16353623210b3a73165))).map Grid.toRows)
private def box30300_8_gram31_run32 : Option (Grid 12) := box30300_8_gram31_run32Rows.map Grid.ofRows
private theorem box30300_8_gram31_run32_eq : (box30300_8_gram31_run0.bind (run row30300Orientation.signs 32 0x4286429592b3b2938293b263b36193613120321093b8b1983198b3a7a36521658194619498649254215496b381b3ba6193b853a8a3b7b3a742868293ba73b163ba61b36193b8b3a793b6a365ba73b16353623210b3a73165)) = box30300_8_gram31_run32 := by decide +kernel

private def box30300_8_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram31_run32.bind (run row30300Orientation.signs 12 0x4286429592b3b2938293b263b36193613120321093b8b198))).map Grid.toRows)
private def box30300_8_gram31_run64 : Option (Grid 12) := box30300_8_gram31_run64Rows.map Grid.ofRows
private theorem box30300_8_gram31_run64_eq : (box30300_8_gram31_run32.bind (run row30300Orientation.signs 12 0x4286429592b3b2938293b263b36193613120321093b8b198)) = box30300_8_gram31_run64 := by decide +kernel

private theorem box30300_8_gram31_run : box30300_8_gram30_left.bind (run row30300Orientation.signs 76 0x4286429592b3b2938293b263b36193613120321093b8b1983198b3a7a36521658194619498649254215496b381b3ba6193b853a8a3b7b3a742868293ba73b163ba61b36193b8b3a793b6a365ba73b16353623210b3a73165ba73ba61b361a3619361536153a8b198b3a731a6a1958164a954a65481542154ba61a361a9413120b1989386a685826542658165216561949864856496549154) = box30300_8_gram31_run64 :=
  run_from_eq row30300Orientation.signs 32 44 0x4286429592b3b2938293b263b36193613120321093b8b1983198b3a7a36521658194619498649254215496b381b3ba6193b853a8a3b7b3a742868293ba73b163ba61b36193b8b3a793b6a365ba73b16353623210b3a73165ba73ba61b361a3619361536153a8b198b3a731a6a1958164a954a65481542154ba61a361a9413120b1989386a685826542658165216561949864856496549154 box30300_8_gram31_run0_eq (run_from_eq row30300Orientation.signs 32 12 0x4286429592b3b2938293b263b36193613120321093b8b1983198b3a7a36521658194619498649254215496b381b3ba6193b853a8a3b7b3a742868293ba73b163ba61b36193b8b3a793b6a365ba73b16353623210b3a73165 box30300_8_gram31_run32_eq (box30300_8_gram31_run64_eq))

def box30300_8_gram31 : Tree 12 := .close 76 0x4286429592b3b2938293b263b36193613120321093b8b1983198b3a7a36521658194619498649254215496b381b3ba6193b853a8a3b7b3a742868293ba73b163ba61b36193b8b3a793b6a365ba73b16353623210b3a73165ba73ba61b361a3619361536153a8b198b3a731a6a1958164a954a65481542154ba61a361a9413120b1989386a685826542658165216561949864856496549154
private theorem box30300_8_gram31_checked : box30300_8_gram31.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram30_left = true :=
  Tree.checkToFrom_close_eq box30300_8_gram31_run (by decide +kernel)

private def box30300_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram30_right.bind (run row30300Orientation.signs 17 0x5361a1953165a954a94253a8a254a3613120a68542652165b1946194856496549154))).map Grid.toRows)
private def box30300_8_gram32_run0 : Option (Grid 12) := box30300_8_gram32_run0Rows.map Grid.ofRows
private theorem box30300_8_gram32_run0_eq : (box30300_8_gram30_right.bind (run row30300Orientation.signs 17 0x5361a1953165a954a94253a8a254a3613120a68542652165b1946194856496549154)) = box30300_8_gram32_run0 := by decide +kernel

private theorem box30300_8_gram32_run : box30300_8_gram30_right.bind (run row30300Orientation.signs 17 0x5361a1953165a954a94253a8a254a3613120a68542652165b1946194856496549154) = box30300_8_gram32_run0 :=
  box30300_8_gram32_run0_eq

private def box30300_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram32_run0 0 0 5 6 (74671364534579) false).map Grid.toRows)
private def box30300_8_gram32_left : Option (Grid 12) := box30300_8_gram32_leftRows.map Grid.ofRows
private theorem box30300_8_gram32_left_eq : splitChild? row30300Orientation.signs box30300_8_gram32_run0 0 0 5 6 (74671364534579) false = box30300_8_gram32_left := by decide +kernel

private def box30300_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram32_run0 0 0 5 6 (74671364534579) true).map Grid.toRows)
private def box30300_8_gram32_right : Option (Grid 12) := box30300_8_gram32_rightRows.map Grid.ofRows
private theorem box30300_8_gram32_right_eq : splitChild? row30300Orientation.signs box30300_8_gram32_run0 0 0 5 6 (74671364534579) true = box30300_8_gram32_right := by decide +kernel

private def box30300_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram32_left.bind (run row30300Orientation.signs 18 0xa3b7a3655362ba61b3613120321053a8b198b196a6853165216581946194986485649654))).map Grid.toRows)
private def box30300_8_gram33_run0 : Option (Grid 12) := box30300_8_gram33_run0Rows.map Grid.ofRows
private theorem box30300_8_gram33_run0_eq : (box30300_8_gram32_left.bind (run row30300Orientation.signs 18 0xa3b7a3655362ba61b3613120321053a8b198b196a6853165216581946194986485649654)) = box30300_8_gram33_run0 := by decide +kernel

private theorem box30300_8_gram33_run : box30300_8_gram32_left.bind (run row30300Orientation.signs 18 0xa3b7a3655362ba61b3613120321053a8b198b196a6853165216581946194986485649654) = box30300_8_gram33_run0 :=
  box30300_8_gram33_run0_eq

def box30300_8_gram33 : Tree 12 := .close 18 0xa3b7a3655362ba61b3613120321053a8b198b196a6853165216581946194986485649654
private theorem box30300_8_gram33_checked : box30300_8_gram33.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram32_left = true :=
  Tree.checkToFrom_close_eq box30300_8_gram33_run (by decide +kernel)

private def box30300_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram32_right.bind (run row30300Orientation.signs 18 0x53a8a3b7856353626352ba61b3613120321053a8b196a685b16531652165619485649654))).map Grid.toRows)
private def box30300_8_gram34_run0 : Option (Grid 12) := box30300_8_gram34_run0Rows.map Grid.ofRows
private theorem box30300_8_gram34_run0_eq : (box30300_8_gram32_right.bind (run row30300Orientation.signs 18 0x53a8a3b7856353626352ba61b3613120321053a8b196a685b16531652165619485649654)) = box30300_8_gram34_run0 := by decide +kernel

private theorem box30300_8_gram34_run : box30300_8_gram32_right.bind (run row30300Orientation.signs 18 0x53a8a3b7856353626352ba61b3613120321053a8b196a685b16531652165619485649654) = box30300_8_gram34_run0 :=
  box30300_8_gram34_run0_eq

def box30300_8_gram34 : Tree 12 := .close 18 0x53a8a3b7856353626352ba61b3613120321053a8b196a685b16531652165619485649654
private theorem box30300_8_gram34_checked : box30300_8_gram34.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram32_right = true :=
  Tree.checkToFrom_close_eq box30300_8_gram34_run (by decide +kernel)

def box30300_8_gram32 : Tree 12 := .split 17 0x5361a1953165a954a94253a8a254a3613120a68542652165b1946194856496549154 5 6 (74671364534579) box30300_8_gram33 box30300_8_gram34
private theorem box30300_8_gram32_checked : box30300_8_gram32.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram30_right = true :=
  Tree.checkToFrom_split_eq box30300_8_gram32_run box30300_8_gram32_left_eq box30300_8_gram32_right_eq box30300_8_gram33_checked box30300_8_gram34_checked

def box30300_8_gram30 : Tree 12 := .split 2 0x96516154 4 5 (80006588117722) box30300_8_gram31 box30300_8_gram32
private theorem box30300_8_gram30_checked : box30300_8_gram30.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram29_left = true :=
  Tree.checkToFrom_split_eq box30300_8_gram30_run box30300_8_gram30_left_eq box30300_8_gram30_right_eq box30300_8_gram31_checked box30300_8_gram32_checked

private theorem box30300_8_gram35_run : box30300_8_gram29_right.bind (run row30300Orientation.signs 0 0x0) = box30300_8_gram29_right :=
  run_from_zero row30300Orientation.signs 0 box30300_8_gram29_right

private def box30300_8_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram29_right 0 0 4 5 (80006588117722) false).map Grid.toRows)
private def box30300_8_gram35_left : Option (Grid 12) := box30300_8_gram35_leftRows.map Grid.ofRows
private theorem box30300_8_gram35_left_eq : splitChild? row30300Orientation.signs box30300_8_gram29_right 0 0 4 5 (80006588117722) false = box30300_8_gram35_left := by decide +kernel

private def box30300_8_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram29_right 0 0 4 5 (80006588117722) true).map Grid.toRows)
private def box30300_8_gram35_right : Option (Grid 12) := box30300_8_gram35_rightRows.map Grid.ofRows
private theorem box30300_8_gram35_right_eq : splitChild? row30300Orientation.signs box30300_8_gram29_right 0 0 4 5 (80006588117722) true = box30300_8_gram35_right := by decide +kernel

private def box30300_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram35_left.bind (run row30300Orientation.signs 10 0xa361a195a954a9413120a6852165856491546154))).map Grid.toRows)
private def box30300_8_gram36_run0 : Option (Grid 12) := box30300_8_gram36_run0Rows.map Grid.ofRows
private theorem box30300_8_gram36_run0_eq : (box30300_8_gram35_left.bind (run row30300Orientation.signs 10 0xa361a195a954a9413120a6852165856491546154)) = box30300_8_gram36_run0 := by decide +kernel

private theorem box30300_8_gram36_run : box30300_8_gram35_left.bind (run row30300Orientation.signs 10 0xa361a195a954a9413120a6852165856491546154) = box30300_8_gram36_run0 :=
  box30300_8_gram36_run0_eq

private def box30300_8_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram36_run0 0 0 5 6 (95647496589175) false).map Grid.toRows)
private def box30300_8_gram36_left : Option (Grid 12) := box30300_8_gram36_leftRows.map Grid.ofRows
private theorem box30300_8_gram36_left_eq : splitChild? row30300Orientation.signs box30300_8_gram36_run0 0 0 5 6 (95647496589175) false = box30300_8_gram36_left := by decide +kernel

private def box30300_8_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram36_run0 0 0 5 6 (95647496589175) true).map Grid.toRows)
private def box30300_8_gram36_right : Option (Grid 12) := box30300_8_gram36_rightRows.map Grid.ofRows
private theorem box30300_8_gram36_right_eq : splitChild? row30300Orientation.signs box30300_8_gram36_run0 0 0 5 6 (95647496589175) true = box30300_8_gram36_right := by decide +kernel

private def box30300_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram36_left.bind (run row30300Orientation.signs 16 0x5386638585646583856353626352321053a831a65386a68521658564a6546154))).map Grid.toRows)
private def box30300_8_gram37_run0 : Option (Grid 12) := box30300_8_gram37_run0Rows.map Grid.ofRows
private theorem box30300_8_gram37_run0_eq : (box30300_8_gram36_left.bind (run row30300Orientation.signs 16 0x5386638585646583856353626352321053a831a65386a68521658564a6546154)) = box30300_8_gram37_run0 := by decide +kernel

private theorem box30300_8_gram37_run : box30300_8_gram36_left.bind (run row30300Orientation.signs 16 0x5386638585646583856353626352321053a831a65386a68521658564a6546154) = box30300_8_gram37_run0 :=
  box30300_8_gram37_run0_eq

def box30300_8_gram37 : Tree 12 := .close 16 0x5386638585646583856353626352321053a831a65386a68521658564a6546154
private theorem box30300_8_gram37_checked : box30300_8_gram37.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram36_left = true :=
  Tree.checkToFrom_close_eq box30300_8_gram37_run (by decide +kernel)

private def box30300_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram36_right.bind (run row30300Orientation.signs 13 0x856353626352321031655362321053a831a6a685216585646154))).map Grid.toRows)
private def box30300_8_gram38_run0 : Option (Grid 12) := box30300_8_gram38_run0Rows.map Grid.ofRows
private theorem box30300_8_gram38_run0_eq : (box30300_8_gram36_right.bind (run row30300Orientation.signs 13 0x856353626352321031655362321053a831a6a685216585646154)) = box30300_8_gram38_run0 := by decide +kernel

private theorem box30300_8_gram38_run : box30300_8_gram36_right.bind (run row30300Orientation.signs 13 0x856353626352321031655362321053a831a6a685216585646154) = box30300_8_gram38_run0 :=
  box30300_8_gram38_run0_eq

def box30300_8_gram38 : Tree 12 := .close 13 0x856353626352321031655362321053a831a6a685216585646154
private theorem box30300_8_gram38_checked : box30300_8_gram38.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram36_right = true :=
  Tree.checkToFrom_close_eq box30300_8_gram38_run (by decide +kernel)

def box30300_8_gram36 : Tree 12 := .split 10 0xa361a195a954a9413120a6852165856491546154 5 6 (95647496589175) box30300_8_gram37 box30300_8_gram38
private theorem box30300_8_gram36_checked : box30300_8_gram36.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram35_left = true :=
  Tree.checkToFrom_split_eq box30300_8_gram36_run box30300_8_gram36_left_eq box30300_8_gram36_right_eq box30300_8_gram37_checked box30300_8_gram38_checked

private def box30300_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram35_right.bind (run row30300Orientation.signs 1 0x9154))).map Grid.toRows)
private def box30300_8_gram39_run0 : Option (Grid 12) := box30300_8_gram39_run0Rows.map Grid.ofRows
private theorem box30300_8_gram39_run0_eq : (box30300_8_gram35_right.bind (run row30300Orientation.signs 1 0x9154)) = box30300_8_gram39_run0 := by decide +kernel

private theorem box30300_8_gram39_run : box30300_8_gram35_right.bind (run row30300Orientation.signs 1 0x9154) = box30300_8_gram39_run0 :=
  box30300_8_gram39_run0_eq

private def box30300_8_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram39_run0 0 0 5 6 (95647496589175) false).map Grid.toRows)
private def box30300_8_gram39_left : Option (Grid 12) := box30300_8_gram39_leftRows.map Grid.ofRows
private theorem box30300_8_gram39_left_eq : splitChild? row30300Orientation.signs box30300_8_gram39_run0 0 0 5 6 (95647496589175) false = box30300_8_gram39_left := by decide +kernel

private def box30300_8_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram39_run0 0 0 5 6 (95647496589175) true).map Grid.toRows)
private def box30300_8_gram39_right : Option (Grid 12) := box30300_8_gram39_rightRows.map Grid.ofRows
private theorem box30300_8_gram39_right_eq : splitChild? row30300Orientation.signs box30300_8_gram39_run0 0 0 5 6 (95647496589175) true = box30300_8_gram39_right := by decide +kernel

private def box30300_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram39_left.bind (run row30300Orientation.signs 21 0xa2535386a365a28353626352321031655361531053a831a6a265a36150213120a6858265216585646154))).map Grid.toRows)
private def box30300_8_gram40_run0 : Option (Grid 12) := box30300_8_gram40_run0Rows.map Grid.ofRows
private theorem box30300_8_gram40_run0_eq : (box30300_8_gram39_left.bind (run row30300Orientation.signs 21 0xa2535386a365a28353626352321031655361531053a831a6a265a36150213120a6858265216585646154)) = box30300_8_gram40_run0 := by decide +kernel

private theorem box30300_8_gram40_run : box30300_8_gram39_left.bind (run row30300Orientation.signs 21 0xa2535386a365a28353626352321031655361531053a831a6a265a36150213120a6858265216585646154) = box30300_8_gram40_run0 :=
  box30300_8_gram40_run0_eq

def box30300_8_gram40 : Tree 12 := .close 21 0xa2535386a365a28353626352321031655361531053a831a6a265a36150213120a6858265216585646154
private theorem box30300_8_gram40_checked : box30300_8_gram40.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram39_left = true :=
  Tree.checkToFrom_close_eq box30300_8_gram40_run (by decide +kernel)

private def box30300_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram39_right.bind (run row30300Orientation.signs 15 0xa3613120a1952165a9546154a9426184a2548154819642658564a6549654))).map Grid.toRows)
private def box30300_8_gram41_run0 : Option (Grid 12) := box30300_8_gram41_run0Rows.map Grid.ofRows
private theorem box30300_8_gram41_run0_eq : (box30300_8_gram39_right.bind (run row30300Orientation.signs 15 0xa3613120a1952165a9546154a9426184a2548154819642658564a6549654)) = box30300_8_gram41_run0 := by decide +kernel

private theorem box30300_8_gram41_run : box30300_8_gram39_right.bind (run row30300Orientation.signs 15 0xa3613120a1952165a9546154a9426184a2548154819642658564a6549654) = box30300_8_gram41_run0 :=
  box30300_8_gram41_run0_eq

private def box30300_8_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram41_run0 0 0 4 5 (85784143489685) false).map Grid.toRows)
private def box30300_8_gram41_left : Option (Grid 12) := box30300_8_gram41_leftRows.map Grid.ofRows
private theorem box30300_8_gram41_left_eq : splitChild? row30300Orientation.signs box30300_8_gram41_run0 0 0 4 5 (85784143489685) false = box30300_8_gram41_left := by decide +kernel

private def box30300_8_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram41_run0 0 0 4 5 (85784143489685) true).map Grid.toRows)
private def box30300_8_gram41_right : Option (Grid 12) := box30300_8_gram41_rightRows.map Grid.ofRows
private theorem box30300_8_gram41_right_eq : splitChild? row30300Orientation.signs box30300_8_gram41_run0 0 0 4 5 (85784143489685) true = box30300_8_gram41_right := by decide +kernel

private def box30300_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram41_left.bind (run row30300Orientation.signs 20 0xa253a24343825362321063a853a8a3654365a26531655362321053a831a6a6858265216585646154))).map Grid.toRows)
private def box30300_8_gram42_run0 : Option (Grid 12) := box30300_8_gram42_run0Rows.map Grid.ofRows
private theorem box30300_8_gram42_run0_eq : (box30300_8_gram41_left.bind (run row30300Orientation.signs 20 0xa253a24343825362321063a853a8a3654365a26531655362321053a831a6a6858265216585646154)) = box30300_8_gram42_run0 := by decide +kernel

private theorem box30300_8_gram42_run : box30300_8_gram41_left.bind (run row30300Orientation.signs 20 0xa253a24343825362321063a853a8a3654365a26531655362321053a831a6a6858265216585646154) = box30300_8_gram42_run0 :=
  box30300_8_gram42_run0_eq

def box30300_8_gram42 : Tree 12 := .close 20 0xa253a24343825362321063a853a8a3654365a26531655362321053a831a6a6858265216585646154
private theorem box30300_8_gram42_checked : box30300_8_gram42.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram41_left = true :=
  Tree.checkToFrom_close_eq box30300_8_gram42_run (by decide +kernel)

private def box30300_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram41_right.bind (run row30300Orientation.signs 22 0x536232103165536163a853a85398a3619361312093b8b598a195a685216598648564a954a654965491546154))).map Grid.toRows)
private def box30300_8_gram43_run0 : Option (Grid 12) := box30300_8_gram43_run0Rows.map Grid.ofRows
private theorem box30300_8_gram43_run0_eq : (box30300_8_gram41_right.bind (run row30300Orientation.signs 22 0x536232103165536163a853a85398a3619361312093b8b598a195a685216598648564a954a654965491546154)) = box30300_8_gram43_run0 := by decide +kernel

private theorem box30300_8_gram43_run : box30300_8_gram41_right.bind (run row30300Orientation.signs 22 0x536232103165536163a853a85398a3619361312093b8b598a195a685216598648564a954a654965491546154) = box30300_8_gram43_run0 :=
  box30300_8_gram43_run0_eq

private def box30300_8_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram43_run0 0 0 5 6 (100891529602824) false).map Grid.toRows)
private def box30300_8_gram43_left : Option (Grid 12) := box30300_8_gram43_leftRows.map Grid.ofRows
private theorem box30300_8_gram43_left_eq : splitChild? row30300Orientation.signs box30300_8_gram43_run0 0 0 5 6 (100891529602824) false = box30300_8_gram43_left := by decide +kernel

private def box30300_8_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram43_run0 0 0 5 6 (100891529602824) true).map Grid.toRows)
private def box30300_8_gram43_right : Option (Grid 12) := box30300_8_gram43_rightRows.map Grid.ofRows
private theorem box30300_8_gram43_right_eq : splitChild? row30300Orientation.signs box30300_8_gram43_run0 0 0 5 6 (100891529602824) true = box30300_8_gram43_right := by decide +kernel

private def box30300_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram43_left.bind (run row30300Orientation.signs 12 0x321032a8a3b731a6ba85a685b385a2858265216585646154))).map Grid.toRows)
private def box30300_8_gram44_run0 : Option (Grid 12) := box30300_8_gram44_run0Rows.map Grid.ofRows
private theorem box30300_8_gram44_run0_eq : (box30300_8_gram43_left.bind (run row30300Orientation.signs 12 0x321032a8a3b731a6ba85a685b385a2858265216585646154)) = box30300_8_gram44_run0 := by decide +kernel

private theorem box30300_8_gram44_run : box30300_8_gram43_left.bind (run row30300Orientation.signs 12 0x321032a8a3b731a6ba85a685b385a2858265216585646154) = box30300_8_gram44_run0 :=
  box30300_8_gram44_run0_eq

def box30300_8_gram44 : Tree 12 := .close 12 0x321032a8a3b731a6ba85a685b385a2858265216585646154
private theorem box30300_8_gram44_checked : box30300_8_gram44.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram43_left = true :=
  Tree.checkToFrom_close_eq box30300_8_gram44_run (by decide +kernel)

private def box30300_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram43_right.bind (run row30300Orientation.signs 16 0x63a5a685856353626352321063a853a8a685a365316521658564a65461545362))).map Grid.toRows)
private def box30300_8_gram45_run0 : Option (Grid 12) := box30300_8_gram45_run0Rows.map Grid.ofRows
private theorem box30300_8_gram45_run0_eq : (box30300_8_gram43_right.bind (run row30300Orientation.signs 16 0x63a5a685856353626352321063a853a8a685a365316521658564a65461545362)) = box30300_8_gram45_run0 := by decide +kernel

private theorem box30300_8_gram45_run : box30300_8_gram43_right.bind (run row30300Orientation.signs 16 0x63a5a685856353626352321063a853a8a685a365316521658564a65461545362) = box30300_8_gram45_run0 :=
  box30300_8_gram45_run0_eq

def box30300_8_gram45 : Tree 12 := .close 16 0x63a5a685856353626352321063a853a8a685a365316521658564a65461545362
private theorem box30300_8_gram45_checked : box30300_8_gram45.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram43_right = true :=
  Tree.checkToFrom_close_eq box30300_8_gram45_run (by decide +kernel)

def box30300_8_gram43 : Tree 12 := .split 22 0x536232103165536163a853a85398a3619361312093b8b598a195a685216598648564a954a654965491546154 5 6 (100891529602824) box30300_8_gram44 box30300_8_gram45
private theorem box30300_8_gram43_checked : box30300_8_gram43.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram41_right = true :=
  Tree.checkToFrom_split_eq box30300_8_gram43_run box30300_8_gram43_left_eq box30300_8_gram43_right_eq box30300_8_gram44_checked box30300_8_gram45_checked

def box30300_8_gram41 : Tree 12 := .split 15 0xa3613120a1952165a9546154a9426184a2548154819642658564a6549654 4 5 (85784143489685) box30300_8_gram42 box30300_8_gram43
private theorem box30300_8_gram41_checked : box30300_8_gram41.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram39_right = true :=
  Tree.checkToFrom_split_eq box30300_8_gram41_run box30300_8_gram41_left_eq box30300_8_gram41_right_eq box30300_8_gram42_checked box30300_8_gram43_checked

def box30300_8_gram39 : Tree 12 := .split 1 0x9154 5 6 (95647496589175) box30300_8_gram40 box30300_8_gram41
private theorem box30300_8_gram39_checked : box30300_8_gram39.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram35_right = true :=
  Tree.checkToFrom_split_eq box30300_8_gram39_run box30300_8_gram39_left_eq box30300_8_gram39_right_eq box30300_8_gram40_checked box30300_8_gram41_checked

def box30300_8_gram35 : Tree 12 := .split 0 0x0 4 5 (80006588117722) box30300_8_gram36 box30300_8_gram39
private theorem box30300_8_gram35_checked : box30300_8_gram35.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram29_right = true :=
  Tree.checkToFrom_split_eq box30300_8_gram35_run box30300_8_gram35_left_eq box30300_8_gram35_right_eq box30300_8_gram36_checked box30300_8_gram39_checked

def box30300_8_gram29 : Tree 12 := .split 2 0x21949154 5 6 (85159430561877) box30300_8_gram30 box30300_8_gram35
theorem box30300_8_gram29_checked : box30300_8_gram29.checkToFrom row30300Orientation.signs (fun _ => false) box30300_8_gram28_left = true :=
  Tree.checkToFrom_split_eq box30300_8_gram29_run box30300_8_gram29_left_eq box30300_8_gram29_right_eq box30300_8_gram30_checked box30300_8_gram35_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
