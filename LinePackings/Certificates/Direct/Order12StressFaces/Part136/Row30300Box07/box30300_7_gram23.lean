module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box07.Bounds

/-! # Gram checks for row 30300 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30300_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram22_left.bind (run row30300Orientation.signs 2 0x21949154))).map Grid.toRows)
private def box30300_7_gram23_run0 : Option (Grid 12) := box30300_7_gram23_run0Rows.map Grid.ofRows
private theorem box30300_7_gram23_run0_eq : (box30300_7_gram22_left.bind (run row30300Orientation.signs 2 0x21949154)) = box30300_7_gram23_run0 := by decide +kernel

private theorem box30300_7_gram23_run : box30300_7_gram22_left.bind (run row30300Orientation.signs 2 0x21949154) = box30300_7_gram23_run0 :=
  box30300_7_gram23_run0_eq

private def box30300_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram23_run0 0 0 5 6 (84762265434220) false).map Grid.toRows)
private def box30300_7_gram23_left : Option (Grid 12) := box30300_7_gram23_leftRows.map Grid.ofRows
private theorem box30300_7_gram23_left_eq : splitChild? row30300Orientation.signs box30300_7_gram23_run0 0 0 5 6 (84762265434220) false = box30300_7_gram23_left := by decide +kernel

private def box30300_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram23_run0 0 0 5 6 (84762265434220) true).map Grid.toRows)
private def box30300_7_gram23_right : Option (Grid 12) := box30300_7_gram23_rightRows.map Grid.ofRows
private theorem box30300_7_gram23_right_eq : splitChild? row30300Orientation.signs box30300_7_gram23_run0 0 0 5 6 (84762265434220) true = box30300_7_gram23_right := by decide +kernel

private def box30300_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram23_left.bind (run row30300Orientation.signs 7 0xa36196513120a685216585646154))).map Grid.toRows)
private def box30300_7_gram24_run0 : Option (Grid 12) := box30300_7_gram24_run0Rows.map Grid.ofRows
private theorem box30300_7_gram24_run0_eq : (box30300_7_gram23_left.bind (run row30300Orientation.signs 7 0xa36196513120a685216585646154)) = box30300_7_gram24_run0 := by decide +kernel

private theorem box30300_7_gram24_run : box30300_7_gram23_left.bind (run row30300Orientation.signs 7 0xa36196513120a685216585646154) = box30300_7_gram24_run0 :=
  box30300_7_gram24_run0_eq

private def box30300_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram24_run0 0 0 4 5 (79145591760653) false).map Grid.toRows)
private def box30300_7_gram24_left : Option (Grid 12) := box30300_7_gram24_leftRows.map Grid.ofRows
private theorem box30300_7_gram24_left_eq : splitChild? row30300Orientation.signs box30300_7_gram24_run0 0 0 4 5 (79145591760653) false = box30300_7_gram24_left := by decide +kernel

private def box30300_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram24_run0 0 0 4 5 (79145591760653) true).map Grid.toRows)
private def box30300_7_gram24_right : Option (Grid 12) := box30300_7_gram24_rightRows.map Grid.ofRows
private theorem box30300_7_gram24_right_eq : splitChild? row30300Orientation.signs box30300_7_gram24_run0 0 0 4 5 (79145591760653) true = box30300_7_gram24_right := by decide +kernel

private def box30300_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram24_left.bind (run row30300Orientation.signs 32 0x53a8a3b7ba95b56353626352b361321053a8a3b7b3a73165ba73b163ba61b361a36153a8b198b3a7a195a36531658164a954a65481542154ba615361a941312053a8b1985386a68542658165216561949864856496549154))).map Grid.toRows)
private def box30300_7_gram25_run0 : Option (Grid 12) := box30300_7_gram25_run0Rows.map Grid.ofRows
private theorem box30300_7_gram25_run0_eq : (box30300_7_gram24_left.bind (run row30300Orientation.signs 32 0x53a8a3b7ba95b56353626352b361321053a8a3b7b3a73165ba73b163ba61b361a36153a8b198b3a7a195a36531658164a954a65481542154ba615361a941312053a8b1985386a68542658165216561949864856496549154)) = box30300_7_gram25_run0 := by decide +kernel

private def box30300_7_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram25_run0.bind (run row30300Orientation.signs 12 0x53a8a3b7ba95b56353626352b361321053a8a3b7b3a73165))).map Grid.toRows)
private def box30300_7_gram25_run32 : Option (Grid 12) := box30300_7_gram25_run32Rows.map Grid.ofRows
private theorem box30300_7_gram25_run32_eq : (box30300_7_gram25_run0.bind (run row30300Orientation.signs 12 0x53a8a3b7ba95b56353626352b361321053a8a3b7b3a73165)) = box30300_7_gram25_run32 := by decide +kernel

private theorem box30300_7_gram25_run : box30300_7_gram24_left.bind (run row30300Orientation.signs 44 0x53a8a3b7ba95b56353626352b361321053a8a3b7b3a73165ba73b163ba61b361a36153a8b198b3a7a195a36531658164a954a65481542154ba615361a941312053a8b1985386a68542658165216561949864856496549154) = box30300_7_gram25_run32 :=
  run_from_eq row30300Orientation.signs 32 12 0x53a8a3b7ba95b56353626352b361321053a8a3b7b3a73165ba73b163ba61b361a36153a8b198b3a7a195a36531658164a954a65481542154ba615361a941312053a8b1985386a68542658165216561949864856496549154 box30300_7_gram25_run0_eq (box30300_7_gram25_run32_eq)

def box30300_7_gram25 : Tree 12 := .close 44 0x53a8a3b7ba95b56353626352b361321053a8a3b7b3a73165ba73b163ba61b361a36153a8b198b3a7a195a36531658164a954a65481542154ba615361a941312053a8b1985386a68542658165216561949864856496549154
private theorem box30300_7_gram25_checked : box30300_7_gram25.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram24_left = true :=
  Tree.checkToFrom_close_eq box30300_7_gram25_run (by decide +kernel)

private def box30300_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram24_right.bind (run row30300Orientation.signs 23 0x5361321031655362ba61321053a8b198a1953165a954a361a941312053a85386a685216561948564965491548154))).map Grid.toRows)
private def box30300_7_gram26_run0 : Option (Grid 12) := box30300_7_gram26_run0Rows.map Grid.ofRows
private theorem box30300_7_gram26_run0_eq : (box30300_7_gram24_right.bind (run row30300Orientation.signs 23 0x5361321031655362ba61321053a8b198a1953165a954a361a941312053a85386a685216561948564965491548154)) = box30300_7_gram26_run0 := by decide +kernel

private theorem box30300_7_gram26_run : box30300_7_gram24_right.bind (run row30300Orientation.signs 23 0x5361321031655362ba61321053a8b198a1953165a954a361a941312053a85386a685216561948564965491548154) = box30300_7_gram26_run0 :=
  box30300_7_gram26_run0_eq

private def box30300_7_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram26_run0 0 0 5 6 (74159654773980) false).map Grid.toRows)
private def box30300_7_gram26_left : Option (Grid 12) := box30300_7_gram26_leftRows.map Grid.ofRows
private theorem box30300_7_gram26_left_eq : splitChild? row30300Orientation.signs box30300_7_gram26_run0 0 0 5 6 (74159654773980) false = box30300_7_gram26_left := by decide +kernel

private def box30300_7_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram26_run0 0 0 5 6 (74159654773980) true).map Grid.toRows)
private def box30300_7_gram26_right : Option (Grid 12) := box30300_7_gram26_rightRows.map Grid.ofRows
private theorem box30300_7_gram26_right_eq : splitChild? row30300Orientation.signs box30300_7_gram26_run0 0 0 5 6 (74159654773980) true = box30300_7_gram26_right := by decide +kernel

private def box30300_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram26_left.bind (run row30300Orientation.signs 21 0xb3a7a365ba735362ba61b361a36131203210b198b3a7b196a685a3658165316521656194986485649654))).map Grid.toRows)
private def box30300_7_gram27_run0 : Option (Grid 12) := box30300_7_gram27_run0Rows.map Grid.ofRows
private theorem box30300_7_gram27_run0_eq : (box30300_7_gram26_left.bind (run row30300Orientation.signs 21 0xb3a7a365ba735362ba61b361a36131203210b198b3a7b196a685a3658165316521656194986485649654)) = box30300_7_gram27_run0 := by decide +kernel

private theorem box30300_7_gram27_run : box30300_7_gram26_left.bind (run row30300Orientation.signs 21 0xb3a7a365ba735362ba61b361a36131203210b198b3a7b196a685a3658165316521656194986485649654) = box30300_7_gram27_run0 :=
  box30300_7_gram27_run0_eq

def box30300_7_gram27 : Tree 12 := .close 21 0xb3a7a365ba735362ba61b361a36131203210b198b3a7b196a685a3658165316521656194986485649654
private theorem box30300_7_gram27_checked : box30300_7_gram27.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram26_left = true :=
  Tree.checkToFrom_close_eq box30300_7_gram27_run (by decide +kernel)

private def box30300_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram26_right.bind (run row30300Orientation.signs 12 0x856353626352321053a86385316521656194856496545362))).map Grid.toRows)
private def box30300_7_gram28_run0 : Option (Grid 12) := box30300_7_gram28_run0Rows.map Grid.ofRows
private theorem box30300_7_gram28_run0_eq : (box30300_7_gram26_right.bind (run row30300Orientation.signs 12 0x856353626352321053a86385316521656194856496545362)) = box30300_7_gram28_run0 := by decide +kernel

private theorem box30300_7_gram28_run : box30300_7_gram26_right.bind (run row30300Orientation.signs 12 0x856353626352321053a86385316521656194856496545362) = box30300_7_gram28_run0 :=
  box30300_7_gram28_run0_eq

def box30300_7_gram28 : Tree 12 := .close 12 0x856353626352321053a86385316521656194856496545362
private theorem box30300_7_gram28_checked : box30300_7_gram28.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram26_right = true :=
  Tree.checkToFrom_close_eq box30300_7_gram28_run (by decide +kernel)

def box30300_7_gram26 : Tree 12 := .split 23 0x5361321031655362ba61321053a8b198a1953165a954a361a941312053a85386a685216561948564965491548154 5 6 (74159654773980) box30300_7_gram27 box30300_7_gram28
private theorem box30300_7_gram26_checked : box30300_7_gram26.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram24_right = true :=
  Tree.checkToFrom_split_eq box30300_7_gram26_run box30300_7_gram26_left_eq box30300_7_gram26_right_eq box30300_7_gram27_checked box30300_7_gram28_checked

def box30300_7_gram24 : Tree 12 := .split 7 0xa36196513120a685216585646154 4 5 (79145591760653) box30300_7_gram25 box30300_7_gram26
private theorem box30300_7_gram24_checked : box30300_7_gram24.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram23_left = true :=
  Tree.checkToFrom_split_eq box30300_7_gram24_run box30300_7_gram24_left_eq box30300_7_gram24_right_eq box30300_7_gram25_checked box30300_7_gram26_checked

private theorem box30300_7_gram29_run : box30300_7_gram23_right.bind (run row30300Orientation.signs 0 0x0) = box30300_7_gram23_right :=
  run_from_zero row30300Orientation.signs 0 box30300_7_gram23_right

private def box30300_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram23_right 0 0 4 5 (79145591760653) false).map Grid.toRows)
private def box30300_7_gram29_left : Option (Grid 12) := box30300_7_gram29_leftRows.map Grid.ofRows
private theorem box30300_7_gram29_left_eq : splitChild? row30300Orientation.signs box30300_7_gram23_right 0 0 4 5 (79145591760653) false = box30300_7_gram29_left := by decide +kernel

private def box30300_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram23_right 0 0 4 5 (79145591760653) true).map Grid.toRows)
private def box30300_7_gram29_right : Option (Grid 12) := box30300_7_gram29_rightRows.map Grid.ofRows
private theorem box30300_7_gram29_right_eq : splitChild? row30300Orientation.signs box30300_7_gram23_right 0 0 4 5 (79145591760653) true = box30300_7_gram29_right := by decide +kernel

private def box30300_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram29_left.bind (run row30300Orientation.signs 10 0xa361a195a954a9413120a6852165856491546154))).map Grid.toRows)
private def box30300_7_gram30_run0 : Option (Grid 12) := box30300_7_gram30_run0Rows.map Grid.ofRows
private theorem box30300_7_gram30_run0_eq : (box30300_7_gram29_left.bind (run row30300Orientation.signs 10 0xa361a195a954a9413120a6852165856491546154)) = box30300_7_gram30_run0 := by decide +kernel

private theorem box30300_7_gram30_run : box30300_7_gram29_left.bind (run row30300Orientation.signs 10 0xa361a195a954a9413120a6852165856491546154) = box30300_7_gram30_run0 :=
  box30300_7_gram30_run0_eq

private def box30300_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram30_run0 0 0 5 6 (95364876094460) false).map Grid.toRows)
private def box30300_7_gram30_left : Option (Grid 12) := box30300_7_gram30_leftRows.map Grid.ofRows
private theorem box30300_7_gram30_left_eq : splitChild? row30300Orientation.signs box30300_7_gram30_run0 0 0 5 6 (95364876094460) false = box30300_7_gram30_left := by decide +kernel

private def box30300_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram30_run0 0 0 5 6 (95364876094460) true).map Grid.toRows)
private def box30300_7_gram30_right : Option (Grid 12) := box30300_7_gram30_rightRows.map Grid.ofRows
private theorem box30300_7_gram30_right_eq : splitChild? row30300Orientation.signs box30300_7_gram30_run0 0 0 5 6 (95364876094460) true = box30300_7_gram30_right := by decide +kernel

private def box30300_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram30_left.bind (run row30300Orientation.signs 11 0x856353626352321053a831a6a68521658564a6546154))).map Grid.toRows)
private def box30300_7_gram31_run0 : Option (Grid 12) := box30300_7_gram31_run0Rows.map Grid.ofRows
private theorem box30300_7_gram31_run0_eq : (box30300_7_gram30_left.bind (run row30300Orientation.signs 11 0x856353626352321053a831a6a68521658564a6546154)) = box30300_7_gram31_run0 := by decide +kernel

private theorem box30300_7_gram31_run : box30300_7_gram30_left.bind (run row30300Orientation.signs 11 0x856353626352321053a831a6a68521658564a6546154) = box30300_7_gram31_run0 :=
  box30300_7_gram31_run0_eq

def box30300_7_gram31 : Tree 12 := .close 11 0x856353626352321053a831a6a68521658564a6546154
private theorem box30300_7_gram31_checked : box30300_7_gram31.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram30_left = true :=
  Tree.checkToFrom_close_eq box30300_7_gram31_run (by decide +kernel)

private def box30300_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram30_right.bind (run row30300Orientation.signs 17 0x635263a13120321032653165536263523120321053a831a6a68521658564a6546154))).map Grid.toRows)
private def box30300_7_gram32_run0 : Option (Grid 12) := box30300_7_gram32_run0Rows.map Grid.ofRows
private theorem box30300_7_gram32_run0_eq : (box30300_7_gram30_right.bind (run row30300Orientation.signs 17 0x635263a13120321032653165536263523120321053a831a6a68521658564a6546154)) = box30300_7_gram32_run0 := by decide +kernel

private theorem box30300_7_gram32_run : box30300_7_gram30_right.bind (run row30300Orientation.signs 17 0x635263a13120321032653165536263523120321053a831a6a68521658564a6546154) = box30300_7_gram32_run0 :=
  box30300_7_gram32_run0_eq

def box30300_7_gram32 : Tree 12 := .close 17 0x635263a13120321032653165536263523120321053a831a6a68521658564a6546154
private theorem box30300_7_gram32_checked : box30300_7_gram32.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram30_right = true :=
  Tree.checkToFrom_close_eq box30300_7_gram32_run (by decide +kernel)

def box30300_7_gram30 : Tree 12 := .split 10 0xa361a195a954a9413120a6852165856491546154 5 6 (95364876094460) box30300_7_gram31 box30300_7_gram32
private theorem box30300_7_gram30_checked : box30300_7_gram30.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram29_left = true :=
  Tree.checkToFrom_split_eq box30300_7_gram30_run box30300_7_gram30_left_eq box30300_7_gram30_right_eq box30300_7_gram31_checked box30300_7_gram32_checked

private def box30300_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram29_right.bind (run row30300Orientation.signs 11 0xa361a6b1a195b194a954a9413120b465216591546154))).map Grid.toRows)
private def box30300_7_gram33_run0 : Option (Grid 12) := box30300_7_gram33_run0Rows.map Grid.ofRows
private theorem box30300_7_gram33_run0_eq : (box30300_7_gram29_right.bind (run row30300Orientation.signs 11 0xa361a6b1a195b194a954a9413120b465216591546154)) = box30300_7_gram33_run0 := by decide +kernel

private theorem box30300_7_gram33_run : box30300_7_gram29_right.bind (run row30300Orientation.signs 11 0xa361a6b1a195b194a954a9413120b465216591546154) = box30300_7_gram33_run0 :=
  box30300_7_gram33_run0_eq

private def box30300_7_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram33_run0 0 0 5 6 (95364876094460) false).map Grid.toRows)
private def box30300_7_gram33_left : Option (Grid 12) := box30300_7_gram33_leftRows.map Grid.ofRows
private theorem box30300_7_gram33_left_eq : splitChild? row30300Orientation.signs box30300_7_gram33_run0 0 0 5 6 (95364876094460) false = box30300_7_gram33_left := by decide +kernel

private def box30300_7_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram33_run0 0 0 5 6 (95364876094460) true).map Grid.toRows)
private def box30300_7_gram33_right : Option (Grid 12) := box30300_7_gram33_rightRows.map Grid.ofRows
private theorem box30300_7_gram33_right_eq : splitChild? row30300Orientation.signs box30300_7_gram33_run0 0 0 5 6 (95364876094460) true = box30300_7_gram33_right := by decide +kernel

private def box30300_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram33_left.bind (run row30300Orientation.signs 16 0x658353626352321053a8a365316553623120321053a831a6a685216585646154))).map Grid.toRows)
private def box30300_7_gram34_run0 : Option (Grid 12) := box30300_7_gram34_run0Rows.map Grid.ofRows
private theorem box30300_7_gram34_run0_eq : (box30300_7_gram33_left.bind (run row30300Orientation.signs 16 0x658353626352321053a8a365316553623120321053a831a6a685216585646154)) = box30300_7_gram34_run0 := by decide +kernel

private theorem box30300_7_gram34_run : box30300_7_gram33_left.bind (run row30300Orientation.signs 16 0x658353626352321053a8a365316553623120321053a831a6a685216585646154) = box30300_7_gram34_run0 :=
  box30300_7_gram34_run0_eq

def box30300_7_gram34 : Tree 12 := .close 16 0x658353626352321053a8a365316553623120321053a831a6a685216585646154
private theorem box30300_7_gram34_checked : box30300_7_gram34.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram33_left = true :=
  Tree.checkToFrom_close_eq box30300_7_gram34_run (by decide +kernel)

private def box30300_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram33_right.bind (run row30300Orientation.signs 12 0x5320a36150213260312053a8a68521658564615460525061))).map Grid.toRows)
private def box30300_7_gram35_run0 : Option (Grid 12) := box30300_7_gram35_run0Rows.map Grid.ofRows
private theorem box30300_7_gram35_run0_eq : (box30300_7_gram33_right.bind (run row30300Orientation.signs 12 0x5320a36150213260312053a8a68521658564615460525061)) = box30300_7_gram35_run0 := by decide +kernel

private theorem box30300_7_gram35_run : box30300_7_gram33_right.bind (run row30300Orientation.signs 12 0x5320a36150213260312053a8a68521658564615460525061) = box30300_7_gram35_run0 :=
  box30300_7_gram35_run0_eq

private def box30300_7_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram35_run0 0 0 4 5 (84945490789440) false).map Grid.toRows)
private def box30300_7_gram35_left : Option (Grid 12) := box30300_7_gram35_leftRows.map Grid.ofRows
private theorem box30300_7_gram35_left_eq : splitChild? row30300Orientation.signs box30300_7_gram35_run0 0 0 4 5 (84945490789440) false = box30300_7_gram35_left := by decide +kernel

private def box30300_7_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram35_run0 0 0 4 5 (84945490789440) true).map Grid.toRows)
private def box30300_7_gram35_right : Option (Grid 12) := box30300_7_gram35_rightRows.map Grid.ofRows
private theorem box30300_7_gram35_right_eq : splitChild? row30300Orientation.signs box30300_7_gram35_run0 0 0 4 5 (84945490789440) true = box30300_7_gram35_right := by decide +kernel

private def box30300_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram35_left.bind (run row30300Orientation.signs 12 0x856353626352321053a831a6a195a68521658564a9546154))).map Grid.toRows)
private def box30300_7_gram36_run0 : Option (Grid 12) := box30300_7_gram36_run0Rows.map Grid.ofRows
private theorem box30300_7_gram36_run0_eq : (box30300_7_gram35_left.bind (run row30300Orientation.signs 12 0x856353626352321053a831a6a195a68521658564a9546154)) = box30300_7_gram36_run0 := by decide +kernel

private theorem box30300_7_gram36_run : box30300_7_gram35_left.bind (run row30300Orientation.signs 12 0x856353626352321053a831a6a195a68521658564a9546154) = box30300_7_gram36_run0 :=
  box30300_7_gram36_run0_eq

def box30300_7_gram36 : Tree 12 := .close 12 0x856353626352321053a831a6a195a68521658564a9546154
private theorem box30300_7_gram36_checked : box30300_7_gram36.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram35_left = true :=
  Tree.checkToFrom_close_eq box30300_7_gram36_run (by decide +kernel)

private def box30300_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram35_right.bind (run row30300Orientation.signs 32 0x9531312053a893b7b3a7938697b5b385ba65a3653265316575a474a3748385638753a653a3824382536263524352321075ba87b963a83165a2544392ba61a3619361536153203120321093b853a8b598a195a6858265426531652165b19498648564a954a654965491546154))).map Grid.toRows)
private def box30300_7_gram37_run0 : Option (Grid 12) := box30300_7_gram37_run0Rows.map Grid.ofRows
private theorem box30300_7_gram37_run0_eq : (box30300_7_gram35_right.bind (run row30300Orientation.signs 32 0x9531312053a893b7b3a7938697b5b385ba65a3653265316575a474a3748385638753a653a3824382536263524352321075ba87b963a83165a2544392ba61a3619361536153203120321093b853a8b598a195a6858265426531652165b19498648564a954a654965491546154)) = box30300_7_gram37_run0 := by decide +kernel

private def box30300_7_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram37_run0.bind (run row30300Orientation.signs 22 0x9531312053a893b7b3a7938697b5b385ba65a3653265316575a474a3748385638753a653a382438253626352))).map Grid.toRows)
private def box30300_7_gram37_run32 : Option (Grid 12) := box30300_7_gram37_run32Rows.map Grid.ofRows
private theorem box30300_7_gram37_run32_eq : (box30300_7_gram37_run0.bind (run row30300Orientation.signs 22 0x9531312053a893b7b3a7938697b5b385ba65a3653265316575a474a3748385638753a653a382438253626352)) = box30300_7_gram37_run32 := by decide +kernel

private theorem box30300_7_gram37_run : box30300_7_gram35_right.bind (run row30300Orientation.signs 54 0x9531312053a893b7b3a7938697b5b385ba65a3653265316575a474a3748385638753a653a3824382536263524352321075ba87b963a83165a2544392ba61a3619361536153203120321093b853a8b598a195a6858265426531652165b19498648564a954a654965491546154) = box30300_7_gram37_run32 :=
  run_from_eq row30300Orientation.signs 32 22 0x9531312053a893b7b3a7938697b5b385ba65a3653265316575a474a3748385638753a653a3824382536263524352321075ba87b963a83165a2544392ba61a3619361536153203120321093b853a8b598a195a6858265426531652165b19498648564a954a654965491546154 box30300_7_gram37_run0_eq (box30300_7_gram37_run32_eq)

def box30300_7_gram37 : Tree 12 := .close 54 0x9531312053a893b7b3a7938697b5b385ba65a3653265316575a474a3748385638753a653a3824382536263524352321075ba87b963a83165a2544392ba61a3619361536153203120321093b853a8b598a195a6858265426531652165b19498648564a954a654965491546154
private theorem box30300_7_gram37_checked : box30300_7_gram37.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram35_right = true :=
  Tree.checkToFrom_close_eq box30300_7_gram37_run (by decide +kernel)

def box30300_7_gram35 : Tree 12 := .split 12 0x5320a36150213260312053a8a68521658564615460525061 4 5 (84945490789440) box30300_7_gram36 box30300_7_gram37
private theorem box30300_7_gram35_checked : box30300_7_gram35.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram33_right = true :=
  Tree.checkToFrom_split_eq box30300_7_gram35_run box30300_7_gram35_left_eq box30300_7_gram35_right_eq box30300_7_gram36_checked box30300_7_gram37_checked

def box30300_7_gram33 : Tree 12 := .split 11 0xa361a6b1a195b194a954a9413120b465216591546154 5 6 (95364876094460) box30300_7_gram34 box30300_7_gram35
private theorem box30300_7_gram33_checked : box30300_7_gram33.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram29_right = true :=
  Tree.checkToFrom_split_eq box30300_7_gram33_run box30300_7_gram33_left_eq box30300_7_gram33_right_eq box30300_7_gram34_checked box30300_7_gram35_checked

def box30300_7_gram29 : Tree 12 := .split 0 0x0 4 5 (79145591760653) box30300_7_gram30 box30300_7_gram33
private theorem box30300_7_gram29_checked : box30300_7_gram29.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram23_right = true :=
  Tree.checkToFrom_split_eq box30300_7_gram29_run box30300_7_gram29_left_eq box30300_7_gram29_right_eq box30300_7_gram30_checked box30300_7_gram33_checked

def box30300_7_gram23 : Tree 12 := .split 2 0x21949154 5 6 (84762265434220) box30300_7_gram24 box30300_7_gram29
theorem box30300_7_gram23_checked : box30300_7_gram23.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram22_left = true :=
  Tree.checkToFrom_split_eq box30300_7_gram23_run box30300_7_gram23_left_eq box30300_7_gram23_right_eq box30300_7_gram24_checked box30300_7_gram29_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
