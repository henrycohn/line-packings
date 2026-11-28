module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box06.Bounds

/-! # Gram checks for row 30300 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30300_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram22_left.bind (run row30300Orientation.signs 2 0x21949154))).map Grid.toRows)
private def box30300_6_gram23_run0 : Option (Grid 12) := box30300_6_gram23_run0Rows.map Grid.ofRows
private theorem box30300_6_gram23_run0_eq : (box30300_6_gram22_left.bind (run row30300Orientation.signs 2 0x21949154)) = box30300_6_gram23_run0 := by decide +kernel

private theorem box30300_6_gram23_run : box30300_6_gram22_left.bind (run row30300Orientation.signs 2 0x21949154) = box30300_6_gram23_run0 :=
  box30300_6_gram23_run0_eq

private def box30300_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram23_run0 0 0 5 6 (84361777975328) false).map Grid.toRows)
private def box30300_6_gram23_left : Option (Grid 12) := box30300_6_gram23_leftRows.map Grid.ofRows
private theorem box30300_6_gram23_left_eq : splitChild? row30300Orientation.signs box30300_6_gram23_run0 0 0 5 6 (84361777975328) false = box30300_6_gram23_left := by decide +kernel

private def box30300_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram23_run0 0 0 5 6 (84361777975328) true).map Grid.toRows)
private def box30300_6_gram23_right : Option (Grid 12) := box30300_6_gram23_rightRows.map Grid.ofRows
private theorem box30300_6_gram23_right_eq : splitChild? row30300Orientation.signs box30300_6_gram23_run0 0 0 5 6 (84361777975328) true = box30300_6_gram23_right := by decide +kernel

private def box30300_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram23_left.bind (run row30300Orientation.signs 7 0xa36196513120a685216585646154))).map Grid.toRows)
private def box30300_6_gram24_run0 : Option (Grid 12) := box30300_6_gram24_run0Rows.map Grid.ofRows
private theorem box30300_6_gram24_run0_eq : (box30300_6_gram23_left.bind (run row30300Orientation.signs 7 0xa36196513120a685216585646154)) = box30300_6_gram24_run0 := by decide +kernel

private theorem box30300_6_gram24_run : box30300_6_gram23_left.bind (run row30300Orientation.signs 7 0xa36196513120a685216585646154) = box30300_6_gram24_run0 :=
  box30300_6_gram24_run0_eq

private def box30300_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram24_run0 0 0 4 5 (78285928836310) false).map Grid.toRows)
private def box30300_6_gram24_left : Option (Grid 12) := box30300_6_gram24_leftRows.map Grid.ofRows
private theorem box30300_6_gram24_left_eq : splitChild? row30300Orientation.signs box30300_6_gram24_run0 0 0 4 5 (78285928836310) false = box30300_6_gram24_left := by decide +kernel

private def box30300_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram24_run0 0 0 4 5 (78285928836310) true).map Grid.toRows)
private def box30300_6_gram24_right : Option (Grid 12) := box30300_6_gram24_rightRows.map Grid.ofRows
private theorem box30300_6_gram24_right_eq : splitChild? row30300Orientation.signs box30300_6_gram24_run0 0 0 4 5 (78285928836310) true = box30300_6_gram24_right := by decide +kernel

private def box30300_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram24_left.bind (run row30300Orientation.signs 32 0x935131ba93b853a8a3b7b3a793b6ba735362ba61b361a36193613210b198b3a7a195a3653165a954a6548154ba615361a941312053a8b19893865386a6852165619498648564965491548154))).map Grid.toRows)
private def box30300_6_gram25_run0 : Option (Grid 12) := box30300_6_gram25_run0Rows.map Grid.ofRows
private theorem box30300_6_gram25_run0_eq : (box30300_6_gram24_left.bind (run row30300Orientation.signs 32 0x935131ba93b853a8a3b7b3a793b6ba735362ba61b361a36193613210b198b3a7a195a3653165a954a6548154ba615361a941312053a8b19893865386a6852165619498648564965491548154)) = box30300_6_gram25_run0 := by decide +kernel

private def box30300_6_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram25_run0.bind (run row30300Orientation.signs 6 0x935131ba93b853a8a3b7b3a7))).map Grid.toRows)
private def box30300_6_gram25_run32 : Option (Grid 12) := box30300_6_gram25_run32Rows.map Grid.ofRows
private theorem box30300_6_gram25_run32_eq : (box30300_6_gram25_run0.bind (run row30300Orientation.signs 6 0x935131ba93b853a8a3b7b3a7)) = box30300_6_gram25_run32 := by decide +kernel

private theorem box30300_6_gram25_run : box30300_6_gram24_left.bind (run row30300Orientation.signs 38 0x935131ba93b853a8a3b7b3a793b6ba735362ba61b361a36193613210b198b3a7a195a3653165a954a6548154ba615361a941312053a8b19893865386a6852165619498648564965491548154) = box30300_6_gram25_run32 :=
  run_from_eq row30300Orientation.signs 32 6 0x935131ba93b853a8a3b7b3a793b6ba735362ba61b361a36193613210b198b3a7a195a3653165a954a6548154ba615361a941312053a8b19893865386a6852165619498648564965491548154 box30300_6_gram25_run0_eq (box30300_6_gram25_run32_eq)

def box30300_6_gram25 : Tree 12 := .close 38 0x935131ba93b853a8a3b7b3a793b6ba735362ba61b361a36193613210b198b3a7a195a3653165a954a6548154ba615361a941312053a8b19893865386a6852165619498648564965491548154
private theorem box30300_6_gram25_checked : box30300_6_gram25.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram24_left = true :=
  Tree.checkToFrom_close_eq box30300_6_gram25_run (by decide +kernel)

private def box30300_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram24_right.bind (run row30300Orientation.signs 32 0x965496b365a3a683a6535362a6b163b19361312032106398b198a3b7b3a73195a365216581946194986496b381b3ba73b163a6b1ba61b36193b853a8a3b7b3a793b6ba73b163ba61b361b3a7ba73b163b3a7a365ba735362b36193613210b3a73165ba73ba61b361a36153a8b198b3a7a195a3653165a954a6548154ba615361a94153203120321053a8b19831a69386a68581652165b19461949864856496549154))).map Grid.toRows)
private def box30300_6_gram26_run0 : Option (Grid 12) := box30300_6_gram26_run0Rows.map Grid.ofRows
private theorem box30300_6_gram26_run0_eq : (box30300_6_gram24_right.bind (run row30300Orientation.signs 32 0x965496b365a3a683a6535362a6b163b19361312032106398b198a3b7b3a73195a365216581946194986496b381b3ba73b163a6b1ba61b36193b853a8a3b7b3a793b6ba73b163ba61b361b3a7ba73b163b3a7a365ba735362b36193613210b3a73165ba73ba61b361a36153a8b198b3a7a195a3653165a954a6548154ba615361a94153203120321053a8b19831a69386a68581652165b19461949864856496549154)) = box30300_6_gram26_run0 := by decide +kernel

private def box30300_6_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram26_run0.bind (run row30300Orientation.signs 32 0x965496b365a3a683a6535362a6b163b19361312032106398b198a3b7b3a73195a365216581946194986496b381b3ba73b163a6b1ba61b36193b853a8a3b7b3a793b6ba73b163ba61b361b3a7ba73b163b3a7a365ba735362b36193613210b3a73165))).map Grid.toRows)
private def box30300_6_gram26_run32 : Option (Grid 12) := box30300_6_gram26_run32Rows.map Grid.ofRows
private theorem box30300_6_gram26_run32_eq : (box30300_6_gram26_run0.bind (run row30300Orientation.signs 32 0x965496b365a3a683a6535362a6b163b19361312032106398b198a3b7b3a73195a365216581946194986496b381b3ba73b163a6b1ba61b36193b853a8a3b7b3a793b6ba73b163ba61b361b3a7ba73b163b3a7a365ba735362b36193613210b3a73165)) = box30300_6_gram26_run32 := by decide +kernel

private def box30300_6_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram26_run32.bind (run row30300Orientation.signs 17 0x965496b365a3a683a6535362a6b163b19361312032106398b198a3b7b3a73195a365))).map Grid.toRows)
private def box30300_6_gram26_run64 : Option (Grid 12) := box30300_6_gram26_run64Rows.map Grid.ofRows
private theorem box30300_6_gram26_run64_eq : (box30300_6_gram26_run32.bind (run row30300Orientation.signs 17 0x965496b365a3a683a6535362a6b163b19361312032106398b198a3b7b3a73195a365)) = box30300_6_gram26_run64 := by decide +kernel

private theorem box30300_6_gram26_run : box30300_6_gram24_right.bind (run row30300Orientation.signs 81 0x965496b365a3a683a6535362a6b163b19361312032106398b198a3b7b3a73195a365216581946194986496b381b3ba73b163a6b1ba61b36193b853a8a3b7b3a793b6ba73b163ba61b361b3a7ba73b163b3a7a365ba735362b36193613210b3a73165ba73ba61b361a36153a8b198b3a7a195a3653165a954a6548154ba615361a94153203120321053a8b19831a69386a68581652165b19461949864856496549154) = box30300_6_gram26_run64 :=
  run_from_eq row30300Orientation.signs 32 49 0x965496b365a3a683a6535362a6b163b19361312032106398b198a3b7b3a73195a365216581946194986496b381b3ba73b163a6b1ba61b36193b853a8a3b7b3a793b6ba73b163ba61b361b3a7ba73b163b3a7a365ba735362b36193613210b3a73165ba73ba61b361a36153a8b198b3a7a195a3653165a954a6548154ba615361a94153203120321053a8b19831a69386a68581652165b19461949864856496549154 box30300_6_gram26_run0_eq (run_from_eq row30300Orientation.signs 32 17 0x965496b365a3a683a6535362a6b163b19361312032106398b198a3b7b3a73195a365216581946194986496b381b3ba73b163a6b1ba61b36193b853a8a3b7b3a793b6ba73b163ba61b361b3a7ba73b163b3a7a365ba735362b36193613210b3a73165 box30300_6_gram26_run32_eq (box30300_6_gram26_run64_eq))

def box30300_6_gram26 : Tree 12 := .close 81 0x965496b365a3a683a6535362a6b163b19361312032106398b198a3b7b3a73195a365216581946194986496b381b3ba73b163a6b1ba61b36193b853a8a3b7b3a793b6ba73b163ba61b361b3a7ba73b163b3a7a365ba735362b36193613210b3a73165ba73ba61b361a36153a8b198b3a7a195a3653165a954a6548154ba615361a94153203120321053a8b19831a69386a68581652165b19461949864856496549154
private theorem box30300_6_gram26_checked : box30300_6_gram26.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram24_right = true :=
  Tree.checkToFrom_close_eq box30300_6_gram26_run (by decide +kernel)

def box30300_6_gram24 : Tree 12 := .split 7 0xa36196513120a685216585646154 4 5 (78285928836310) box30300_6_gram25 box30300_6_gram26
private theorem box30300_6_gram24_checked : box30300_6_gram24.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram23_left = true :=
  Tree.checkToFrom_split_eq box30300_6_gram24_run box30300_6_gram24_left_eq box30300_6_gram24_right_eq box30300_6_gram25_checked box30300_6_gram26_checked

private theorem box30300_6_gram27_run : box30300_6_gram23_right.bind (run row30300Orientation.signs 0 0x0) = box30300_6_gram23_right :=
  run_from_zero row30300Orientation.signs 0 box30300_6_gram23_right

private def box30300_6_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram23_right 0 0 4 5 (78285928836310) false).map Grid.toRows)
private def box30300_6_gram27_left : Option (Grid 12) := box30300_6_gram27_leftRows.map Grid.ofRows
private theorem box30300_6_gram27_left_eq : splitChild? row30300Orientation.signs box30300_6_gram23_right 0 0 4 5 (78285928836310) false = box30300_6_gram27_left := by decide +kernel

private def box30300_6_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram23_right 0 0 4 5 (78285928836310) true).map Grid.toRows)
private def box30300_6_gram27_right : Option (Grid 12) := box30300_6_gram27_rightRows.map Grid.ofRows
private theorem box30300_6_gram27_right_eq : splitChild? row30300Orientation.signs box30300_6_gram23_right 0 0 4 5 (78285928836310) true = box30300_6_gram27_right := by decide +kernel

private def box30300_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram27_left.bind (run row30300Orientation.signs 14 0x321053a831a6a195a954a654a361a9413120a6852165856491546154))).map Grid.toRows)
private def box30300_6_gram28_run0 : Option (Grid 12) := box30300_6_gram28_run0Rows.map Grid.ofRows
private theorem box30300_6_gram28_run0_eq : (box30300_6_gram27_left.bind (run row30300Orientation.signs 14 0x321053a831a6a195a954a654a361a9413120a6852165856491546154)) = box30300_6_gram28_run0 := by decide +kernel

private theorem box30300_6_gram28_run : box30300_6_gram27_left.bind (run row30300Orientation.signs 14 0x321053a831a6a195a954a654a361a9413120a6852165856491546154) = box30300_6_gram28_run0 :=
  box30300_6_gram28_run0_eq

private def box30300_6_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram28_run0 0 0 5 6 (95078056290220) false).map Grid.toRows)
private def box30300_6_gram28_left : Option (Grid 12) := box30300_6_gram28_leftRows.map Grid.ofRows
private theorem box30300_6_gram28_left_eq : splitChild? row30300Orientation.signs box30300_6_gram28_run0 0 0 5 6 (95078056290220) false = box30300_6_gram28_left := by decide +kernel

private def box30300_6_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram28_run0 0 0 5 6 (95078056290220) true).map Grid.toRows)
private def box30300_6_gram28_right : Option (Grid 12) := box30300_6_gram28_rightRows.map Grid.ofRows
private theorem box30300_6_gram28_right_eq : splitChild? row30300Orientation.signs box30300_6_gram28_run0 0 0 5 6 (95078056290220) true = box30300_6_gram28_right := by decide +kernel

private def box30300_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram28_left.bind (run row30300Orientation.signs 12 0x82638253536263525361321053a831a6a685826521658564))).map Grid.toRows)
private def box30300_6_gram29_run0 : Option (Grid 12) := box30300_6_gram29_run0Rows.map Grid.ofRows
private theorem box30300_6_gram29_run0_eq : (box30300_6_gram28_left.bind (run row30300Orientation.signs 12 0x82638253536263525361321053a831a6a685826521658564)) = box30300_6_gram29_run0 := by decide +kernel

private theorem box30300_6_gram29_run : box30300_6_gram28_left.bind (run row30300Orientation.signs 12 0x82638253536263525361321053a831a6a685826521658564) = box30300_6_gram29_run0 :=
  box30300_6_gram29_run0_eq

def box30300_6_gram29 : Tree 12 := .close 12 0x82638253536263525361321053a831a6a685826521658564
private theorem box30300_6_gram29_checked : box30300_6_gram29.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram28_left = true :=
  Tree.checkToFrom_close_eq box30300_6_gram29_run (by decide +kernel)

private def box30300_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram28_right.bind (run row30300Orientation.signs 13 0xa65353626352a361321053a8a685316521658564a65461545362))).map Grid.toRows)
private def box30300_6_gram30_run0 : Option (Grid 12) := box30300_6_gram30_run0Rows.map Grid.ofRows
private theorem box30300_6_gram30_run0_eq : (box30300_6_gram28_right.bind (run row30300Orientation.signs 13 0xa65353626352a361321053a8a685316521658564a65461545362)) = box30300_6_gram30_run0 := by decide +kernel

private theorem box30300_6_gram30_run : box30300_6_gram28_right.bind (run row30300Orientation.signs 13 0xa65353626352a361321053a8a685316521658564a65461545362) = box30300_6_gram30_run0 :=
  box30300_6_gram30_run0_eq

def box30300_6_gram30 : Tree 12 := .close 13 0xa65353626352a361321053a8a685316521658564a65461545362
private theorem box30300_6_gram30_checked : box30300_6_gram30.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram28_right = true :=
  Tree.checkToFrom_close_eq box30300_6_gram30_run (by decide +kernel)

def box30300_6_gram28 : Tree 12 := .split 14 0x321053a831a6a195a954a654a361a9413120a6852165856491546154 5 6 (95078056290220) box30300_6_gram29 box30300_6_gram30
private theorem box30300_6_gram28_checked : box30300_6_gram28.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram27_left = true :=
  Tree.checkToFrom_split_eq box30300_6_gram28_run box30300_6_gram28_left_eq box30300_6_gram28_right_eq box30300_6_gram29_checked box30300_6_gram30_checked

private def box30300_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram27_right.bind (run row30300Orientation.signs 12 0xa361a6b1a195b194a954a9413120b4652165a65491546154))).map Grid.toRows)
private def box30300_6_gram31_run0 : Option (Grid 12) := box30300_6_gram31_run0Rows.map Grid.ofRows
private theorem box30300_6_gram31_run0_eq : (box30300_6_gram27_right.bind (run row30300Orientation.signs 12 0xa361a6b1a195b194a954a9413120b4652165a65491546154)) = box30300_6_gram31_run0 := by decide +kernel

private theorem box30300_6_gram31_run : box30300_6_gram27_right.bind (run row30300Orientation.signs 12 0xa361a6b1a195b194a954a9413120b4652165a65491546154) = box30300_6_gram31_run0 :=
  box30300_6_gram31_run0_eq

private def box30300_6_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram31_run0 0 0 5 6 (95078056290220) false).map Grid.toRows)
private def box30300_6_gram31_left : Option (Grid 12) := box30300_6_gram31_leftRows.map Grid.ofRows
private theorem box30300_6_gram31_left_eq : splitChild? row30300Orientation.signs box30300_6_gram31_run0 0 0 5 6 (95078056290220) false = box30300_6_gram31_left := by decide +kernel

private def box30300_6_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram31_run0 0 0 5 6 (95078056290220) true).map Grid.toRows)
private def box30300_6_gram31_right : Option (Grid 12) := box30300_6_gram31_rightRows.map Grid.ofRows
private theorem box30300_6_gram31_right_eq : splitChild? row30300Orientation.signs box30300_6_gram31_run0 0 0 5 6 (95078056290220) true = box30300_6_gram31_right := by decide +kernel

private def box30300_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram31_left.bind (run row30300Orientation.signs 23 0xa253a243438253624352321053a8a3654365a265316553623120321053a831a6a685826542652165619485649654))).map Grid.toRows)
private def box30300_6_gram32_run0 : Option (Grid 12) := box30300_6_gram32_run0Rows.map Grid.ofRows
private theorem box30300_6_gram32_run0_eq : (box30300_6_gram31_left.bind (run row30300Orientation.signs 23 0xa253a243438253624352321053a8a3654365a265316553623120321053a831a6a685826542652165619485649654)) = box30300_6_gram32_run0 := by decide +kernel

private theorem box30300_6_gram32_run : box30300_6_gram31_left.bind (run row30300Orientation.signs 23 0xa253a243438253624352321053a8a3654365a265316553623120321053a831a6a685826542652165619485649654) = box30300_6_gram32_run0 :=
  box30300_6_gram32_run0_eq

def box30300_6_gram32 : Tree 12 := .close 23 0xa253a243438253624352321053a8a3654365a265316553623120321053a831a6a685826542652165619485649654
private theorem box30300_6_gram32_checked : box30300_6_gram32.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram31_left = true :=
  Tree.checkToFrom_close_eq box30300_6_gram32_run (by decide +kernel)

private def box30300_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram31_right.bind (run row30300Orientation.signs 18 0x5362312032103165536232103165532053a8a36150213260a68521658564615460525061))).map Grid.toRows)
private def box30300_6_gram33_run0 : Option (Grid 12) := box30300_6_gram33_run0Rows.map Grid.ofRows
private theorem box30300_6_gram33_run0_eq : (box30300_6_gram31_right.bind (run row30300Orientation.signs 18 0x5362312032103165536232103165532053a8a36150213260a68521658564615460525061)) = box30300_6_gram33_run0 := by decide +kernel

private theorem box30300_6_gram33_run : box30300_6_gram31_right.bind (run row30300Orientation.signs 18 0x5362312032103165536232103165532053a8a36150213260a68521658564615460525061) = box30300_6_gram33_run0 :=
  box30300_6_gram33_run0_eq

private def box30300_6_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram33_run0 0 0 4 5 (84108110911343) false).map Grid.toRows)
private def box30300_6_gram33_left : Option (Grid 12) := box30300_6_gram33_leftRows.map Grid.ofRows
private theorem box30300_6_gram33_left_eq : splitChild? row30300Orientation.signs box30300_6_gram33_run0 0 0 4 5 (84108110911343) false = box30300_6_gram33_left := by decide +kernel

private def box30300_6_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram33_run0 0 0 4 5 (84108110911343) true).map Grid.toRows)
private def box30300_6_gram33_right : Option (Grid 12) := box30300_6_gram33_rightRows.map Grid.ofRows
private theorem box30300_6_gram33_right_eq : splitChild? row30300Orientation.signs box30300_6_gram33_run0 0 0 4 5 (84108110911343) true = box30300_6_gram33_right := by decide +kernel

private def box30300_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram33_left.bind (run row30300Orientation.signs 19 0x543243513120321053a832a831a6a195a685a28543658265426521658564a954a25491546154))).map Grid.toRows)
private def box30300_6_gram34_run0 : Option (Grid 12) := box30300_6_gram34_run0Rows.map Grid.ofRows
private theorem box30300_6_gram34_run0_eq : (box30300_6_gram33_left.bind (run row30300Orientation.signs 19 0x543243513120321053a832a831a6a195a685a28543658265426521658564a954a25491546154)) = box30300_6_gram34_run0 := by decide +kernel

private theorem box30300_6_gram34_run : box30300_6_gram33_left.bind (run row30300Orientation.signs 19 0x543243513120321053a832a831a6a195a685a28543658265426521658564a954a25491546154) = box30300_6_gram34_run0 :=
  box30300_6_gram34_run0_eq

def box30300_6_gram34 : Tree 12 := .close 19 0x543243513120321053a832a831a6a195a685a28543658265426521658564a954a25491546154
private theorem box30300_6_gram34_checked : box30300_6_gram34.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram33_left = true :=
  Tree.checkToFrom_close_eq box30300_6_gram34_run (by decide +kernel)

private def box30300_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram33_right.bind (run row30300Orientation.signs 9 0x658385636352321053a83165216585646154))).map Grid.toRows)
private def box30300_6_gram35_run0 : Option (Grid 12) := box30300_6_gram35_run0Rows.map Grid.ofRows
private theorem box30300_6_gram35_run0_eq : (box30300_6_gram33_right.bind (run row30300Orientation.signs 9 0x658385636352321053a83165216585646154)) = box30300_6_gram35_run0 := by decide +kernel

private theorem box30300_6_gram35_run : box30300_6_gram33_right.bind (run row30300Orientation.signs 9 0x658385636352321053a83165216585646154) = box30300_6_gram35_run0 :=
  box30300_6_gram35_run0_eq

def box30300_6_gram35 : Tree 12 := .close 9 0x658385636352321053a83165216585646154
private theorem box30300_6_gram35_checked : box30300_6_gram35.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram33_right = true :=
  Tree.checkToFrom_close_eq box30300_6_gram35_run (by decide +kernel)

def box30300_6_gram33 : Tree 12 := .split 18 0x5362312032103165536232103165532053a8a36150213260a68521658564615460525061 4 5 (84108110911343) box30300_6_gram34 box30300_6_gram35
private theorem box30300_6_gram33_checked : box30300_6_gram33.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram31_right = true :=
  Tree.checkToFrom_split_eq box30300_6_gram33_run box30300_6_gram33_left_eq box30300_6_gram33_right_eq box30300_6_gram34_checked box30300_6_gram35_checked

def box30300_6_gram31 : Tree 12 := .split 12 0xa361a6b1a195b194a954a9413120b4652165a65491546154 5 6 (95078056290220) box30300_6_gram32 box30300_6_gram33
private theorem box30300_6_gram31_checked : box30300_6_gram31.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram27_right = true :=
  Tree.checkToFrom_split_eq box30300_6_gram31_run box30300_6_gram31_left_eq box30300_6_gram31_right_eq box30300_6_gram32_checked box30300_6_gram33_checked

def box30300_6_gram27 : Tree 12 := .split 0 0x0 4 5 (78285928836310) box30300_6_gram28 box30300_6_gram31
private theorem box30300_6_gram27_checked : box30300_6_gram27.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram23_right = true :=
  Tree.checkToFrom_split_eq box30300_6_gram27_run box30300_6_gram27_left_eq box30300_6_gram27_right_eq box30300_6_gram28_checked box30300_6_gram31_checked

def box30300_6_gram23 : Tree 12 := .split 2 0x21949154 5 6 (84361777975328) box30300_6_gram24 box30300_6_gram27
theorem box30300_6_gram23_checked : box30300_6_gram23.checkToFrom row30300Orientation.signs (fun _ => false) box30300_6_gram22_left = true :=
  Tree.checkToFrom_split_eq box30300_6_gram23_run box30300_6_gram23_left_eq box30300_6_gram23_right_eq box30300_6_gram24_checked box30300_6_gram27_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
