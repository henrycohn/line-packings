module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box14.Bounds

/-! # Gram checks for row 30300 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30300_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram37_left.bind (run row30300Orientation.signs 2 0x21944265))).map Grid.toRows)
private def box30300_14_gram38_run0 : Option (Grid 12) := box30300_14_gram38_run0Rows.map Grid.ofRows
private theorem box30300_14_gram38_run0_eq : (box30300_14_gram37_left.bind (run row30300Orientation.signs 2 0x21944265)) = box30300_14_gram38_run0 := by decide +kernel

private theorem box30300_14_gram38_run : box30300_14_gram37_left.bind (run row30300Orientation.signs 2 0x21944265) = box30300_14_gram38_run0 :=
  box30300_14_gram38_run0_eq

private def box30300_14_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram38_run0 0 0 4 5 (81174206868831) false).map Grid.toRows)
private def box30300_14_gram38_left : Option (Grid 12) := box30300_14_gram38_leftRows.map Grid.ofRows
private theorem box30300_14_gram38_left_eq : splitChild? row30300Orientation.signs box30300_14_gram38_run0 0 0 4 5 (81174206868831) false = box30300_14_gram38_left := by decide +kernel

private def box30300_14_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram38_run0 0 0 4 5 (81174206868831) true).map Grid.toRows)
private def box30300_14_gram38_right : Option (Grid 12) := box30300_14_gram38_rightRows.map Grid.ofRows
private theorem box30300_14_gram38_right_eq : splitChild? row30300Orientation.signs box30300_14_gram38_run0 0 0 4 5 (81174206868831) true = box30300_14_gram38_right := by decide +kernel

private def box30300_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram38_left.bind (run row30300Orientation.signs 11 0x316553a8a361312093b85386a6852165856491546154))).map Grid.toRows)
private def box30300_14_gram39_run0 : Option (Grid 12) := box30300_14_gram39_run0Rows.map Grid.ofRows
private theorem box30300_14_gram39_run0_eq : (box30300_14_gram38_left.bind (run row30300Orientation.signs 11 0x316553a8a361312093b85386a6852165856491546154)) = box30300_14_gram39_run0 := by decide +kernel

private theorem box30300_14_gram39_run : box30300_14_gram38_left.bind (run row30300Orientation.signs 11 0x316553a8a361312093b85386a6852165856491546154) = box30300_14_gram39_run0 :=
  box30300_14_gram39_run0_eq

private def box30300_14_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram39_run0 0 0 5 6 (77685125712884) false).map Grid.toRows)
private def box30300_14_gram39_left : Option (Grid 12) := box30300_14_gram39_leftRows.map Grid.ofRows
private theorem box30300_14_gram39_left_eq : splitChild? row30300Orientation.signs box30300_14_gram39_run0 0 0 5 6 (77685125712884) false = box30300_14_gram39_left := by decide +kernel

private def box30300_14_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram39_run0 0 0 5 6 (77685125712884) true).map Grid.toRows)
private def box30300_14_gram39_right : Option (Grid 12) := box30300_14_gram39_rightRows.map Grid.ofRows
private theorem box30300_14_gram39_right_eq : splitChild? row30300Orientation.signs box30300_14_gram39_run0 0 0 5 6 (77685125712884) true = box30300_14_gram39_right := by decide +kernel

private def box30300_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram39_left.bind (run row30300Orientation.signs 32 0x6398b1983198b3a781964286a365826521656194986496b381b3b8938293ba735362ba6193613120321093b853a8b3986398b1983198a3b7b3a7a36521656194986496b381b3ba73b1635362ba619361321093b853a8b3983198a3b7b3a7a365ba73b1635362ba619361321093b8b3983198b3a7a365ba73b1635362ba619361321093b8b3983198b3a7ba73b163ba6193b8b398b3a7ba73b163ba6193b8b398b3a7ba73b163ba6193b8b398b3a7ba73b163ba6193b8b398b3a7b163ba6193b8b3a793b6a365b1635362ba6193613210b198b3a7a195a3653165a9548154ba61a9615361312053a8b198a685a365a16581652165619498648564a65496545361))).map Grid.toRows)
private def box30300_14_gram40_run0 : Option (Grid 12) := box30300_14_gram40_run0Rows.map Grid.ofRows
private theorem box30300_14_gram40_run0_eq : (box30300_14_gram39_left.bind (run row30300Orientation.signs 32 0x6398b1983198b3a781964286a365826521656194986496b381b3b8938293ba735362ba6193613120321093b853a8b3986398b1983198a3b7b3a7a36521656194986496b381b3ba73b1635362ba619361321093b853a8b3983198a3b7b3a7a365ba73b1635362ba619361321093b8b3983198b3a7a365ba73b1635362ba619361321093b8b3983198b3a7ba73b163ba6193b8b398b3a7ba73b163ba6193b8b398b3a7ba73b163ba6193b8b398b3a7ba73b163ba6193b8b398b3a7b163ba6193b8b3a793b6a365b1635362ba6193613210b198b3a7a195a3653165a9548154ba61a9615361312053a8b198a685a365a16581652165619498648564a65496545361)) = box30300_14_gram40_run0 := by decide +kernel

private def box30300_14_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram40_run0.bind (run row30300Orientation.signs 32 0x6398b1983198b3a781964286a365826521656194986496b381b3b8938293ba735362ba6193613120321093b853a8b3986398b1983198a3b7b3a7a36521656194986496b381b3ba73b1635362ba619361321093b853a8b3983198a3b7b3a7a365ba73b1635362ba619361321093b8b3983198b3a7a365ba73b1635362ba619361321093b8b3983198b3a7ba73b163ba6193b8b398b3a7ba73b163ba6193b8b398b3a7ba73b163ba6193b8b398b3a7ba73b163ba6193b8b398b3a7b163ba6193b8))).map Grid.toRows)
private def box30300_14_gram40_run32 : Option (Grid 12) := box30300_14_gram40_run32Rows.map Grid.ofRows
private theorem box30300_14_gram40_run32_eq : (box30300_14_gram40_run0.bind (run row30300Orientation.signs 32 0x6398b1983198b3a781964286a365826521656194986496b381b3b8938293ba735362ba6193613120321093b853a8b3986398b1983198a3b7b3a7a36521656194986496b381b3ba73b1635362ba619361321093b853a8b3983198a3b7b3a7a365ba73b1635362ba619361321093b8b3983198b3a7a365ba73b1635362ba619361321093b8b3983198b3a7ba73b163ba6193b8b398b3a7ba73b163ba6193b8b398b3a7ba73b163ba6193b8b398b3a7ba73b163ba6193b8b398b3a7b163ba6193b8)) = box30300_14_gram40_run32 := by decide +kernel

private def box30300_14_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram40_run32.bind (run row30300Orientation.signs 32 0x6398b1983198b3a781964286a365826521656194986496b381b3b8938293ba735362ba6193613120321093b853a8b3986398b1983198a3b7b3a7a36521656194986496b381b3ba73b1635362ba619361321093b853a8b3983198a3b7b3a7a365ba73b1635362ba619361321093b8b3983198b3a7a365ba73b1635362ba619361))).map Grid.toRows)
private def box30300_14_gram40_run64 : Option (Grid 12) := box30300_14_gram40_run64Rows.map Grid.ofRows
private theorem box30300_14_gram40_run64_eq : (box30300_14_gram40_run32.bind (run row30300Orientation.signs 32 0x6398b1983198b3a781964286a365826521656194986496b381b3b8938293ba735362ba6193613120321093b853a8b3986398b1983198a3b7b3a7a36521656194986496b381b3ba73b1635362ba619361321093b853a8b3983198a3b7b3a7a365ba73b1635362ba619361321093b8b3983198b3a7a365ba73b1635362ba619361)) = box30300_14_gram40_run64 := by decide +kernel

private def box30300_14_gram40_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram40_run64.bind (run row30300Orientation.signs 32 0x6398b1983198b3a781964286a365826521656194986496b381b3b8938293ba735362ba6193613120321093b853a8b3986398b1983198a3b7b3a7a36521656194))).map Grid.toRows)
private def box30300_14_gram40_run96 : Option (Grid 12) := box30300_14_gram40_run96Rows.map Grid.ofRows
private theorem box30300_14_gram40_run96_eq : (box30300_14_gram40_run64.bind (run row30300Orientation.signs 32 0x6398b1983198b3a781964286a365826521656194986496b381b3b8938293ba735362ba6193613120321093b853a8b3986398b1983198a3b7b3a7a36521656194)) = box30300_14_gram40_run96 := by decide +kernel

private theorem box30300_14_gram40_run : box30300_14_gram39_left.bind (run row30300Orientation.signs 128 0x6398b1983198b3a781964286a365826521656194986496b381b3b8938293ba735362ba6193613120321093b853a8b3986398b1983198a3b7b3a7a36521656194986496b381b3ba73b1635362ba619361321093b853a8b3983198a3b7b3a7a365ba73b1635362ba619361321093b8b3983198b3a7a365ba73b1635362ba619361321093b8b3983198b3a7ba73b163ba6193b8b398b3a7ba73b163ba6193b8b398b3a7ba73b163ba6193b8b398b3a7ba73b163ba6193b8b398b3a7b163ba6193b8b3a793b6a365b1635362ba6193613210b198b3a7a195a3653165a9548154ba61a9615361312053a8b198a685a365a16581652165619498648564a65496545361) = box30300_14_gram40_run96 :=
  run_from_eq row30300Orientation.signs 32 96 0x6398b1983198b3a781964286a365826521656194986496b381b3b8938293ba735362ba6193613120321093b853a8b3986398b1983198a3b7b3a7a36521656194986496b381b3ba73b1635362ba619361321093b853a8b3983198a3b7b3a7a365ba73b1635362ba619361321093b8b3983198b3a7a365ba73b1635362ba619361321093b8b3983198b3a7ba73b163ba6193b8b398b3a7ba73b163ba6193b8b398b3a7ba73b163ba6193b8b398b3a7ba73b163ba6193b8b398b3a7b163ba6193b8b3a793b6a365b1635362ba6193613210b198b3a7a195a3653165a9548154ba61a9615361312053a8b198a685a365a16581652165619498648564a65496545361 box30300_14_gram40_run0_eq (run_from_eq row30300Orientation.signs 32 64 0x6398b1983198b3a781964286a365826521656194986496b381b3b8938293ba735362ba6193613120321093b853a8b3986398b1983198a3b7b3a7a36521656194986496b381b3ba73b1635362ba619361321093b853a8b3983198a3b7b3a7a365ba73b1635362ba619361321093b8b3983198b3a7a365ba73b1635362ba619361321093b8b3983198b3a7ba73b163ba6193b8b398b3a7ba73b163ba6193b8b398b3a7ba73b163ba6193b8b398b3a7ba73b163ba6193b8b398b3a7b163ba6193b8 box30300_14_gram40_run32_eq (run_from_eq row30300Orientation.signs 32 32 0x6398b1983198b3a781964286a365826521656194986496b381b3b8938293ba735362ba6193613120321093b853a8b3986398b1983198a3b7b3a7a36521656194986496b381b3ba73b1635362ba619361321093b853a8b3983198a3b7b3a7a365ba73b1635362ba619361321093b8b3983198b3a7a365ba73b1635362ba619361 box30300_14_gram40_run64_eq (box30300_14_gram40_run96_eq)))

private def box30300_14_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram40_run96 0 0 4 5 (75934622407819) false).map Grid.toRows)
private def box30300_14_gram40_left : Option (Grid 12) := box30300_14_gram40_leftRows.map Grid.ofRows
private theorem box30300_14_gram40_left_eq : splitChild? row30300Orientation.signs box30300_14_gram40_run96 0 0 4 5 (75934622407819) false = box30300_14_gram40_left := by decide +kernel

private def box30300_14_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram40_run96 0 0 4 5 (75934622407819) true).map Grid.toRows)
private def box30300_14_gram40_right : Option (Grid 12) := box30300_14_gram40_rightRows.map Grid.ofRows
private theorem box30300_14_gram40_right_eq : splitChild? row30300Orientation.signs box30300_14_gram40_run96 0 0 4 5 (75934622407819) true = box30300_14_gram40_right := by decide +kernel

private def box30300_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram40_left.bind (run row30300Orientation.signs 6 0x91656194915496b393613120))).map Grid.toRows)
private def box30300_14_gram41_run0 : Option (Grid 12) := box30300_14_gram41_run0Rows.map Grid.ofRows
private theorem box30300_14_gram41_run0_eq : (box30300_14_gram40_left.bind (run row30300Orientation.signs 6 0x91656194915496b393613120)) = box30300_14_gram41_run0 := by decide +kernel

private theorem box30300_14_gram41_run : box30300_14_gram40_left.bind (run row30300Orientation.signs 6 0x91656194915496b393613120) = box30300_14_gram41_run0 :=
  box30300_14_gram41_run0_eq

def box30300_14_gram41 : Tree 12 := .close 6 0x91656194915496b393613120
private theorem box30300_14_gram41_checked : box30300_14_gram41.checkToFrom row30300Orientation.signs (fun _ => false) box30300_14_gram40_left = true :=
  Tree.checkToFrom_close_eq box30300_14_gram41_run (by decide +kernel)

private def box30300_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram40_right.bind (run row30300Orientation.signs 12 0x926565949654925496b392b3b293b263b361936131203210))).map Grid.toRows)
private def box30300_14_gram42_run0 : Option (Grid 12) := box30300_14_gram42_run0Rows.map Grid.ofRows
private theorem box30300_14_gram42_run0_eq : (box30300_14_gram40_right.bind (run row30300Orientation.signs 12 0x926565949654925496b392b3b293b263b361936131203210)) = box30300_14_gram42_run0 := by decide +kernel

private theorem box30300_14_gram42_run : box30300_14_gram40_right.bind (run row30300Orientation.signs 12 0x926565949654925496b392b3b293b263b361936131203210) = box30300_14_gram42_run0 :=
  box30300_14_gram42_run0_eq

def box30300_14_gram42 : Tree 12 := .close 12 0x926565949654925496b392b3b293b263b361936131203210
private theorem box30300_14_gram42_checked : box30300_14_gram42.checkToFrom row30300Orientation.signs (fun _ => false) box30300_14_gram40_right = true :=
  Tree.checkToFrom_close_eq box30300_14_gram42_run (by decide +kernel)

def box30300_14_gram40 : Tree 12 := .split 128 0x6398b1983198b3a781964286a365826521656194986496b381b3b8938293ba735362ba6193613120321093b853a8b3986398b1983198a3b7b3a7a36521656194986496b381b3ba73b1635362ba619361321093b853a8b3983198a3b7b3a7a365ba73b1635362ba619361321093b8b3983198b3a7a365ba73b1635362ba619361321093b8b3983198b3a7ba73b163ba6193b8b398b3a7ba73b163ba6193b8b398b3a7ba73b163ba6193b8b398b3a7ba73b163ba6193b8b398b3a7b163ba6193b8b3a793b6a365b1635362ba6193613210b198b3a7a195a3653165a9548154ba61a9615361312053a8b198a685a365a16581652165619498648564a65496545361 4 5 (75934622407819) box30300_14_gram41 box30300_14_gram42
private theorem box30300_14_gram40_checked : box30300_14_gram40.checkToFrom row30300Orientation.signs (fun _ => false) box30300_14_gram39_left = true :=
  Tree.checkToFrom_split_eq box30300_14_gram40_run box30300_14_gram40_left_eq box30300_14_gram40_right_eq box30300_14_gram41_checked box30300_14_gram42_checked

private def box30300_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram39_right.bind (run row30300Orientation.signs 5 0xa96153a88564a6549654))).map Grid.toRows)
private def box30300_14_gram43_run0 : Option (Grid 12) := box30300_14_gram43_run0Rows.map Grid.ofRows
private theorem box30300_14_gram43_run0_eq : (box30300_14_gram39_right.bind (run row30300Orientation.signs 5 0xa96153a88564a6549654)) = box30300_14_gram43_run0 := by decide +kernel

private theorem box30300_14_gram43_run : box30300_14_gram39_right.bind (run row30300Orientation.signs 5 0xa96153a88564a6549654) = box30300_14_gram43_run0 :=
  box30300_14_gram43_run0_eq

private def box30300_14_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram43_run0 0 0 4 5 (75934622407819) false).map Grid.toRows)
private def box30300_14_gram43_left : Option (Grid 12) := box30300_14_gram43_leftRows.map Grid.ofRows
private theorem box30300_14_gram43_left_eq : splitChild? row30300Orientation.signs box30300_14_gram43_run0 0 0 4 5 (75934622407819) false = box30300_14_gram43_left := by decide +kernel

private def box30300_14_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram43_run0 0 0 4 5 (75934622407819) true).map Grid.toRows)
private def box30300_14_gram43_right : Option (Grid 12) := box30300_14_gram43_rightRows.map Grid.ofRows
private theorem box30300_14_gram43_right_eq : splitChild? row30300Orientation.signs box30300_14_gram43_run0 0 0 4 5 (75934622407819) true = box30300_14_gram43_right := by decide +kernel

private def box30300_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram43_left.bind (run row30300Orientation.signs 29 0x321031b832a8b198a3b7b3a7a2658154ba61b361a3613120b19831a6b896b1968196a195a985a68582652165619498648564a954965491548154))).map Grid.toRows)
private def box30300_14_gram44_run0 : Option (Grid 12) := box30300_14_gram44_run0Rows.map Grid.ofRows
private theorem box30300_14_gram44_run0_eq : (box30300_14_gram43_left.bind (run row30300Orientation.signs 29 0x321031b832a8b198a3b7b3a7a2658154ba61b361a3613120b19831a6b896b1968196a195a985a68582652165619498648564a954965491548154)) = box30300_14_gram44_run0 := by decide +kernel

private theorem box30300_14_gram44_run : box30300_14_gram43_left.bind (run row30300Orientation.signs 29 0x321031b832a8b198a3b7b3a7a2658154ba61b361a3613120b19831a6b896b1968196a195a985a68582652165619498648564a954965491548154) = box30300_14_gram44_run0 :=
  box30300_14_gram44_run0_eq

def box30300_14_gram44 : Tree 12 := .close 29 0x321031b832a8b198a3b7b3a7a2658154ba61b361a3613120b19831a6b896b1968196a195a985a68582652165619498648564a954965491548154
private theorem box30300_14_gram44_checked : box30300_14_gram44.checkToFrom row30300Orientation.signs (fun _ => false) box30300_14_gram43_left = true :=
  Tree.checkToFrom_close_eq box30300_14_gram44_run (by decide +kernel)

private def box30300_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram43_right.bind (run row30300Orientation.signs 32 0x9832321093b831b8b3a79385a365925481545362ba61b36193613120321053a8b896b1968196a195a985a685826542653165216598648564a954a65496546154))).map Grid.toRows)
private def box30300_14_gram45_run0 : Option (Grid 12) := box30300_14_gram45_run0Rows.map Grid.ofRows
private theorem box30300_14_gram45_run0_eq : (box30300_14_gram43_right.bind (run row30300Orientation.signs 32 0x9832321093b831b8b3a79385a365925481545362ba61b36193613120321053a8b896b1968196a195a985a685826542653165216598648564a954a65496546154)) = box30300_14_gram45_run0 := by decide +kernel

private theorem box30300_14_gram45_run : box30300_14_gram43_right.bind (run row30300Orientation.signs 32 0x9832321093b831b8b3a79385a365925481545362ba61b36193613120321053a8b896b1968196a195a985a685826542653165216598648564a954a65496546154) = box30300_14_gram45_run0 :=
  box30300_14_gram45_run0_eq

def box30300_14_gram45 : Tree 12 := .close 32 0x9832321093b831b8b3a79385a365925481545362ba61b36193613120321053a8b896b1968196a195a985a685826542653165216598648564a954a65496546154
private theorem box30300_14_gram45_checked : box30300_14_gram45.checkToFrom row30300Orientation.signs (fun _ => false) box30300_14_gram43_right = true :=
  Tree.checkToFrom_close_eq box30300_14_gram45_run (by decide +kernel)

def box30300_14_gram43 : Tree 12 := .split 5 0xa96153a88564a6549654 4 5 (75934622407819) box30300_14_gram44 box30300_14_gram45
private theorem box30300_14_gram43_checked : box30300_14_gram43.checkToFrom row30300Orientation.signs (fun _ => false) box30300_14_gram39_right = true :=
  Tree.checkToFrom_split_eq box30300_14_gram43_run box30300_14_gram43_left_eq box30300_14_gram43_right_eq box30300_14_gram44_checked box30300_14_gram45_checked

def box30300_14_gram39 : Tree 12 := .split 11 0x316553a8a361312093b85386a6852165856491546154 5 6 (77685125712884) box30300_14_gram40 box30300_14_gram43
private theorem box30300_14_gram39_checked : box30300_14_gram39.checkToFrom row30300Orientation.signs (fun _ => false) box30300_14_gram38_left = true :=
  Tree.checkToFrom_split_eq box30300_14_gram39_run box30300_14_gram39_left_eq box30300_14_gram39_right_eq box30300_14_gram40_checked box30300_14_gram43_checked

private def box30300_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram38_right.bind (run row30300Orientation.signs 1 0xb594))).map Grid.toRows)
private def box30300_14_gram46_run0 : Option (Grid 12) := box30300_14_gram46_run0Rows.map Grid.ofRows
private theorem box30300_14_gram46_run0_eq : (box30300_14_gram38_right.bind (run row30300Orientation.signs 1 0xb594)) = box30300_14_gram46_run0 := by decide +kernel

private theorem box30300_14_gram46_run : box30300_14_gram38_right.bind (run row30300Orientation.signs 1 0xb594) = box30300_14_gram46_run0 :=
  box30300_14_gram46_run0_eq

private def box30300_14_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram46_run0 0 0 5 6 (77685125712884) false).map Grid.toRows)
private def box30300_14_gram46_left : Option (Grid 12) := box30300_14_gram46_leftRows.map Grid.ofRows
private theorem box30300_14_gram46_left_eq : splitChild? row30300Orientation.signs box30300_14_gram46_run0 0 0 5 6 (77685125712884) false = box30300_14_gram46_left := by decide +kernel

private def box30300_14_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram46_run0 0 0 5 6 (77685125712884) true).map Grid.toRows)
private def box30300_14_gram46_right : Option (Grid 12) := box30300_14_gram46_rightRows.map Grid.ofRows
private theorem box30300_14_gram46_right_eq : splitChild? row30300Orientation.signs box30300_14_gram46_run0 0 0 5 6 (77685125712884) true = box30300_14_gram46_right := by decide +kernel

private def box30300_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram46_left.bind (run row30300Orientation.signs 16 0x53a8a961a3615361312093b85386a6853165216553848564a654965461545362))).map Grid.toRows)
private def box30300_14_gram47_run0 : Option (Grid 12) := box30300_14_gram47_run0Rows.map Grid.ofRows
private theorem box30300_14_gram47_run0_eq : (box30300_14_gram46_left.bind (run row30300Orientation.signs 16 0x53a8a961a3615361312093b85386a6853165216553848564a654965461545362)) = box30300_14_gram47_run0 := by decide +kernel

private theorem box30300_14_gram47_run : box30300_14_gram46_left.bind (run row30300Orientation.signs 16 0x53a8a961a3615361312093b85386a6853165216553848564a654965461545362) = box30300_14_gram47_run0 :=
  box30300_14_gram47_run0_eq

private def box30300_14_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram47_run0 0 0 4 5 (86413791329843) false).map Grid.toRows)
private def box30300_14_gram47_left : Option (Grid 12) := box30300_14_gram47_leftRows.map Grid.ofRows
private theorem box30300_14_gram47_left_eq : splitChild? row30300Orientation.signs box30300_14_gram47_run0 0 0 4 5 (86413791329843) false = box30300_14_gram47_left := by decide +kernel

private def box30300_14_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram47_run0 0 0 4 5 (86413791329843) true).map Grid.toRows)
private def box30300_14_gram47_right : Option (Grid 12) := box30300_14_gram47_rightRows.map Grid.ofRows
private theorem box30300_14_gram47_right_eq : splitChild? row30300Orientation.signs box30300_14_gram47_run0 0 0 4 5 (86413791329843) true = box30300_14_gram47_right := by decide +kernel

private def box30300_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram47_left.bind (run row30300Orientation.signs 32 0x503150212130312031b853a832a8a3b7b3a7a265b1948154ba61b361a3613120b19831a6b896b496b196a195a985a685826581652165619498648564a95496549154))).map Grid.toRows)
private def box30300_14_gram48_run0 : Option (Grid 12) := box30300_14_gram48_run0Rows.map Grid.ofRows
private theorem box30300_14_gram48_run0_eq : (box30300_14_gram47_left.bind (run row30300Orientation.signs 32 0x503150212130312031b853a832a8a3b7b3a7a265b1948154ba61b361a3613120b19831a6b896b496b196a195a985a685826581652165619498648564a95496549154)) = box30300_14_gram48_run0 := by decide +kernel

private def box30300_14_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram48_run0.bind (run row30300Orientation.signs 1 0x5031))).map Grid.toRows)
private def box30300_14_gram48_run32 : Option (Grid 12) := box30300_14_gram48_run32Rows.map Grid.ofRows
private theorem box30300_14_gram48_run32_eq : (box30300_14_gram48_run0.bind (run row30300Orientation.signs 1 0x5031)) = box30300_14_gram48_run32 := by decide +kernel

private theorem box30300_14_gram48_run : box30300_14_gram47_left.bind (run row30300Orientation.signs 33 0x503150212130312031b853a832a8a3b7b3a7a265b1948154ba61b361a3613120b19831a6b896b496b196a195a985a685826581652165619498648564a95496549154) = box30300_14_gram48_run32 :=
  run_from_eq row30300Orientation.signs 32 1 0x503150212130312031b853a832a8a3b7b3a7a265b1948154ba61b361a3613120b19831a6b896b496b196a195a985a685826581652165619498648564a95496549154 box30300_14_gram48_run0_eq (box30300_14_gram48_run32_eq)

def box30300_14_gram48 : Tree 12 := .close 33 0x503150212130312031b853a832a8a3b7b3a7a265b1948154ba61b361a3613120b19831a6b896b496b196a195a985a685826581652165619498648564a95496549154
private theorem box30300_14_gram48_checked : box30300_14_gram48.checkToFrom row30300Orientation.signs (fun _ => false) box30300_14_gram47_left = true :=
  Tree.checkToFrom_close_eq box30300_14_gram48_run (by decide +kernel)

private def box30300_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram47_right.bind (run row30300Orientation.signs 32 0x953193b831b853a8a3b7b3a79385b1948154ba61b361a361936153613120b198b896b496b196a195a985a685816531652165619498648564a954a65496549154))).map Grid.toRows)
private def box30300_14_gram49_run0 : Option (Grid 12) := box30300_14_gram49_run0Rows.map Grid.ofRows
private theorem box30300_14_gram49_run0_eq : (box30300_14_gram47_right.bind (run row30300Orientation.signs 32 0x953193b831b853a8a3b7b3a79385b1948154ba61b361a361936153613120b198b896b496b196a195a985a685816531652165619498648564a954a65496549154)) = box30300_14_gram49_run0 := by decide +kernel

private theorem box30300_14_gram49_run : box30300_14_gram47_right.bind (run row30300Orientation.signs 32 0x953193b831b853a8a3b7b3a79385b1948154ba61b361a361936153613120b198b896b496b196a195a985a685816531652165619498648564a954a65496549154) = box30300_14_gram49_run0 :=
  box30300_14_gram49_run0_eq

def box30300_14_gram49 : Tree 12 := .close 32 0x953193b831b853a8a3b7b3a79385b1948154ba61b361a361936153613120b198b896b496b196a195a985a685816531652165619498648564a954a65496549154
private theorem box30300_14_gram49_checked : box30300_14_gram49.checkToFrom row30300Orientation.signs (fun _ => false) box30300_14_gram47_right = true :=
  Tree.checkToFrom_close_eq box30300_14_gram49_run (by decide +kernel)

def box30300_14_gram47 : Tree 12 := .split 16 0x53a8a961a3615361312093b85386a6853165216553848564a654965461545362 4 5 (86413791329843) box30300_14_gram48 box30300_14_gram49
private theorem box30300_14_gram47_checked : box30300_14_gram47.checkToFrom row30300Orientation.signs (fun _ => false) box30300_14_gram46_left = true :=
  Tree.checkToFrom_split_eq box30300_14_gram47_run box30300_14_gram47_left_eq box30300_14_gram47_right_eq box30300_14_gram48_checked box30300_14_gram49_checked

private def box30300_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram46_right.bind (run row30300Orientation.signs 17 0xa94253a85398a265a3619361312093b8a6854265b165216598648564a65496546154))).map Grid.toRows)
private def box30300_14_gram50_run0 : Option (Grid 12) := box30300_14_gram50_run0Rows.map Grid.ofRows
private theorem box30300_14_gram50_run0_eq : (box30300_14_gram46_right.bind (run row30300Orientation.signs 17 0xa94253a85398a265a3619361312093b8a6854265b165216598648564a65496546154)) = box30300_14_gram50_run0 := by decide +kernel

private theorem box30300_14_gram50_run : box30300_14_gram46_right.bind (run row30300Orientation.signs 17 0xa94253a85398a265a3619361312093b8a6854265b165216598648564a65496546154) = box30300_14_gram50_run0 :=
  box30300_14_gram50_run0_eq

private def box30300_14_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram50_run0 0 0 4 5 (86413791329843) false).map Grid.toRows)
private def box30300_14_gram50_left : Option (Grid 12) := box30300_14_gram50_leftRows.map Grid.ofRows
private theorem box30300_14_gram50_left_eq : splitChild? row30300Orientation.signs box30300_14_gram50_run0 0 0 4 5 (86413791329843) false = box30300_14_gram50_left := by decide +kernel

private def box30300_14_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_14_gram50_run0 0 0 4 5 (86413791329843) true).map Grid.toRows)
private def box30300_14_gram50_right : Option (Grid 12) := box30300_14_gram50_rightRows.map Grid.ofRows
private theorem box30300_14_gram50_right_eq : splitChild? row30300Orientation.signs box30300_14_gram50_run0 0 0 4 5 (86413791329843) true = box30300_14_gram50_right := by decide +kernel

private def box30300_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram50_left.bind (run row30300Orientation.signs 32 0x8563536263528532321053b831b863a8a3b7b3a7a365b19481545362ba61b3613120321053a8b59831a6b896b496b1968196a195a985a6858265216598648564a954965491546154))).map Grid.toRows)
private def box30300_14_gram51_run0 : Option (Grid 12) := box30300_14_gram51_run0Rows.map Grid.ofRows
private theorem box30300_14_gram51_run0_eq : (box30300_14_gram50_left.bind (run row30300Orientation.signs 32 0x8563536263528532321053b831b863a8a3b7b3a7a365b19481545362ba61b3613120321053a8b59831a6b896b496b1968196a195a985a6858265216598648564a954965491546154)) = box30300_14_gram51_run0 := by decide +kernel

private def box30300_14_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram51_run0.bind (run row30300Orientation.signs 4 0x8563536263528532))).map Grid.toRows)
private def box30300_14_gram51_run32 : Option (Grid 12) := box30300_14_gram51_run32Rows.map Grid.ofRows
private theorem box30300_14_gram51_run32_eq : (box30300_14_gram51_run0.bind (run row30300Orientation.signs 4 0x8563536263528532)) = box30300_14_gram51_run32 := by decide +kernel

private theorem box30300_14_gram51_run : box30300_14_gram50_left.bind (run row30300Orientation.signs 36 0x8563536263528532321053b831b863a8a3b7b3a7a365b19481545362ba61b3613120321053a8b59831a6b896b496b1968196a195a985a6858265216598648564a954965491546154) = box30300_14_gram51_run32 :=
  run_from_eq row30300Orientation.signs 32 4 0x8563536263528532321053b831b863a8a3b7b3a7a365b19481545362ba61b3613120321053a8b59831a6b896b496b1968196a195a985a6858265216598648564a954965491546154 box30300_14_gram51_run0_eq (box30300_14_gram51_run32_eq)

def box30300_14_gram51 : Tree 12 := .close 36 0x8563536263528532321053b831b863a8a3b7b3a7a365b19481545362ba61b3613120321053a8b59831a6b896b496b1968196a195a985a6858265216598648564a954965491546154
private theorem box30300_14_gram51_checked : box30300_14_gram51.checkToFrom row30300Orientation.signs (fun _ => false) box30300_14_gram50_left = true :=
  Tree.checkToFrom_close_eq box30300_14_gram51_run (by decide +kernel)

private def box30300_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram50_right.bind (run row30300Orientation.signs 32 0xa2535362321053a86398a3b73195b3855362321093b853a8b3986398a3b793b7b3a7b385a3653165938253629732ba61321063a89385a265316572a4b1949254a36193615361312053a8b598b496a195a985a6857465826542653165216598648564a954a6549654a25491546154))).map Grid.toRows)
private def box30300_14_gram52_run0 : Option (Grid 12) := box30300_14_gram52_run0Rows.map Grid.ofRows
private theorem box30300_14_gram52_run0_eq : (box30300_14_gram50_right.bind (run row30300Orientation.signs 32 0xa2535362321053a86398a3b73195b3855362321093b853a8b3986398a3b793b7b3a7b385a3653165938253629732ba61321063a89385a265316572a4b1949254a36193615361312053a8b598b496a195a985a6857465826542653165216598648564a954a6549654a25491546154)) = box30300_14_gram52_run0 := by decide +kernel

private def box30300_14_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_14_gram52_run0.bind (run row30300Orientation.signs 23 0xa2535362321053a86398a3b73195b3855362321093b853a8b3986398a3b793b7b3a7b385a3653165938253629732))).map Grid.toRows)
private def box30300_14_gram52_run32 : Option (Grid 12) := box30300_14_gram52_run32Rows.map Grid.ofRows
private theorem box30300_14_gram52_run32_eq : (box30300_14_gram52_run0.bind (run row30300Orientation.signs 23 0xa2535362321053a86398a3b73195b3855362321093b853a8b3986398a3b793b7b3a7b385a3653165938253629732)) = box30300_14_gram52_run32 := by decide +kernel

private theorem box30300_14_gram52_run : box30300_14_gram50_right.bind (run row30300Orientation.signs 55 0xa2535362321053a86398a3b73195b3855362321093b853a8b3986398a3b793b7b3a7b385a3653165938253629732ba61321063a89385a265316572a4b1949254a36193615361312053a8b598b496a195a985a6857465826542653165216598648564a954a6549654a25491546154) = box30300_14_gram52_run32 :=
  run_from_eq row30300Orientation.signs 32 23 0xa2535362321053a86398a3b73195b3855362321093b853a8b3986398a3b793b7b3a7b385a3653165938253629732ba61321063a89385a265316572a4b1949254a36193615361312053a8b598b496a195a985a6857465826542653165216598648564a954a6549654a25491546154 box30300_14_gram52_run0_eq (box30300_14_gram52_run32_eq)

def box30300_14_gram52 : Tree 12 := .close 55 0xa2535362321053a86398a3b73195b3855362321093b853a8b3986398a3b793b7b3a7b385a3653165938253629732ba61321063a89385a265316572a4b1949254a36193615361312053a8b598b496a195a985a6857465826542653165216598648564a954a6549654a25491546154
private theorem box30300_14_gram52_checked : box30300_14_gram52.checkToFrom row30300Orientation.signs (fun _ => false) box30300_14_gram50_right = true :=
  Tree.checkToFrom_close_eq box30300_14_gram52_run (by decide +kernel)

def box30300_14_gram50 : Tree 12 := .split 17 0xa94253a85398a265a3619361312093b8a6854265b165216598648564a65496546154 4 5 (86413791329843) box30300_14_gram51 box30300_14_gram52
private theorem box30300_14_gram50_checked : box30300_14_gram50.checkToFrom row30300Orientation.signs (fun _ => false) box30300_14_gram46_right = true :=
  Tree.checkToFrom_split_eq box30300_14_gram50_run box30300_14_gram50_left_eq box30300_14_gram50_right_eq box30300_14_gram51_checked box30300_14_gram52_checked

def box30300_14_gram46 : Tree 12 := .split 1 0xb594 5 6 (77685125712884) box30300_14_gram47 box30300_14_gram50
private theorem box30300_14_gram46_checked : box30300_14_gram46.checkToFrom row30300Orientation.signs (fun _ => false) box30300_14_gram38_right = true :=
  Tree.checkToFrom_split_eq box30300_14_gram46_run box30300_14_gram46_left_eq box30300_14_gram46_right_eq box30300_14_gram47_checked box30300_14_gram50_checked

def box30300_14_gram38 : Tree 12 := .split 2 0x21944265 4 5 (81174206868831) box30300_14_gram39 box30300_14_gram46
theorem box30300_14_gram38_checked : box30300_14_gram38.checkToFrom row30300Orientation.signs (fun _ => false) box30300_14_gram37_left = true :=
  Tree.checkToFrom_split_eq box30300_14_gram38_run box30300_14_gram38_left_eq box30300_14_gram38_right_eq box30300_14_gram39_checked box30300_14_gram46_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
