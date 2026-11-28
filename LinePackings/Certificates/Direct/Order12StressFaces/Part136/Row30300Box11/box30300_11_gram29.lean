module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box11.Bounds

/-! # Gram checks for row 30300 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30300_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram28_left.bind (run row30300Orientation.signs 1 0x9154))).map Grid.toRows)
private def box30300_11_gram29_run0 : Option (Grid 12) := box30300_11_gram29_run0Rows.map Grid.ofRows
private theorem box30300_11_gram29_run0_eq : (box30300_11_gram28_left.bind (run row30300Orientation.signs 1 0x9154)) = box30300_11_gram29_run0 := by decide +kernel

private theorem box30300_11_gram29_run : box30300_11_gram28_left.bind (run row30300Orientation.signs 1 0x9154) = box30300_11_gram29_run0 :=
  box30300_11_gram29_run0_eq

private def box30300_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram29_run0 0 0 5 6 (86329924782289) false).map Grid.toRows)
private def box30300_11_gram29_left : Option (Grid 12) := box30300_11_gram29_leftRows.map Grid.ofRows
private theorem box30300_11_gram29_left_eq : splitChild? row30300Orientation.signs box30300_11_gram29_run0 0 0 5 6 (86329924782289) false = box30300_11_gram29_left := by decide +kernel

private def box30300_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram29_run0 0 0 5 6 (86329924782289) true).map Grid.toRows)
private def box30300_11_gram29_right : Option (Grid 12) := box30300_11_gram29_rightRows.map Grid.ofRows
private theorem box30300_11_gram29_right_eq : splitChild? row30300Orientation.signs box30300_11_gram29_run0 0 0 5 6 (86329924782289) true = box30300_11_gram29_right := by decide +kernel

private def box30300_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram29_left.bind (run row30300Orientation.signs 1 0x2194))).map Grid.toRows)
private def box30300_11_gram30_run0 : Option (Grid 12) := box30300_11_gram30_run0Rows.map Grid.ofRows
private theorem box30300_11_gram30_run0_eq : (box30300_11_gram29_left.bind (run row30300Orientation.signs 1 0x2194)) = box30300_11_gram30_run0 := by decide +kernel

private theorem box30300_11_gram30_run : box30300_11_gram29_left.bind (run row30300Orientation.signs 1 0x2194) = box30300_11_gram30_run0 :=
  box30300_11_gram30_run0_eq

private def box30300_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram30_run0 0 0 4 5 (80684423724759) false).map Grid.toRows)
private def box30300_11_gram30_left : Option (Grid 12) := box30300_11_gram30_leftRows.map Grid.ofRows
private theorem box30300_11_gram30_left_eq : splitChild? row30300Orientation.signs box30300_11_gram30_run0 0 0 4 5 (80684423724759) false = box30300_11_gram30_left := by decide +kernel

private def box30300_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram30_run0 0 0 4 5 (80684423724759) true).map Grid.toRows)
private def box30300_11_gram30_right : Option (Grid 12) := box30300_11_gram30_rightRows.map Grid.ofRows
private theorem box30300_11_gram30_right_eq : splitChild? row30300Orientation.signs box30300_11_gram30_run0 0 0 4 5 (80684423724759) true = box30300_11_gram30_right := by decide +kernel

private def box30300_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram30_left.bind (run row30300Orientation.signs 11 0x321093b853a8a361312031a6a6852165856491546154))).map Grid.toRows)
private def box30300_11_gram31_run0 : Option (Grid 12) := box30300_11_gram31_run0Rows.map Grid.ofRows
private theorem box30300_11_gram31_run0_eq : (box30300_11_gram30_left.bind (run row30300Orientation.signs 11 0x321093b853a8a361312031a6a6852165856491546154)) = box30300_11_gram31_run0 := by decide +kernel

private theorem box30300_11_gram31_run : box30300_11_gram30_left.bind (run row30300Orientation.signs 11 0x321093b853a8a361312031a6a6852165856491546154) = box30300_11_gram31_run0 :=
  box30300_11_gram31_run0_eq

private def box30300_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram31_run0 0 0 5 6 (76190932386090) false).map Grid.toRows)
private def box30300_11_gram31_left : Option (Grid 12) := box30300_11_gram31_leftRows.map Grid.ofRows
private theorem box30300_11_gram31_left_eq : splitChild? row30300Orientation.signs box30300_11_gram31_run0 0 0 5 6 (76190932386090) false = box30300_11_gram31_left := by decide +kernel

private def box30300_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram31_run0 0 0 5 6 (76190932386090) true).map Grid.toRows)
private def box30300_11_gram31_right : Option (Grid 12) := box30300_11_gram31_rightRows.map Grid.ofRows
private theorem box30300_11_gram31_right_eq : splitChild? row30300Orientation.signs box30300_11_gram31_run0 0 0 5 6 (76190932386090) true = box30300_11_gram31_right := by decide +kernel

private def box30300_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram31_left.bind (run row30300Orientation.signs 23 0x65326351321053a8a3b7a3653165ba61b361312053a8b198a685a165816531652165619498648564a65496545361))).map Grid.toRows)
private def box30300_11_gram32_run0 : Option (Grid 12) := box30300_11_gram32_run0Rows.map Grid.ofRows
private theorem box30300_11_gram32_run0_eq : (box30300_11_gram31_left.bind (run row30300Orientation.signs 23 0x65326351321053a8a3b7a3653165ba61b361312053a8b198a685a165816531652165619498648564a65496545361)) = box30300_11_gram32_run0 := by decide +kernel

private theorem box30300_11_gram32_run : box30300_11_gram31_left.bind (run row30300Orientation.signs 23 0x65326351321053a8a3b7a3653165ba61b361312053a8b198a685a165816531652165619498648564a65496545361) = box30300_11_gram32_run0 :=
  box30300_11_gram32_run0_eq

def box30300_11_gram32 : Tree 12 := .close 23 0x65326351321053a8a3b7a3653165ba61b361312053a8b198a685a165816531652165619498648564a65496545361
private theorem box30300_11_gram32_checked : box30300_11_gram32.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram31_left = true :=
  Tree.checkToFrom_close_eq box30300_11_gram32_run (by decide +kernel)

private def box30300_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram31_right.bind (run row30300Orientation.signs 32 0xb286b893b29382939382321093b8b3a793b6a3653165ba7353626352ba61b36193613210b198b3a7a195a3653165a954925481545362ba61a9613120321053a8b198a68582654265816531652165619498648564a65496545362))).map Grid.toRows)
private def box30300_11_gram33_run0 : Option (Grid 12) := box30300_11_gram33_run0Rows.map Grid.ofRows
private theorem box30300_11_gram33_run0_eq : (box30300_11_gram31_right.bind (run row30300Orientation.signs 32 0xb286b893b29382939382321093b8b3a793b6a3653165ba7353626352ba61b36193613210b198b3a7a195a3653165a954925481545362ba61a9613120321053a8b198a68582654265816531652165619498648564a65496545362)) = box30300_11_gram33_run0 := by decide +kernel

private def box30300_11_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram33_run0.bind (run row30300Orientation.signs 13 0xb286b893b29382939382321093b8b3a793b6a3653165ba735362))).map Grid.toRows)
private def box30300_11_gram33_run32 : Option (Grid 12) := box30300_11_gram33_run32Rows.map Grid.ofRows
private theorem box30300_11_gram33_run32_eq : (box30300_11_gram33_run0.bind (run row30300Orientation.signs 13 0xb286b893b29382939382321093b8b3a793b6a3653165ba735362)) = box30300_11_gram33_run32 := by decide +kernel

private theorem box30300_11_gram33_run : box30300_11_gram31_right.bind (run row30300Orientation.signs 45 0xb286b893b29382939382321093b8b3a793b6a3653165ba7353626352ba61b36193613210b198b3a7a195a3653165a954925481545362ba61a9613120321053a8b198a68582654265816531652165619498648564a65496545362) = box30300_11_gram33_run32 :=
  run_from_eq row30300Orientation.signs 32 13 0xb286b893b29382939382321093b8b3a793b6a3653165ba7353626352ba61b36193613210b198b3a7a195a3653165a954925481545362ba61a9613120321053a8b198a68582654265816531652165619498648564a65496545362 box30300_11_gram33_run0_eq (box30300_11_gram33_run32_eq)

def box30300_11_gram33 : Tree 12 := .close 45 0xb286b893b29382939382321093b8b3a793b6a3653165ba7353626352ba61b36193613210b198b3a7a195a3653165a954925481545362ba61a9613120321053a8b198a68582654265816531652165619498648564a65496545362
private theorem box30300_11_gram33_checked : box30300_11_gram33.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram31_right = true :=
  Tree.checkToFrom_close_eq box30300_11_gram33_run (by decide +kernel)

def box30300_11_gram31 : Tree 12 := .split 11 0x321093b853a8a361312031a6a6852165856491546154 5 6 (76190932386090) box30300_11_gram32 box30300_11_gram33
private theorem box30300_11_gram31_checked : box30300_11_gram31.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram30_left = true :=
  Tree.checkToFrom_split_eq box30300_11_gram31_run box30300_11_gram31_left_eq box30300_11_gram31_right_eq box30300_11_gram32_checked box30300_11_gram33_checked

private def box30300_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram30_right.bind (run row30300Orientation.signs 16 0x532053a8a3615021312031a62165b1946194a65496549651a685856491546154))).map Grid.toRows)
private def box30300_11_gram34_run0 : Option (Grid 12) := box30300_11_gram34_run0Rows.map Grid.ofRows
private theorem box30300_11_gram34_run0_eq : (box30300_11_gram30_right.bind (run row30300Orientation.signs 16 0x532053a8a3615021312031a62165b1946194a65496549651a685856491546154)) = box30300_11_gram34_run0 := by decide +kernel

private theorem box30300_11_gram34_run : box30300_11_gram30_right.bind (run row30300Orientation.signs 16 0x532053a8a3615021312031a62165b1946194a65496549651a685856491546154) = box30300_11_gram34_run0 :=
  box30300_11_gram34_run0_eq

private def box30300_11_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram34_run0 0 0 5 6 (76190932386090) false).map Grid.toRows)
private def box30300_11_gram34_left : Option (Grid 12) := box30300_11_gram34_leftRows.map Grid.ofRows
private theorem box30300_11_gram34_left_eq : splitChild? row30300Orientation.signs box30300_11_gram34_run0 0 0 5 6 (76190932386090) false = box30300_11_gram34_left := by decide +kernel

private def box30300_11_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram34_run0 0 0 5 6 (76190932386090) true).map Grid.toRows)
private def box30300_11_gram34_right : Option (Grid 12) := box30300_11_gram34_rightRows.map Grid.ofRows
private theorem box30300_11_gram34_right_eq : splitChild? row30300Orientation.signs box30300_11_gram34_run0 0 0 5 6 (76190932386090) true = box30300_11_gram34_right := by decide +kernel

private def box30300_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram34_left.bind (run row30300Orientation.signs 32 0x312031b832a8b198a3b7b3a7b896816521656194986496b3b89382938193ba73ba61b36193b8a3b7b3a793b6a365ba73b1635362ba61b36193613210b3a7a195a985a365a2653165a95492548154ba61a9615361312053a8b19693865386a68582654265b165a1652165619498648564a6549654))).map Grid.toRows)
private def box30300_11_gram35_run0 : Option (Grid 12) := box30300_11_gram35_run0Rows.map Grid.ofRows
private theorem box30300_11_gram35_run0_eq : (box30300_11_gram34_left.bind (run row30300Orientation.signs 32 0x312031b832a8b198a3b7b3a7b896816521656194986496b3b89382938193ba73ba61b36193b8a3b7b3a793b6a365ba73b1635362ba61b36193613210b3a7a195a985a365a2653165a95492548154ba61a9615361312053a8b19693865386a68582654265b165a1652165619498648564a6549654)) = box30300_11_gram35_run0 := by decide +kernel

private def box30300_11_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram35_run0.bind (run row30300Orientation.signs 26 0x312031b832a8b198a3b7b3a7b896816521656194986496b3b89382938193ba73ba61b36193b8a3b7b3a793b6a365ba73b1635362))).map Grid.toRows)
private def box30300_11_gram35_run32 : Option (Grid 12) := box30300_11_gram35_run32Rows.map Grid.ofRows
private theorem box30300_11_gram35_run32_eq : (box30300_11_gram35_run0.bind (run row30300Orientation.signs 26 0x312031b832a8b198a3b7b3a7b896816521656194986496b3b89382938193ba73ba61b36193b8a3b7b3a793b6a365ba73b1635362)) = box30300_11_gram35_run32 := by decide +kernel

private theorem box30300_11_gram35_run : box30300_11_gram34_left.bind (run row30300Orientation.signs 58 0x312031b832a8b198a3b7b3a7b896816521656194986496b3b89382938193ba73ba61b36193b8a3b7b3a793b6a365ba73b1635362ba61b36193613210b3a7a195a985a365a2653165a95492548154ba61a9615361312053a8b19693865386a68582654265b165a1652165619498648564a6549654) = box30300_11_gram35_run32 :=
  run_from_eq row30300Orientation.signs 32 26 0x312031b832a8b198a3b7b3a7b896816521656194986496b3b89382938193ba73ba61b36193b8a3b7b3a793b6a365ba73b1635362ba61b36193613210b3a7a195a985a365a2653165a95492548154ba61a9615361312053a8b19693865386a68582654265b165a1652165619498648564a6549654 box30300_11_gram35_run0_eq (box30300_11_gram35_run32_eq)

def box30300_11_gram35 : Tree 12 := .close 58 0x312031b832a8b198a3b7b3a7b896816521656194986496b3b89382938193ba73ba61b36193b8a3b7b3a793b6a365ba73b1635362ba61b36193613210b3a7a195a985a365a2653165a95492548154ba61a9615361312053a8b19693865386a68582654265b165a1652165619498648564a6549654
private theorem box30300_11_gram35_checked : box30300_11_gram35.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram34_left = true :=
  Tree.checkToFrom_close_eq box30300_11_gram35_run (by decide +kernel)

private def box30300_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram34_right.bind (run row30300Orientation.signs 16 0x536232103165a961536153203120321053a8a6853165216561948564a6549654))).map Grid.toRows)
private def box30300_11_gram36_run0 : Option (Grid 12) := box30300_11_gram36_run0Rows.map Grid.ofRows
private theorem box30300_11_gram36_run0_eq : (box30300_11_gram34_right.bind (run row30300Orientation.signs 16 0x536232103165a961536153203120321053a8a6853165216561948564a6549654)) = box30300_11_gram36_run0 := by decide +kernel

private theorem box30300_11_gram36_run : box30300_11_gram34_right.bind (run row30300Orientation.signs 16 0x536232103165a961536153203120321053a8a6853165216561948564a6549654) = box30300_11_gram36_run0 :=
  box30300_11_gram36_run0_eq

private def box30300_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram36_run0 0 0 4 5 (86203269056725) false).map Grid.toRows)
private def box30300_11_gram36_left : Option (Grid 12) := box30300_11_gram36_leftRows.map Grid.ofRows
private theorem box30300_11_gram36_left_eq : splitChild? row30300Orientation.signs box30300_11_gram36_run0 0 0 4 5 (86203269056725) false = box30300_11_gram36_left := by decide +kernel

private def box30300_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram36_run0 0 0 4 5 (86203269056725) true).map Grid.toRows)
private def box30300_11_gram36_right : Option (Grid 12) := box30300_11_gram36_rightRows.map Grid.ofRows
private theorem box30300_11_gram36_right_eq : splitChild? row30300Orientation.signs box30300_11_gram36_run0 0 0 4 5 (86203269056725) true = box30300_11_gram36_right := by decide +kernel

private def box30300_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram36_left.bind (run row30300Orientation.signs 21 0x8463438263524352321053a831a6a195a985a68563854365826542652165619498648564a95496549154))).map Grid.toRows)
private def box30300_11_gram37_run0 : Option (Grid 12) := box30300_11_gram37_run0Rows.map Grid.ofRows
private theorem box30300_11_gram37_run0_eq : (box30300_11_gram36_left.bind (run row30300Orientation.signs 21 0x8463438263524352321053a831a6a195a985a68563854365826542652165619498648564a95496549154)) = box30300_11_gram37_run0 := by decide +kernel

private theorem box30300_11_gram37_run : box30300_11_gram36_left.bind (run row30300Orientation.signs 21 0x8463438263524352321053a831a6a195a985a68563854365826542652165619498648564a95496549154) = box30300_11_gram37_run0 :=
  box30300_11_gram37_run0_eq

def box30300_11_gram37 : Tree 12 := .close 21 0x8463438263524352321053a831a6a195a985a68563854365826542652165619498648564a95496549154
private theorem box30300_11_gram37_checked : box30300_11_gram37.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram36_left = true :=
  Tree.checkToFrom_close_eq box30300_11_gram37_run (by decide +kernel)

private def box30300_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram36_right.bind (run row30300Orientation.signs 11 0x658353626352321053a8638531652165619485649654))).map Grid.toRows)
private def box30300_11_gram38_run0 : Option (Grid 12) := box30300_11_gram38_run0Rows.map Grid.ofRows
private theorem box30300_11_gram38_run0_eq : (box30300_11_gram36_right.bind (run row30300Orientation.signs 11 0x658353626352321053a8638531652165619485649654)) = box30300_11_gram38_run0 := by decide +kernel

private theorem box30300_11_gram38_run : box30300_11_gram36_right.bind (run row30300Orientation.signs 11 0x658353626352321053a8638531652165619485649654) = box30300_11_gram38_run0 :=
  box30300_11_gram38_run0_eq

def box30300_11_gram38 : Tree 12 := .close 11 0x658353626352321053a8638531652165619485649654
private theorem box30300_11_gram38_checked : box30300_11_gram38.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram36_right = true :=
  Tree.checkToFrom_close_eq box30300_11_gram38_run (by decide +kernel)

def box30300_11_gram36 : Tree 12 := .split 16 0x536232103165a961536153203120321053a8a6853165216561948564a6549654 4 5 (86203269056725) box30300_11_gram37 box30300_11_gram38
private theorem box30300_11_gram36_checked : box30300_11_gram36.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram34_right = true :=
  Tree.checkToFrom_split_eq box30300_11_gram36_run box30300_11_gram36_left_eq box30300_11_gram36_right_eq box30300_11_gram37_checked box30300_11_gram38_checked

def box30300_11_gram34 : Tree 12 := .split 16 0x532053a8a3615021312031a62165b1946194a65496549651a685856491546154 5 6 (76190932386090) box30300_11_gram35 box30300_11_gram36
private theorem box30300_11_gram34_checked : box30300_11_gram34.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram30_right = true :=
  Tree.checkToFrom_split_eq box30300_11_gram34_run box30300_11_gram34_left_eq box30300_11_gram34_right_eq box30300_11_gram35_checked box30300_11_gram36_checked

def box30300_11_gram30 : Tree 12 := .split 1 0x2194 4 5 (80684423724759) box30300_11_gram31 box30300_11_gram34
private theorem box30300_11_gram30_checked : box30300_11_gram30.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram29_left = true :=
  Tree.checkToFrom_split_eq box30300_11_gram30_run box30300_11_gram30_left_eq box30300_11_gram30_right_eq box30300_11_gram31_checked box30300_11_gram34_checked

private theorem box30300_11_gram39_run : box30300_11_gram29_right.bind (run row30300Orientation.signs 0 0x0) = box30300_11_gram29_right :=
  run_from_zero row30300Orientation.signs 0 box30300_11_gram29_right

private def box30300_11_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram29_right 0 0 4 5 (80684423724759) false).map Grid.toRows)
private def box30300_11_gram39_left : Option (Grid 12) := box30300_11_gram39_leftRows.map Grid.ofRows
private theorem box30300_11_gram39_left_eq : splitChild? row30300Orientation.signs box30300_11_gram29_right 0 0 4 5 (80684423724759) false = box30300_11_gram39_left := by decide +kernel

private def box30300_11_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram29_right 0 0 4 5 (80684423724759) true).map Grid.toRows)
private def box30300_11_gram39_right : Option (Grid 12) := box30300_11_gram39_rightRows.map Grid.ofRows
private theorem box30300_11_gram39_right_eq : splitChild? row30300Orientation.signs box30300_11_gram29_right 0 0 4 5 (80684423724759) true = box30300_11_gram39_right := by decide +kernel

private def box30300_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram39_left.bind (run row30300Orientation.signs 1 0x2194))).map Grid.toRows)
private def box30300_11_gram40_run0 : Option (Grid 12) := box30300_11_gram40_run0Rows.map Grid.ofRows
private theorem box30300_11_gram40_run0_eq : (box30300_11_gram39_left.bind (run row30300Orientation.signs 1 0x2194)) = box30300_11_gram40_run0 := by decide +kernel

private theorem box30300_11_gram40_run : box30300_11_gram39_left.bind (run row30300Orientation.signs 1 0x2194) = box30300_11_gram40_run0 :=
  box30300_11_gram40_run0_eq

private def box30300_11_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram40_run0 0 0 5 6 (96468917178487) false).map Grid.toRows)
private def box30300_11_gram40_left : Option (Grid 12) := box30300_11_gram40_leftRows.map Grid.ofRows
private theorem box30300_11_gram40_left_eq : splitChild? row30300Orientation.signs box30300_11_gram40_run0 0 0 5 6 (96468917178487) false = box30300_11_gram40_left := by decide +kernel

private def box30300_11_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram40_run0 0 0 5 6 (96468917178487) true).map Grid.toRows)
private def box30300_11_gram40_right : Option (Grid 12) := box30300_11_gram40_rightRows.map Grid.ofRows
private theorem box30300_11_gram40_right_eq : splitChild? row30300Orientation.signs box30300_11_gram40_run0 0 0 5 6 (96468917178487) true = box30300_11_gram40_right := by decide +kernel

private def box30300_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram40_left.bind (run row30300Orientation.signs 18 0x658353626352321053863165635232103165536153a8a361312031a6a685216585646154))).map Grid.toRows)
private def box30300_11_gram41_run0 : Option (Grid 12) := box30300_11_gram41_run0Rows.map Grid.ofRows
private theorem box30300_11_gram41_run0_eq : (box30300_11_gram40_left.bind (run row30300Orientation.signs 18 0x658353626352321053863165635232103165536153a8a361312031a6a685216585646154)) = box30300_11_gram41_run0 := by decide +kernel

private theorem box30300_11_gram41_run : box30300_11_gram40_left.bind (run row30300Orientation.signs 18 0x658353626352321053863165635232103165536153a8a361312031a6a685216585646154) = box30300_11_gram41_run0 :=
  box30300_11_gram41_run0_eq

def box30300_11_gram41 : Tree 12 := .close 18 0x658353626352321053863165635232103165536153a8a361312031a6a685216585646154
private theorem box30300_11_gram41_checked : box30300_11_gram41.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram40_left = true :=
  Tree.checkToFrom_close_eq box30300_11_gram41_run (by decide +kernel)

private def box30300_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram40_right.bind (run row30300Orientation.signs 21 0x536232103165536232103165a94253a85398a265a3619361312093b8a685426521659864856496546154))).map Grid.toRows)
private def box30300_11_gram42_run0 : Option (Grid 12) := box30300_11_gram42_run0Rows.map Grid.ofRows
private theorem box30300_11_gram42_run0_eq : (box30300_11_gram40_right.bind (run row30300Orientation.signs 21 0x536232103165536232103165a94253a85398a265a3619361312093b8a685426521659864856496546154)) = box30300_11_gram42_run0 := by decide +kernel

private theorem box30300_11_gram42_run : box30300_11_gram40_right.bind (run row30300Orientation.signs 21 0x536232103165536232103165a94253a85398a265a3619361312093b8a685426521659864856496546154) = box30300_11_gram42_run0 :=
  box30300_11_gram42_run0_eq

private def box30300_11_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram42_run0 0 0 4 5 (75165578392793) false).map Grid.toRows)
private def box30300_11_gram42_left : Option (Grid 12) := box30300_11_gram42_leftRows.map Grid.ofRows
private theorem box30300_11_gram42_left_eq : splitChild? row30300Orientation.signs box30300_11_gram42_run0 0 0 4 5 (75165578392793) false = box30300_11_gram42_left := by decide +kernel

private def box30300_11_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram42_run0 0 0 4 5 (75165578392793) true).map Grid.toRows)
private def box30300_11_gram42_right : Option (Grid 12) := box30300_11_gram42_rightRows.map Grid.ofRows
private theorem box30300_11_gram42_right_eq : splitChild? row30300Orientation.signs box30300_11_gram42_run0 0 0 4 5 (75165578392793) true = box30300_11_gram42_right := by decide +kernel

private def box30300_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram42_left.bind (run row30300Orientation.signs 19 0x8463438263524352321063a853a831a6a195a685a36543658265426521658564a954a6546154))).map Grid.toRows)
private def box30300_11_gram43_run0 : Option (Grid 12) := box30300_11_gram43_run0Rows.map Grid.ofRows
private theorem box30300_11_gram43_run0_eq : (box30300_11_gram42_left.bind (run row30300Orientation.signs 19 0x8463438263524352321063a853a831a6a195a685a36543658265426521658564a954a6546154)) = box30300_11_gram43_run0 := by decide +kernel

private theorem box30300_11_gram43_run : box30300_11_gram42_left.bind (run row30300Orientation.signs 19 0x8463438263524352321063a853a831a6a195a685a36543658265426521658564a954a6546154) = box30300_11_gram43_run0 :=
  box30300_11_gram43_run0_eq

def box30300_11_gram43 : Tree 12 := .close 19 0x8463438263524352321063a853a831a6a195a685a36543658265426521658564a954a6546154
private theorem box30300_11_gram43_checked : box30300_11_gram43.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram42_left = true :=
  Tree.checkToFrom_close_eq box30300_11_gram43_run (by decide +kernel)

private def box30300_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram42_right.bind (run row30300Orientation.signs 22 0xa432321043866385a2653165438253626352321063a853a8a685a365436582654265316521658564a6546154))).map Grid.toRows)
private def box30300_11_gram44_run0 : Option (Grid 12) := box30300_11_gram44_run0Rows.map Grid.ofRows
private theorem box30300_11_gram44_run0_eq : (box30300_11_gram42_right.bind (run row30300Orientation.signs 22 0xa432321043866385a2653165438253626352321063a853a8a685a365436582654265316521658564a6546154)) = box30300_11_gram44_run0 := by decide +kernel

private theorem box30300_11_gram44_run : box30300_11_gram42_right.bind (run row30300Orientation.signs 22 0xa432321043866385a2653165438253626352321063a853a8a685a365436582654265316521658564a6546154) = box30300_11_gram44_run0 :=
  box30300_11_gram44_run0_eq

def box30300_11_gram44 : Tree 12 := .close 22 0xa432321043866385a2653165438253626352321063a853a8a685a365436582654265316521658564a6546154
private theorem box30300_11_gram44_checked : box30300_11_gram44.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram42_right = true :=
  Tree.checkToFrom_close_eq box30300_11_gram44_run (by decide +kernel)

def box30300_11_gram42 : Tree 12 := .split 21 0x536232103165536232103165a94253a85398a265a3619361312093b8a685426521659864856496546154 4 5 (75165578392793) box30300_11_gram43 box30300_11_gram44
private theorem box30300_11_gram42_checked : box30300_11_gram42.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram40_right = true :=
  Tree.checkToFrom_split_eq box30300_11_gram42_run box30300_11_gram42_left_eq box30300_11_gram42_right_eq box30300_11_gram43_checked box30300_11_gram44_checked

def box30300_11_gram40 : Tree 12 := .split 1 0x2194 5 6 (96468917178487) box30300_11_gram41 box30300_11_gram42
private theorem box30300_11_gram40_checked : box30300_11_gram40.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram39_left = true :=
  Tree.checkToFrom_split_eq box30300_11_gram40_run box30300_11_gram40_left_eq box30300_11_gram40_right_eq box30300_11_gram41_checked box30300_11_gram42_checked

private def box30300_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram39_right.bind (run row30300Orientation.signs 3 0x2194a6549154))).map Grid.toRows)
private def box30300_11_gram45_run0 : Option (Grid 12) := box30300_11_gram45_run0Rows.map Grid.ofRows
private theorem box30300_11_gram45_run0_eq : (box30300_11_gram39_right.bind (run row30300Orientation.signs 3 0x2194a6549154)) = box30300_11_gram45_run0 := by decide +kernel

private theorem box30300_11_gram45_run : box30300_11_gram39_right.bind (run row30300Orientation.signs 3 0x2194a6549154) = box30300_11_gram45_run0 :=
  box30300_11_gram45_run0_eq

private def box30300_11_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram45_run0 0 0 5 6 (96468917178487) false).map Grid.toRows)
private def box30300_11_gram45_left : Option (Grid 12) := box30300_11_gram45_leftRows.map Grid.ofRows
private theorem box30300_11_gram45_left_eq : splitChild? row30300Orientation.signs box30300_11_gram45_run0 0 0 5 6 (96468917178487) false = box30300_11_gram45_left := by decide +kernel

private def box30300_11_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram45_run0 0 0 5 6 (96468917178487) true).map Grid.toRows)
private def box30300_11_gram45_right : Option (Grid 12) := box30300_11_gram45_rightRows.map Grid.ofRows
private theorem box30300_11_gram45_right_eq : splitChild? row30300Orientation.signs box30300_11_gram45_run0 0 0 5 6 (96468917178487) true = box30300_11_gram45_right := by decide +kernel

private def box30300_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram45_left.bind (run row30300Orientation.signs 20 0xa365536232103165a942536153a85398a265a3619361312093b8a685426521659864856496546154))).map Grid.toRows)
private def box30300_11_gram46_run0 : Option (Grid 12) := box30300_11_gram46_run0Rows.map Grid.ofRows
private theorem box30300_11_gram46_run0_eq : (box30300_11_gram45_left.bind (run row30300Orientation.signs 20 0xa365536232103165a942536153a85398a265a3619361312093b8a685426521659864856496546154)) = box30300_11_gram46_run0 := by decide +kernel

private theorem box30300_11_gram46_run : box30300_11_gram45_left.bind (run row30300Orientation.signs 20 0xa365536232103165a942536153a85398a265a3619361312093b8a685426521659864856496546154) = box30300_11_gram46_run0 :=
  box30300_11_gram46_run0_eq

private def box30300_11_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram46_run0 0 0 4 5 (86203269056725) false).map Grid.toRows)
private def box30300_11_gram46_left : Option (Grid 12) := box30300_11_gram46_leftRows.map Grid.ofRows
private theorem box30300_11_gram46_left_eq : splitChild? row30300Orientation.signs box30300_11_gram46_run0 0 0 4 5 (86203269056725) false = box30300_11_gram46_left := by decide +kernel

private def box30300_11_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram46_run0 0 0 4 5 (86203269056725) true).map Grid.toRows)
private def box30300_11_gram46_right : Option (Grid 12) := box30300_11_gram46_rightRows.map Grid.ofRows
private theorem box30300_11_gram46_right_eq : splitChild? row30300Orientation.signs box30300_11_gram46_run0 0 0 4 5 (86203269056725) true = box30300_11_gram46_right := by decide +kernel

private def box30300_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram46_left.bind (run row30300Orientation.signs 16 0x658353626352321053a831a6a195a985a685216598648564a954965491546154))).map Grid.toRows)
private def box30300_11_gram47_run0 : Option (Grid 12) := box30300_11_gram47_run0Rows.map Grid.ofRows
private theorem box30300_11_gram47_run0_eq : (box30300_11_gram46_left.bind (run row30300Orientation.signs 16 0x658353626352321053a831a6a195a985a685216598648564a954965491546154)) = box30300_11_gram47_run0 := by decide +kernel

private theorem box30300_11_gram47_run : box30300_11_gram46_left.bind (run row30300Orientation.signs 16 0x658353626352321053a831a6a195a985a685216598648564a954965491546154) = box30300_11_gram47_run0 :=
  box30300_11_gram47_run0_eq

def box30300_11_gram47 : Tree 12 := .close 16 0x658353626352321053a831a6a195a985a685216598648564a954965491546154
private theorem box30300_11_gram47_checked : box30300_11_gram47.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram46_left = true :=
  Tree.checkToFrom_close_eq box30300_11_gram47_run (by decide +kernel)

private def box30300_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram46_right.bind (run row30300Orientation.signs 32 0x9231213031203298319893b7b3a7b385a365ba73a65353626352a3429732321063a8b3a797b5b3859385a365a265316572a492548154938243825362ba61321063a853a8b598819674a5a195a68574654365826542653165216598648564a954a6549654a254925491546154))).map Grid.toRows)
private def box30300_11_gram48_run0 : Option (Grid 12) := box30300_11_gram48_run0Rows.map Grid.ofRows
private theorem box30300_11_gram48_run0_eq : (box30300_11_gram46_right.bind (run row30300Orientation.signs 32 0x9231213031203298319893b7b3a7b385a365ba73a65353626352a3429732321063a8b3a797b5b3859385a365a265316572a492548154938243825362ba61321063a853a8b598819674a5a195a68574654365826542653165216598648564a954a6549654a254925491546154)) = box30300_11_gram48_run0 := by decide +kernel

private def box30300_11_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram48_run0.bind (run row30300Orientation.signs 22 0x9231213031203298319893b7b3a7b385a365ba73a65353626352a3429732321063a8b3a797b5b3859385a365))).map Grid.toRows)
private def box30300_11_gram48_run32 : Option (Grid 12) := box30300_11_gram48_run32Rows.map Grid.ofRows
private theorem box30300_11_gram48_run32_eq : (box30300_11_gram48_run0.bind (run row30300Orientation.signs 22 0x9231213031203298319893b7b3a7b385a365ba73a65353626352a3429732321063a8b3a797b5b3859385a365)) = box30300_11_gram48_run32 := by decide +kernel

private theorem box30300_11_gram48_run : box30300_11_gram46_right.bind (run row30300Orientation.signs 54 0x9231213031203298319893b7b3a7b385a365ba73a65353626352a3429732321063a8b3a797b5b3859385a365a265316572a492548154938243825362ba61321063a853a8b598819674a5a195a68574654365826542653165216598648564a954a6549654a254925491546154) = box30300_11_gram48_run32 :=
  run_from_eq row30300Orientation.signs 32 22 0x9231213031203298319893b7b3a7b385a365ba73a65353626352a3429732321063a8b3a797b5b3859385a365a265316572a492548154938243825362ba61321063a853a8b598819674a5a195a68574654365826542653165216598648564a954a6549654a254925491546154 box30300_11_gram48_run0_eq (box30300_11_gram48_run32_eq)

def box30300_11_gram48 : Tree 12 := .close 54 0x9231213031203298319893b7b3a7b385a365ba73a65353626352a3429732321063a8b3a797b5b3859385a365a265316572a492548154938243825362ba61321063a853a8b598819674a5a195a68574654365826542653165216598648564a954a6549654a254925491546154
private theorem box30300_11_gram48_checked : box30300_11_gram48.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram46_right = true :=
  Tree.checkToFrom_close_eq box30300_11_gram48_run (by decide +kernel)

def box30300_11_gram46 : Tree 12 := .split 20 0xa365536232103165a942536153a85398a265a3619361312093b8a685426521659864856496546154 4 5 (86203269056725) box30300_11_gram47 box30300_11_gram48
private theorem box30300_11_gram46_checked : box30300_11_gram46.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram45_left = true :=
  Tree.checkToFrom_split_eq box30300_11_gram46_run box30300_11_gram46_left_eq box30300_11_gram46_right_eq box30300_11_gram47_checked box30300_11_gram48_checked

private def box30300_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram45_right.bind (run row30300Orientation.signs 8 0x618481548196b46574658564a6549654))).map Grid.toRows)
private def box30300_11_gram49_run0 : Option (Grid 12) := box30300_11_gram49_run0Rows.map Grid.ofRows
private theorem box30300_11_gram49_run0_eq : (box30300_11_gram45_right.bind (run row30300Orientation.signs 8 0x618481548196b46574658564a6549654)) = box30300_11_gram49_run0 := by decide +kernel

private theorem box30300_11_gram49_run : box30300_11_gram45_right.bind (run row30300Orientation.signs 8 0x618481548196b46574658564a6549654) = box30300_11_gram49_run0 :=
  box30300_11_gram49_run0_eq

private def box30300_11_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram49_run0 0 0 4 5 (86203269056725) false).map Grid.toRows)
private def box30300_11_gram49_left : Option (Grid 12) := box30300_11_gram49_leftRows.map Grid.ofRows
private theorem box30300_11_gram49_left_eq : splitChild? row30300Orientation.signs box30300_11_gram49_run0 0 0 4 5 (86203269056725) false = box30300_11_gram49_left := by decide +kernel

private def box30300_11_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram49_run0 0 0 4 5 (86203269056725) true).map Grid.toRows)
private def box30300_11_gram49_right : Option (Grid 12) := box30300_11_gram49_rightRows.map Grid.ofRows
private theorem box30300_11_gram49_right_eq : splitChild? row30300Orientation.signs box30300_11_gram49_run0 0 0 4 5 (86203269056725) true = box30300_11_gram49_right := by decide +kernel

private def box30300_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram49_left.bind (run row30300Orientation.signs 32 0x83a5a395a985859353629361312032106398329893b73195b385536297326398329893b7973272a893b7b3a797b5b385a365326575a487a3ba73938253627432321075ba72a8b385a3653265316587a3ba73438253623210b3a7b385a365436531655362321063a8a36531655362321063a872b63165ba61a36153a85398b298a195a954a2549254a3619361312093b8b598a986a685826542652165b19498648564965491546154))).map Grid.toRows)
private def box30300_11_gram50_run0 : Option (Grid 12) := box30300_11_gram50_run0Rows.map Grid.ofRows
private theorem box30300_11_gram50_run0_eq : (box30300_11_gram49_left.bind (run row30300Orientation.signs 32 0x83a5a395a985859353629361312032106398329893b73195b385536297326398329893b7973272a893b7b3a797b5b385a365326575a487a3ba73938253627432321075ba72a8b385a3653265316587a3ba73438253623210b3a7b385a365436531655362321063a8a36531655362321063a872b63165ba61a36153a85398b298a195a954a2549254a3619361312093b8b598a986a685826542652165b19498648564965491546154)) = box30300_11_gram50_run0 := by decide +kernel

private def box30300_11_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram50_run0.bind (run row30300Orientation.signs 32 0x83a5a395a985859353629361312032106398329893b73195b385536297326398329893b7973272a893b7b3a797b5b385a365326575a487a3ba73938253627432321075ba72a8b385a3653265316587a3ba73438253623210b3a7b385a365436531655362321063a8))).map Grid.toRows)
private def box30300_11_gram50_run32 : Option (Grid 12) := box30300_11_gram50_run32Rows.map Grid.ofRows
private theorem box30300_11_gram50_run32_eq : (box30300_11_gram50_run0.bind (run row30300Orientation.signs 32 0x83a5a395a985859353629361312032106398329893b73195b385536297326398329893b7973272a893b7b3a797b5b385a365326575a487a3ba73938253627432321075ba72a8b385a3653265316587a3ba73438253623210b3a7b385a365436531655362321063a8)) = box30300_11_gram50_run32 := by decide +kernel

private def box30300_11_gram50_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram50_run32.bind (run row30300Orientation.signs 20 0x83a5a395a985859353629361312032106398329893b73195b385536297326398329893b7973272a8))).map Grid.toRows)
private def box30300_11_gram50_run64 : Option (Grid 12) := box30300_11_gram50_run64Rows.map Grid.ofRows
private theorem box30300_11_gram50_run64_eq : (box30300_11_gram50_run32.bind (run row30300Orientation.signs 20 0x83a5a395a985859353629361312032106398329893b73195b385536297326398329893b7973272a8)) = box30300_11_gram50_run64 := by decide +kernel

private theorem box30300_11_gram50_run : box30300_11_gram49_left.bind (run row30300Orientation.signs 84 0x83a5a395a985859353629361312032106398329893b73195b385536297326398329893b7973272a893b7b3a797b5b385a365326575a487a3ba73938253627432321075ba72a8b385a3653265316587a3ba73438253623210b3a7b385a365436531655362321063a8a36531655362321063a872b63165ba61a36153a85398b298a195a954a2549254a3619361312093b8b598a986a685826542652165b19498648564965491546154) = box30300_11_gram50_run64 :=
  run_from_eq row30300Orientation.signs 32 52 0x83a5a395a985859353629361312032106398329893b73195b385536297326398329893b7973272a893b7b3a797b5b385a365326575a487a3ba73938253627432321075ba72a8b385a3653265316587a3ba73438253623210b3a7b385a365436531655362321063a8a36531655362321063a872b63165ba61a36153a85398b298a195a954a2549254a3619361312093b8b598a986a685826542652165b19498648564965491546154 box30300_11_gram50_run0_eq (run_from_eq row30300Orientation.signs 32 20 0x83a5a395a985859353629361312032106398329893b73195b385536297326398329893b7973272a893b7b3a797b5b385a365326575a487a3ba73938253627432321075ba72a8b385a3653265316587a3ba73438253623210b3a7b385a365436531655362321063a8 box30300_11_gram50_run32_eq (box30300_11_gram50_run64_eq))

def box30300_11_gram50 : Tree 12 := .close 84 0x83a5a395a985859353629361312032106398329893b73195b385536297326398329893b7973272a893b7b3a797b5b385a365326575a487a3ba73938253627432321075ba72a8b385a3653265316587a3ba73438253623210b3a7b385a365436531655362321063a8a36531655362321063a872b63165ba61a36153a85398b298a195a954a2549254a3619361312093b8b598a986a685826542652165b19498648564965491546154
private theorem box30300_11_gram50_checked : box30300_11_gram50.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram49_left = true :=
  Tree.checkToFrom_close_eq box30300_11_gram50_run (by decide +kernel)

private def box30300_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram49_right.bind (run row30300Orientation.signs 19 0xa361936193b8a195a954a6b1ba61b361a941502131202165b194a6549654a254a15491546154))).map Grid.toRows)
private def box30300_11_gram51_run0 : Option (Grid 12) := box30300_11_gram51_run0Rows.map Grid.ofRows
private theorem box30300_11_gram51_run0_eq : (box30300_11_gram49_right.bind (run row30300Orientation.signs 19 0xa361936193b8a195a954a6b1ba61b361a941502131202165b194a6549654a254a15491546154)) = box30300_11_gram51_run0 := by decide +kernel

private theorem box30300_11_gram51_run : box30300_11_gram49_right.bind (run row30300Orientation.signs 19 0xa361936193b8a195a954a6b1ba61b361a941502131202165b194a6549654a254a15491546154) = box30300_11_gram51_run0 :=
  box30300_11_gram51_run0_eq

private def box30300_11_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram51_run0 0 0 5 6 (101538413376586) false).map Grid.toRows)
private def box30300_11_gram51_left : Option (Grid 12) := box30300_11_gram51_leftRows.map Grid.ofRows
private theorem box30300_11_gram51_left_eq : splitChild? row30300Orientation.signs box30300_11_gram51_run0 0 0 5 6 (101538413376586) false = box30300_11_gram51_left := by decide +kernel

private def box30300_11_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_11_gram51_run0 0 0 5 6 (101538413376586) true).map Grid.toRows)
private def box30300_11_gram51_right : Option (Grid 12) := box30300_11_gram51_rightRows.map Grid.ofRows
private theorem box30300_11_gram51_right_eq : splitChild? row30300Orientation.signs box30300_11_gram51_run0 0 0 5 6 (101538413376586) true = box30300_11_gram51_right := by decide +kernel

private def box30300_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram51_left.bind (run row30300Orientation.signs 15 0x856353626352321063a83165a3615361312053a85398a685216585646154))).map Grid.toRows)
private def box30300_11_gram52_run0 : Option (Grid 12) := box30300_11_gram52_run0Rows.map Grid.ofRows
private theorem box30300_11_gram52_run0_eq : (box30300_11_gram51_left.bind (run row30300Orientation.signs 15 0x856353626352321063a83165a3615361312053a85398a685216585646154)) = box30300_11_gram52_run0 := by decide +kernel

private theorem box30300_11_gram52_run : box30300_11_gram51_left.bind (run row30300Orientation.signs 15 0x856353626352321063a83165a3615361312053a85398a685216585646154) = box30300_11_gram52_run0 :=
  box30300_11_gram52_run0_eq

def box30300_11_gram52 : Tree 12 := .close 15 0x856353626352321063a83165a3615361312053a85398a685216585646154
private theorem box30300_11_gram52_checked : box30300_11_gram52.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram51_left = true :=
  Tree.checkToFrom_close_eq box30300_11_gram52_run (by decide +kernel)

private def box30300_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram51_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a79763a342973276b1936131607130321063a8319893b77096b37671a5b385a26572a44382536260529732a6b176a19361506190513160321075ba74b963a872a893b797b571a5b385b365316575a4b594b1949254815443926052a6b1ba61a3619361536150615021316075ba87b963a853a8b5985398b865b465746582654265b165216598648564a654965461546052b5615061))).map Grid.toRows)
private def box30300_11_gram53_run0 : Option (Grid 12) := box30300_11_gram53_run0Rows.map Grid.ofRows
private theorem box30300_11_gram53_run0_eq : (box30300_11_gram51_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a79763a342973276b1936131607130321063a8319893b77096b37671a5b385a26572a44382536260529732a6b176a19361506190513160321075ba74b963a872a893b797b571a5b385b365316575a4b594b1949254815443926052a6b1ba61a3619361536150615021316075ba87b963a853a8b5985398b865b465746582654265b165216598648564a654965461546052b5615061)) = box30300_11_gram53_run0 := by decide +kernel

private def box30300_11_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram53_run0.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a79763a342973276b1936131607130321063a8319893b77096b37671a5b385a26572a44382536260529732a6b176a19361506190513160321075ba74b963a872a893b797b571a5b385b365316575a4b594b1949254))).map Grid.toRows)
private def box30300_11_gram53_run32 : Option (Grid 12) := box30300_11_gram53_run32Rows.map Grid.ofRows
private theorem box30300_11_gram53_run32_eq : (box30300_11_gram53_run0.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a79763a342973276b1936131607130321063a8319893b77096b37671a5b385a26572a44382536260529732a6b176a19361506190513160321075ba74b963a872a893b797b571a5b385b365316575a4b594b1949254)) = box30300_11_gram53_run32 := by decide +kernel

private def box30300_11_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_11_gram53_run32.bind (run row30300Orientation.signs 15 0x32103298319893b7b3a79763a342973276b1936131607130321063a83198))).map Grid.toRows)
private def box30300_11_gram53_run64 : Option (Grid 12) := box30300_11_gram53_run64Rows.map Grid.ofRows
private theorem box30300_11_gram53_run64_eq : (box30300_11_gram53_run32.bind (run row30300Orientation.signs 15 0x32103298319893b7b3a79763a342973276b1936131607130321063a83198)) = box30300_11_gram53_run64 := by decide +kernel

private theorem box30300_11_gram53_run : box30300_11_gram51_right.bind (run row30300Orientation.signs 79 0x32103298319893b7b3a79763a342973276b1936131607130321063a8319893b77096b37671a5b385a26572a44382536260529732a6b176a19361506190513160321075ba74b963a872a893b797b571a5b385b365316575a4b594b1949254815443926052a6b1ba61a3619361536150615021316075ba87b963a853a8b5985398b865b465746582654265b165216598648564a654965461546052b5615061) = box30300_11_gram53_run64 :=
  run_from_eq row30300Orientation.signs 32 47 0x32103298319893b7b3a79763a342973276b1936131607130321063a8319893b77096b37671a5b385a26572a44382536260529732a6b176a19361506190513160321075ba74b963a872a893b797b571a5b385b365316575a4b594b1949254815443926052a6b1ba61a3619361536150615021316075ba87b963a853a8b5985398b865b465746582654265b165216598648564a654965461546052b5615061 box30300_11_gram53_run0_eq (run_from_eq row30300Orientation.signs 32 15 0x32103298319893b7b3a79763a342973276b1936131607130321063a8319893b77096b37671a5b385a26572a44382536260529732a6b176a19361506190513160321075ba74b963a872a893b797b571a5b385b365316575a4b594b1949254 box30300_11_gram53_run32_eq (box30300_11_gram53_run64_eq))

def box30300_11_gram53 : Tree 12 := .close 79 0x32103298319893b7b3a79763a342973276b1936131607130321063a8319893b77096b37671a5b385a26572a44382536260529732a6b176a19361506190513160321075ba74b963a872a893b797b571a5b385b365316575a4b594b1949254815443926052a6b1ba61a3619361536150615021316075ba87b963a853a8b5985398b865b465746582654265b165216598648564a654965461546052b5615061
private theorem box30300_11_gram53_checked : box30300_11_gram53.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram51_right = true :=
  Tree.checkToFrom_close_eq box30300_11_gram53_run (by decide +kernel)

def box30300_11_gram51 : Tree 12 := .split 19 0xa361936193b8a195a954a6b1ba61b361a941502131202165b194a6549654a254a15491546154 5 6 (101538413376586) box30300_11_gram52 box30300_11_gram53
private theorem box30300_11_gram51_checked : box30300_11_gram51.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram49_right = true :=
  Tree.checkToFrom_split_eq box30300_11_gram51_run box30300_11_gram51_left_eq box30300_11_gram51_right_eq box30300_11_gram52_checked box30300_11_gram53_checked

def box30300_11_gram49 : Tree 12 := .split 8 0x618481548196b46574658564a6549654 4 5 (86203269056725) box30300_11_gram50 box30300_11_gram51
private theorem box30300_11_gram49_checked : box30300_11_gram49.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram45_right = true :=
  Tree.checkToFrom_split_eq box30300_11_gram49_run box30300_11_gram49_left_eq box30300_11_gram49_right_eq box30300_11_gram50_checked box30300_11_gram51_checked

def box30300_11_gram45 : Tree 12 := .split 3 0x2194a6549154 5 6 (96468917178487) box30300_11_gram46 box30300_11_gram49
private theorem box30300_11_gram45_checked : box30300_11_gram45.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram39_right = true :=
  Tree.checkToFrom_split_eq box30300_11_gram45_run box30300_11_gram45_left_eq box30300_11_gram45_right_eq box30300_11_gram46_checked box30300_11_gram49_checked

def box30300_11_gram39 : Tree 12 := .split 0 0x0 4 5 (80684423724759) box30300_11_gram40 box30300_11_gram45
private theorem box30300_11_gram39_checked : box30300_11_gram39.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram29_right = true :=
  Tree.checkToFrom_split_eq box30300_11_gram39_run box30300_11_gram39_left_eq box30300_11_gram39_right_eq box30300_11_gram40_checked box30300_11_gram45_checked

def box30300_11_gram29 : Tree 12 := .split 1 0x9154 5 6 (86329924782289) box30300_11_gram30 box30300_11_gram39
theorem box30300_11_gram29_checked : box30300_11_gram29.checkToFrom row30300Orientation.signs (fun _ => false) box30300_11_gram28_left = true :=
  Tree.checkToFrom_split_eq box30300_11_gram29_run box30300_11_gram29_left_eq box30300_11_gram29_right_eq box30300_11_gram30_checked box30300_11_gram39_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
