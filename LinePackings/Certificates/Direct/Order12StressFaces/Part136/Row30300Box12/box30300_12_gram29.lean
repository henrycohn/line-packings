module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box12.Bounds

/-! # Gram checks for row 30300 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30300_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram28_left.bind (run row30300Orientation.signs 1 0x9154))).map Grid.toRows)
private def box30300_12_gram29_run0 : Option (Grid 12) := box30300_12_gram29_run0Rows.map Grid.ofRows
private theorem box30300_12_gram29_run0_eq : (box30300_12_gram28_left.bind (run row30300Orientation.signs 1 0x9154)) = box30300_12_gram29_run0 := by decide +kernel

private theorem box30300_12_gram29_run : box30300_12_gram28_left.bind (run row30300Orientation.signs 1 0x9154) = box30300_12_gram29_run0 :=
  box30300_12_gram29_run0_eq

private def box30300_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram29_run0 0 0 5 6 (86712710491987) false).map Grid.toRows)
private def box30300_12_gram29_left : Option (Grid 12) := box30300_12_gram29_leftRows.map Grid.ofRows
private theorem box30300_12_gram29_left_eq : splitChild? row30300Orientation.signs box30300_12_gram29_run0 0 0 5 6 (86712710491987) false = box30300_12_gram29_left := by decide +kernel

private def box30300_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram29_run0 0 0 5 6 (86712710491987) true).map Grid.toRows)
private def box30300_12_gram29_right : Option (Grid 12) := box30300_12_gram29_rightRows.map Grid.ofRows
private theorem box30300_12_gram29_right_eq : splitChild? row30300Orientation.signs box30300_12_gram29_run0 0 0 5 6 (86712710491987) true = box30300_12_gram29_right := by decide +kernel

private def box30300_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram29_left.bind (run row30300Orientation.signs 2 0x21944265))).map Grid.toRows)
private def box30300_12_gram30_run0 : Option (Grid 12) := box30300_12_gram30_run0Rows.map Grid.ofRows
private theorem box30300_12_gram30_run0_eq : (box30300_12_gram29_left.bind (run row30300Orientation.signs 2 0x21944265)) = box30300_12_gram30_run0 := by decide +kernel

private theorem box30300_12_gram30_run : box30300_12_gram29_left.bind (run row30300Orientation.signs 2 0x21944265) = box30300_12_gram30_run0 :=
  box30300_12_gram30_run0_eq

private def box30300_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram30_run0 0 0 4 5 (80851193150205) false).map Grid.toRows)
private def box30300_12_gram30_left : Option (Grid 12) := box30300_12_gram30_leftRows.map Grid.ofRows
private theorem box30300_12_gram30_left_eq : splitChild? row30300Orientation.signs box30300_12_gram30_run0 0 0 4 5 (80851193150205) false = box30300_12_gram30_left := by decide +kernel

private def box30300_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram30_run0 0 0 4 5 (80851193150205) true).map Grid.toRows)
private def box30300_12_gram30_right : Option (Grid 12) := box30300_12_gram30_rightRows.map Grid.ofRows
private theorem box30300_12_gram30_right_eq : splitChild? row30300Orientation.signs box30300_12_gram30_run0 0 0 4 5 (80851193150205) true = box30300_12_gram30_right := by decide +kernel

private def box30300_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram30_left.bind (run row30300Orientation.signs 17 0x5361312053a831a621656194a6549654a361965131205386a6852165856491546154))).map Grid.toRows)
private def box30300_12_gram31_run0 : Option (Grid 12) := box30300_12_gram31_run0Rows.map Grid.ofRows
private theorem box30300_12_gram31_run0_eq : (box30300_12_gram30_left.bind (run row30300Orientation.signs 17 0x5361312053a831a621656194a6549654a361965131205386a6852165856491546154)) = box30300_12_gram31_run0 := by decide +kernel

private theorem box30300_12_gram31_run : box30300_12_gram30_left.bind (run row30300Orientation.signs 17 0x5361312053a831a621656194a6549654a361965131205386a6852165856491546154) = box30300_12_gram31_run0 :=
  box30300_12_gram31_run0_eq

private def box30300_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram31_run0 0 0 5 6 (76691952324065) false).map Grid.toRows)
private def box30300_12_gram31_left : Option (Grid 12) := box30300_12_gram31_leftRows.map Grid.ofRows
private theorem box30300_12_gram31_left_eq : splitChild? row30300Orientation.signs box30300_12_gram31_run0 0 0 5 6 (76691952324065) false = box30300_12_gram31_left := by decide +kernel

private def box30300_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram31_run0 0 0 5 6 (76691952324065) true).map Grid.toRows)
private def box30300_12_gram31_right : Option (Grid 12) := box30300_12_gram31_rightRows.map Grid.ofRows
private theorem box30300_12_gram31_right_eq : splitChild? row30300Orientation.signs box30300_12_gram31_run0 0 0 5 6 (76691952324065) true = box30300_12_gram31_right := by decide +kernel

private def box30300_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram31_left.bind (run row30300Orientation.signs 32 0xba73ba63a65353626352b361321053a8a3b7b3a7a3653165ba73b16353626352ba61b361321053a8a3b7b3a7a195a3653165a954ba61b361312053a8b198a685a1658165316521656194a96498648564a6549654))).map Grid.toRows)
private def box30300_12_gram32_run0 : Option (Grid 12) := box30300_12_gram32_run0Rows.map Grid.ofRows
private theorem box30300_12_gram32_run0_eq : (box30300_12_gram31_left.bind (run row30300Orientation.signs 32 0xba73ba63a65353626352b361321053a8a3b7b3a7a3653165ba73b16353626352ba61b361321053a8a3b7b3a7a195a3653165a954ba61b361312053a8b198a685a1658165316521656194a96498648564a6549654)) = box30300_12_gram32_run0 := by decide +kernel

private def box30300_12_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram32_run0.bind (run row30300Orientation.signs 10 0xba73ba63a65353626352b361321053a8a3b7b3a7))).map Grid.toRows)
private def box30300_12_gram32_run32 : Option (Grid 12) := box30300_12_gram32_run32Rows.map Grid.ofRows
private theorem box30300_12_gram32_run32_eq : (box30300_12_gram32_run0.bind (run row30300Orientation.signs 10 0xba73ba63a65353626352b361321053a8a3b7b3a7)) = box30300_12_gram32_run32 := by decide +kernel

private theorem box30300_12_gram32_run : box30300_12_gram31_left.bind (run row30300Orientation.signs 42 0xba73ba63a65353626352b361321053a8a3b7b3a7a3653165ba73b16353626352ba61b361321053a8a3b7b3a7a195a3653165a954ba61b361312053a8b198a685a1658165316521656194a96498648564a6549654) = box30300_12_gram32_run32 :=
  run_from_eq row30300Orientation.signs 32 10 0xba73ba63a65353626352b361321053a8a3b7b3a7a3653165ba73b16353626352ba61b361321053a8a3b7b3a7a195a3653165a954ba61b361312053a8b198a685a1658165316521656194a96498648564a6549654 box30300_12_gram32_run0_eq (box30300_12_gram32_run32_eq)

def box30300_12_gram32 : Tree 12 := .close 42 0xba73ba63a65353626352b361321053a8a3b7b3a7a3653165ba73b16353626352ba61b361321053a8a3b7b3a7a195a3653165a954ba61b361312053a8b198a685a1658165316521656194a96498648564a6549654
private theorem box30300_12_gram32_checked : box30300_12_gram32.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram31_left = true :=
  Tree.checkToFrom_close_eq box30300_12_gram32_run (by decide +kernel)

private def box30300_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram31_right.bind (run row30300Orientation.signs 32 0xb186b8a5ba95b195a9859864815496b3b593ba73b5638562536263529361321053a8b39863983198a3b7b3a781b3b8938293ba73ba61321093b8b398b3a793b6a3653165ba73b16353626352ba61b36193613210b3a793b6a3653165ba73b16353626352ba61b3613210b198b3a7a195a3653165a954925481545362ba61a9613120321053a8b1988196a6854265816531652165619498648564a6549654))).map Grid.toRows)
private def box30300_12_gram33_run0 : Option (Grid 12) := box30300_12_gram33_run0Rows.map Grid.ofRows
private theorem box30300_12_gram33_run0_eq : (box30300_12_gram31_right.bind (run row30300Orientation.signs 32 0xb186b8a5ba95b195a9859864815496b3b593ba73b5638562536263529361321053a8b39863983198a3b7b3a781b3b8938293ba73ba61321093b8b398b3a793b6a3653165ba73b16353626352ba61b36193613210b3a793b6a3653165ba73b16353626352ba61b3613210b198b3a7a195a3653165a954925481545362ba61a9613120321053a8b1988196a6854265816531652165619498648564a6549654)) = box30300_12_gram33_run0 := by decide +kernel

private def box30300_12_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram33_run0.bind (run row30300Orientation.signs 32 0xb186b8a5ba95b195a9859864815496b3b593ba73b5638562536263529361321053a8b39863983198a3b7b3a781b3b8938293ba73ba61321093b8b398b3a793b6a3653165ba73b16353626352ba61b36193613210b3a793b6a3653165ba73))).map Grid.toRows)
private def box30300_12_gram33_run32 : Option (Grid 12) := box30300_12_gram33_run32Rows.map Grid.ofRows
private theorem box30300_12_gram33_run32_eq : (box30300_12_gram33_run0.bind (run row30300Orientation.signs 32 0xb186b8a5ba95b195a9859864815496b3b593ba73b5638562536263529361321053a8b39863983198a3b7b3a781b3b8938293ba73ba61321093b8b398b3a793b6a3653165ba73b16353626352ba61b36193613210b3a793b6a3653165ba73)) = box30300_12_gram33_run32 := by decide +kernel

private def box30300_12_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram33_run32.bind (run row30300Orientation.signs 15 0xb186b8a5ba95b195a9859864815496b3b593ba73b5638562536263529361))).map Grid.toRows)
private def box30300_12_gram33_run64 : Option (Grid 12) := box30300_12_gram33_run64Rows.map Grid.ofRows
private theorem box30300_12_gram33_run64_eq : (box30300_12_gram33_run32.bind (run row30300Orientation.signs 15 0xb186b8a5ba95b195a9859864815496b3b593ba73b5638562536263529361)) = box30300_12_gram33_run64 := by decide +kernel

private theorem box30300_12_gram33_run : box30300_12_gram31_right.bind (run row30300Orientation.signs 79 0xb186b8a5ba95b195a9859864815496b3b593ba73b5638562536263529361321053a8b39863983198a3b7b3a781b3b8938293ba73ba61321093b8b398b3a793b6a3653165ba73b16353626352ba61b36193613210b3a793b6a3653165ba73b16353626352ba61b3613210b198b3a7a195a3653165a954925481545362ba61a9613120321053a8b1988196a6854265816531652165619498648564a6549654) = box30300_12_gram33_run64 :=
  run_from_eq row30300Orientation.signs 32 47 0xb186b8a5ba95b195a9859864815496b3b593ba73b5638562536263529361321053a8b39863983198a3b7b3a781b3b8938293ba73ba61321093b8b398b3a793b6a3653165ba73b16353626352ba61b36193613210b3a793b6a3653165ba73b16353626352ba61b3613210b198b3a7a195a3653165a954925481545362ba61a9613120321053a8b1988196a6854265816531652165619498648564a6549654 box30300_12_gram33_run0_eq (run_from_eq row30300Orientation.signs 32 15 0xb186b8a5ba95b195a9859864815496b3b593ba73b5638562536263529361321053a8b39863983198a3b7b3a781b3b8938293ba73ba61321093b8b398b3a793b6a3653165ba73b16353626352ba61b36193613210b3a793b6a3653165ba73 box30300_12_gram33_run32_eq (box30300_12_gram33_run64_eq))

def box30300_12_gram33 : Tree 12 := .close 79 0xb186b8a5ba95b195a9859864815496b3b593ba73b5638562536263529361321053a8b39863983198a3b7b3a781b3b8938293ba73ba61321093b8b398b3a793b6a3653165ba73b16353626352ba61b36193613210b3a793b6a3653165ba73b16353626352ba61b3613210b198b3a7a195a3653165a954925481545362ba61a9613120321053a8b1988196a6854265816531652165619498648564a6549654
private theorem box30300_12_gram33_checked : box30300_12_gram33.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram31_right = true :=
  Tree.checkToFrom_close_eq box30300_12_gram33_run (by decide +kernel)

def box30300_12_gram31 : Tree 12 := .split 17 0x5361312053a831a621656194a6549654a361965131205386a6852165856491546154 5 6 (76691952324065) box30300_12_gram32 box30300_12_gram33
private theorem box30300_12_gram31_checked : box30300_12_gram31.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram30_left = true :=
  Tree.checkToFrom_split_eq box30300_12_gram31_run box30300_12_gram31_left_eq box30300_12_gram31_right_eq box30300_12_gram32_checked box30300_12_gram33_checked

private def box30300_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram30_right.bind (run row30300Orientation.signs 8 0xa3613120a685b4652165856491546154))).map Grid.toRows)
private def box30300_12_gram34_run0 : Option (Grid 12) := box30300_12_gram34_run0Rows.map Grid.ofRows
private theorem box30300_12_gram34_run0_eq : (box30300_12_gram30_right.bind (run row30300Orientation.signs 8 0xa3613120a685b4652165856491546154)) = box30300_12_gram34_run0 := by decide +kernel

private theorem box30300_12_gram34_run : box30300_12_gram30_right.bind (run row30300Orientation.signs 8 0xa3613120a685b4652165856491546154) = box30300_12_gram34_run0 :=
  box30300_12_gram34_run0_eq

private def box30300_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram34_run0 0 0 5 6 (76691952324065) false).map Grid.toRows)
private def box30300_12_gram34_left : Option (Grid 12) := box30300_12_gram34_leftRows.map Grid.ofRows
private theorem box30300_12_gram34_left_eq : splitChild? row30300Orientation.signs box30300_12_gram34_run0 0 0 5 6 (76691952324065) false = box30300_12_gram34_left := by decide +kernel

private def box30300_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram34_run0 0 0 5 6 (76691952324065) true).map Grid.toRows)
private def box30300_12_gram34_right : Option (Grid 12) := box30300_12_gram34_rightRows.map Grid.ofRows
private theorem box30300_12_gram34_right_eq : splitChild? row30300Orientation.signs box30300_12_gram34_run0 0 0 5 6 (76691952324065) true = box30300_12_gram34_right := by decide +kernel

private def box30300_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram34_left.bind (run row30300Orientation.signs 32 0x32a8a3b7ba95a985a2858265986496b38293b563856253626352321093b853a8b39863983198a3b7b3a781b38293ba73ba61b36193b8b3a793b6a365ba73b1635362ba6193613210b3a73165ba73b163ba61b36153a8b3a7a195a985a3653165b194a9549254ba61a9615361312053a831a6b496b1969386a6854265b165a16581652165619498648564a6549654))).map Grid.toRows)
private def box30300_12_gram35_run0 : Option (Grid 12) := box30300_12_gram35_run0Rows.map Grid.ofRows
private theorem box30300_12_gram35_run0_eq : (box30300_12_gram34_left.bind (run row30300Orientation.signs 32 0x32a8a3b7ba95a985a2858265986496b38293b563856253626352321093b853a8b39863983198a3b7b3a781b38293ba73ba61b36193b8b3a793b6a365ba73b1635362ba6193613210b3a73165ba73b163ba61b36153a8b3a7a195a985a3653165b194a9549254ba61a9615361312053a831a6b496b1969386a6854265b165a16581652165619498648564a6549654)) = box30300_12_gram35_run0 := by decide +kernel

private def box30300_12_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram35_run0.bind (run row30300Orientation.signs 32 0x32a8a3b7ba95a985a2858265986496b38293b563856253626352321093b853a8b39863983198a3b7b3a781b38293ba73ba61b36193b8b3a793b6a365ba73b1635362ba6193613210b3a73165ba73))).map Grid.toRows)
private def box30300_12_gram35_run32 : Option (Grid 12) := box30300_12_gram35_run32Rows.map Grid.ofRows
private theorem box30300_12_gram35_run32_eq : (box30300_12_gram35_run0.bind (run row30300Orientation.signs 32 0x32a8a3b7ba95a985a2858265986496b38293b563856253626352321093b853a8b39863983198a3b7b3a781b38293ba73ba61b36193b8b3a793b6a365ba73b1635362ba6193613210b3a73165ba73)) = box30300_12_gram35_run32 := by decide +kernel

private def box30300_12_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram35_run32.bind (run row30300Orientation.signs 7 0x32a8a3b7ba95a985a28582659864))).map Grid.toRows)
private def box30300_12_gram35_run64 : Option (Grid 12) := box30300_12_gram35_run64Rows.map Grid.ofRows
private theorem box30300_12_gram35_run64_eq : (box30300_12_gram35_run32.bind (run row30300Orientation.signs 7 0x32a8a3b7ba95a985a28582659864)) = box30300_12_gram35_run64 := by decide +kernel

private theorem box30300_12_gram35_run : box30300_12_gram34_left.bind (run row30300Orientation.signs 71 0x32a8a3b7ba95a985a2858265986496b38293b563856253626352321093b853a8b39863983198a3b7b3a781b38293ba73ba61b36193b8b3a793b6a365ba73b1635362ba6193613210b3a73165ba73b163ba61b36153a8b3a7a195a985a3653165b194a9549254ba61a9615361312053a831a6b496b1969386a6854265b165a16581652165619498648564a6549654) = box30300_12_gram35_run64 :=
  run_from_eq row30300Orientation.signs 32 39 0x32a8a3b7ba95a985a2858265986496b38293b563856253626352321093b853a8b39863983198a3b7b3a781b38293ba73ba61b36193b8b3a793b6a365ba73b1635362ba6193613210b3a73165ba73b163ba61b36153a8b3a7a195a985a3653165b194a9549254ba61a9615361312053a831a6b496b1969386a6854265b165a16581652165619498648564a6549654 box30300_12_gram35_run0_eq (run_from_eq row30300Orientation.signs 32 7 0x32a8a3b7ba95a985a2858265986496b38293b563856253626352321093b853a8b39863983198a3b7b3a781b38293ba73ba61b36193b8b3a793b6a365ba73b1635362ba6193613210b3a73165ba73 box30300_12_gram35_run32_eq (box30300_12_gram35_run64_eq))

def box30300_12_gram35 : Tree 12 := .close 71 0x32a8a3b7ba95a985a2858265986496b38293b563856253626352321093b853a8b39863983198a3b7b3a781b38293ba73ba61b36193b8b3a793b6a365ba73b1635362ba6193613210b3a73165ba73b163ba61b36153a8b3a7a195a985a3653165b194a9549254ba61a9615361312053a831a6b496b1969386a6854265b165a16581652165619498648564a6549654
private theorem box30300_12_gram35_checked : box30300_12_gram35.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram34_left = true :=
  Tree.checkToFrom_close_eq box30300_12_gram35_run (by decide +kernel)

private def box30300_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram34_right.bind (run row30300Orientation.signs 15 0x536232103165536153a8a961a361312031a6a685b1652165856496546154))).map Grid.toRows)
private def box30300_12_gram36_run0 : Option (Grid 12) := box30300_12_gram36_run0Rows.map Grid.ofRows
private theorem box30300_12_gram36_run0_eq : (box30300_12_gram34_right.bind (run row30300Orientation.signs 15 0x536232103165536153a8a961a361312031a6a685b1652165856496546154)) = box30300_12_gram36_run0 := by decide +kernel

private theorem box30300_12_gram36_run : box30300_12_gram34_right.bind (run row30300Orientation.signs 15 0x536232103165536153a8a961a361312031a6a685b1652165856496546154) = box30300_12_gram36_run0 :=
  box30300_12_gram36_run0_eq

private def box30300_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram36_run0 0 0 4 5 (86277496316780) false).map Grid.toRows)
private def box30300_12_gram36_left : Option (Grid 12) := box30300_12_gram36_leftRows.map Grid.ofRows
private theorem box30300_12_gram36_left_eq : splitChild? row30300Orientation.signs box30300_12_gram36_run0 0 0 4 5 (86277496316780) false = box30300_12_gram36_left := by decide +kernel

private def box30300_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram36_run0 0 0 4 5 (86277496316780) true).map Grid.toRows)
private def box30300_12_gram36_right : Option (Grid 12) := box30300_12_gram36_rightRows.map Grid.ofRows
private theorem box30300_12_gram36_right_eq : splitChild? row30300Orientation.signs box30300_12_gram36_run0 0 0 4 5 (86277496316780) true = box30300_12_gram36_right := by decide +kernel

private def box30300_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram36_left.bind (run row30300Orientation.signs 20 0xa3b7a3655362ba61b3613120321053a831a6b196a195a985a685216598648564a954965491546154))).map Grid.toRows)
private def box30300_12_gram37_run0 : Option (Grid 12) := box30300_12_gram37_run0Rows.map Grid.ofRows
private theorem box30300_12_gram37_run0_eq : (box30300_12_gram36_left.bind (run row30300Orientation.signs 20 0xa3b7a3655362ba61b3613120321053a831a6b196a195a985a685216598648564a954965491546154)) = box30300_12_gram37_run0 := by decide +kernel

private theorem box30300_12_gram37_run : box30300_12_gram36_left.bind (run row30300Orientation.signs 20 0xa3b7a3655362ba61b3613120321053a831a6b196a195a985a685216598648564a954965491546154) = box30300_12_gram37_run0 :=
  box30300_12_gram37_run0_eq

def box30300_12_gram37 : Tree 12 := .close 20 0xa3b7a3655362ba61b3613120321053a831a6b196a195a985a685216598648564a954965491546154
private theorem box30300_12_gram37_checked : box30300_12_gram37.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram36_left = true :=
  Tree.checkToFrom_close_eq box30300_12_gram37_run (by decide +kernel)

private def box30300_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram36_right.bind (run row30300Orientation.signs 23 0xa3b7b385a3655362ba61321063a853a8b598b896b196a195a685a36531652165619498648564a954a65496549154))).map Grid.toRows)
private def box30300_12_gram38_run0 : Option (Grid 12) := box30300_12_gram38_run0Rows.map Grid.ofRows
private theorem box30300_12_gram38_run0_eq : (box30300_12_gram36_right.bind (run row30300Orientation.signs 23 0xa3b7b385a3655362ba61321063a853a8b598b896b196a195a685a36531652165619498648564a954a65496549154)) = box30300_12_gram38_run0 := by decide +kernel

private theorem box30300_12_gram38_run : box30300_12_gram36_right.bind (run row30300Orientation.signs 23 0xa3b7b385a3655362ba61321063a853a8b598b896b196a195a685a36531652165619498648564a954a65496549154) = box30300_12_gram38_run0 :=
  box30300_12_gram38_run0_eq

def box30300_12_gram38 : Tree 12 := .close 23 0xa3b7b385a3655362ba61321063a853a8b598b896b196a195a685a36531652165619498648564a954a65496549154
private theorem box30300_12_gram38_checked : box30300_12_gram38.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram36_right = true :=
  Tree.checkToFrom_close_eq box30300_12_gram38_run (by decide +kernel)

def box30300_12_gram36 : Tree 12 := .split 15 0x536232103165536153a8a961a361312031a6a685b1652165856496546154 4 5 (86277496316780) box30300_12_gram37 box30300_12_gram38
private theorem box30300_12_gram36_checked : box30300_12_gram36.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram34_right = true :=
  Tree.checkToFrom_split_eq box30300_12_gram36_run box30300_12_gram36_left_eq box30300_12_gram36_right_eq box30300_12_gram37_checked box30300_12_gram38_checked

def box30300_12_gram34 : Tree 12 := .split 8 0xa3613120a685b4652165856491546154 5 6 (76691952324065) box30300_12_gram35 box30300_12_gram36
private theorem box30300_12_gram34_checked : box30300_12_gram34.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram30_right = true :=
  Tree.checkToFrom_split_eq box30300_12_gram34_run box30300_12_gram34_left_eq box30300_12_gram34_right_eq box30300_12_gram35_checked box30300_12_gram36_checked

def box30300_12_gram30 : Tree 12 := .split 2 0x21944265 4 5 (80851193150205) box30300_12_gram31 box30300_12_gram34
private theorem box30300_12_gram30_checked : box30300_12_gram30.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram29_left = true :=
  Tree.checkToFrom_split_eq box30300_12_gram30_run box30300_12_gram30_left_eq box30300_12_gram30_right_eq box30300_12_gram31_checked box30300_12_gram34_checked

private theorem box30300_12_gram39_run : box30300_12_gram29_right.bind (run row30300Orientation.signs 0 0x0) = box30300_12_gram29_right :=
  run_from_zero row30300Orientation.signs 0 box30300_12_gram29_right

private def box30300_12_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram29_right 0 0 4 5 (80851193150205) false).map Grid.toRows)
private def box30300_12_gram39_left : Option (Grid 12) := box30300_12_gram39_leftRows.map Grid.ofRows
private theorem box30300_12_gram39_left_eq : splitChild? row30300Orientation.signs box30300_12_gram29_right 0 0 4 5 (80851193150205) false = box30300_12_gram39_left := by decide +kernel

private def box30300_12_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram29_right 0 0 4 5 (80851193150205) true).map Grid.toRows)
private def box30300_12_gram39_right : Option (Grid 12) := box30300_12_gram39_rightRows.map Grid.ofRows
private theorem box30300_12_gram39_right_eq : splitChild? row30300Orientation.signs box30300_12_gram29_right 0 0 4 5 (80851193150205) true = box30300_12_gram39_right := by decide +kernel

private def box30300_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram39_left.bind (run row30300Orientation.signs 1 0x2194))).map Grid.toRows)
private def box30300_12_gram40_run0 : Option (Grid 12) := box30300_12_gram40_run0Rows.map Grid.ofRows
private theorem box30300_12_gram40_run0_eq : (box30300_12_gram39_left.bind (run row30300Orientation.signs 1 0x2194)) = box30300_12_gram40_run0 := by decide +kernel

private theorem box30300_12_gram40_run : box30300_12_gram39_left.bind (run row30300Orientation.signs 1 0x2194) = box30300_12_gram40_run0 :=
  box30300_12_gram40_run0_eq

private def box30300_12_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram40_run0 0 0 5 6 (96733468659908) false).map Grid.toRows)
private def box30300_12_gram40_left : Option (Grid 12) := box30300_12_gram40_leftRows.map Grid.ofRows
private theorem box30300_12_gram40_left_eq : splitChild? row30300Orientation.signs box30300_12_gram40_run0 0 0 5 6 (96733468659908) false = box30300_12_gram40_left := by decide +kernel

private def box30300_12_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram40_run0 0 0 5 6 (96733468659908) true).map Grid.toRows)
private def box30300_12_gram40_right : Option (Grid 12) := box30300_12_gram40_rightRows.map Grid.ofRows
private theorem box30300_12_gram40_right_eq : splitChild? row30300Orientation.signs box30300_12_gram40_run0 0 0 5 6 (96733468659908) true = box30300_12_gram40_right := by decide +kernel

private def box30300_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram40_left.bind (run row30300Orientation.signs 15 0x5362321031655362321053a8a961a361312031a6a6852165856496546154))).map Grid.toRows)
private def box30300_12_gram41_run0 : Option (Grid 12) := box30300_12_gram41_run0Rows.map Grid.ofRows
private theorem box30300_12_gram41_run0_eq : (box30300_12_gram40_left.bind (run row30300Orientation.signs 15 0x5362321031655362321053a8a961a361312031a6a6852165856496546154)) = box30300_12_gram41_run0 := by decide +kernel

private theorem box30300_12_gram41_run : box30300_12_gram40_left.bind (run row30300Orientation.signs 15 0x5362321031655362321053a8a961a361312031a6a6852165856496546154) = box30300_12_gram41_run0 :=
  box30300_12_gram41_run0_eq

private def box30300_12_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram41_run0 0 0 4 5 (75424889983630) false).map Grid.toRows)
private def box30300_12_gram41_left : Option (Grid 12) := box30300_12_gram41_leftRows.map Grid.ofRows
private theorem box30300_12_gram41_left_eq : splitChild? row30300Orientation.signs box30300_12_gram41_run0 0 0 4 5 (75424889983630) false = box30300_12_gram41_left := by decide +kernel

private def box30300_12_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram41_run0 0 0 4 5 (75424889983630) true).map Grid.toRows)
private def box30300_12_gram41_right : Option (Grid 12) := box30300_12_gram41_rightRows.map Grid.ofRows
private theorem box30300_12_gram41_right_eq : splitChild? row30300Orientation.signs box30300_12_gram41_run0 0 0 4 5 (75424889983630) true = box30300_12_gram41_right := by decide +kernel

private def box30300_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram41_left.bind (run row30300Orientation.signs 16 0x8463438263524352321053a831a6a195a68543658265426521658564a9546154))).map Grid.toRows)
private def box30300_12_gram42_run0 : Option (Grid 12) := box30300_12_gram42_run0Rows.map Grid.ofRows
private theorem box30300_12_gram42_run0_eq : (box30300_12_gram41_left.bind (run row30300Orientation.signs 16 0x8463438263524352321053a831a6a195a68543658265426521658564a9546154)) = box30300_12_gram42_run0 := by decide +kernel

private theorem box30300_12_gram42_run : box30300_12_gram41_left.bind (run row30300Orientation.signs 16 0x8463438263524352321053a831a6a195a68543658265426521658564a9546154) = box30300_12_gram42_run0 :=
  box30300_12_gram42_run0_eq

def box30300_12_gram42 : Tree 12 := .close 16 0x8463438263524352321053a831a6a195a68543658265426521658564a9546154
private theorem box30300_12_gram42_checked : box30300_12_gram42.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram41_left = true :=
  Tree.checkToFrom_close_eq box30300_12_gram42_run (by decide +kernel)

private def box30300_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram41_right.bind (run row30300Orientation.signs 9 0x658353626352321053a86385316585646154))).map Grid.toRows)
private def box30300_12_gram43_run0 : Option (Grid 12) := box30300_12_gram43_run0Rows.map Grid.ofRows
private theorem box30300_12_gram43_run0_eq : (box30300_12_gram41_right.bind (run row30300Orientation.signs 9 0x658353626352321053a86385316585646154)) = box30300_12_gram43_run0 := by decide +kernel

private theorem box30300_12_gram43_run : box30300_12_gram41_right.bind (run row30300Orientation.signs 9 0x658353626352321053a86385316585646154) = box30300_12_gram43_run0 :=
  box30300_12_gram43_run0_eq

def box30300_12_gram43 : Tree 12 := .close 9 0x658353626352321053a86385316585646154
private theorem box30300_12_gram43_checked : box30300_12_gram43.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram41_right = true :=
  Tree.checkToFrom_close_eq box30300_12_gram43_run (by decide +kernel)

def box30300_12_gram41 : Tree 12 := .split 15 0x5362321031655362321053a8a961a361312031a6a6852165856496546154 4 5 (75424889983630) box30300_12_gram42 box30300_12_gram43
private theorem box30300_12_gram41_checked : box30300_12_gram41.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram40_left = true :=
  Tree.checkToFrom_split_eq box30300_12_gram41_run box30300_12_gram41_left_eq box30300_12_gram41_right_eq box30300_12_gram42_checked box30300_12_gram43_checked

private def box30300_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram40_right.bind (run row30300Orientation.signs 19 0x536232103165a94253a85398a265a3619361312093b8a6854265216598648564a65496546154))).map Grid.toRows)
private def box30300_12_gram44_run0 : Option (Grid 12) := box30300_12_gram44_run0Rows.map Grid.ofRows
private theorem box30300_12_gram44_run0_eq : (box30300_12_gram40_right.bind (run row30300Orientation.signs 19 0x536232103165a94253a85398a265a3619361312093b8a6854265216598648564a65496546154)) = box30300_12_gram44_run0 := by decide +kernel

private theorem box30300_12_gram44_run : box30300_12_gram40_right.bind (run row30300Orientation.signs 19 0x536232103165a94253a85398a265a3619361312093b8a6854265216598648564a65496546154) = box30300_12_gram44_run0 :=
  box30300_12_gram44_run0_eq

private def box30300_12_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram44_run0 0 0 4 5 (75424889983630) false).map Grid.toRows)
private def box30300_12_gram44_left : Option (Grid 12) := box30300_12_gram44_leftRows.map Grid.ofRows
private theorem box30300_12_gram44_left_eq : splitChild? row30300Orientation.signs box30300_12_gram44_run0 0 0 4 5 (75424889983630) false = box30300_12_gram44_left := by decide +kernel

private def box30300_12_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram44_run0 0 0 4 5 (75424889983630) true).map Grid.toRows)
private def box30300_12_gram44_right : Option (Grid 12) := box30300_12_gram44_rightRows.map Grid.ofRows
private theorem box30300_12_gram44_right_eq : splitChild? row30300Orientation.signs box30300_12_gram44_run0 0 0 4 5 (75424889983630) true = box30300_12_gram44_right := by decide +kernel

private def box30300_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram44_left.bind (run row30300Orientation.signs 15 0x658353626352321053a831a6a195a985a685216598648564a95496546154))).map Grid.toRows)
private def box30300_12_gram45_run0 : Option (Grid 12) := box30300_12_gram45_run0Rows.map Grid.ofRows
private theorem box30300_12_gram45_run0_eq : (box30300_12_gram44_left.bind (run row30300Orientation.signs 15 0x658353626352321053a831a6a195a985a685216598648564a95496546154)) = box30300_12_gram45_run0 := by decide +kernel

private theorem box30300_12_gram45_run : box30300_12_gram44_left.bind (run row30300Orientation.signs 15 0x658353626352321053a831a6a195a985a685216598648564a95496546154) = box30300_12_gram45_run0 :=
  box30300_12_gram45_run0_eq

def box30300_12_gram45 : Tree 12 := .close 15 0x658353626352321053a831a6a195a985a685216598648564a95496546154
private theorem box30300_12_gram45_checked : box30300_12_gram45.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram44_left = true :=
  Tree.checkToFrom_close_eq box30300_12_gram45_run (by decide +kernel)

private def box30300_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram44_right.bind (run row30300Orientation.signs 30 0xa45353624352a342a432321063a843863165a653438253626352321063a8a3654365a26531655362321053a8a68582654265316521658564a6546154))).map Grid.toRows)
private def box30300_12_gram46_run0 : Option (Grid 12) := box30300_12_gram46_run0Rows.map Grid.ofRows
private theorem box30300_12_gram46_run0_eq : (box30300_12_gram44_right.bind (run row30300Orientation.signs 30 0xa45353624352a342a432321063a843863165a653438253626352321063a8a3654365a26531655362321053a8a68582654265316521658564a6546154)) = box30300_12_gram46_run0 := by decide +kernel

private theorem box30300_12_gram46_run : box30300_12_gram44_right.bind (run row30300Orientation.signs 30 0xa45353624352a342a432321063a843863165a653438253626352321063a8a3654365a26531655362321053a8a68582654265316521658564a6546154) = box30300_12_gram46_run0 :=
  box30300_12_gram46_run0_eq

def box30300_12_gram46 : Tree 12 := .close 30 0xa45353624352a342a432321063a843863165a653438253626352321063a8a3654365a26531655362321053a8a68582654265316521658564a6546154
private theorem box30300_12_gram46_checked : box30300_12_gram46.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram44_right = true :=
  Tree.checkToFrom_close_eq box30300_12_gram46_run (by decide +kernel)

def box30300_12_gram44 : Tree 12 := .split 19 0x536232103165a94253a85398a265a3619361312093b8a6854265216598648564a65496546154 4 5 (75424889983630) box30300_12_gram45 box30300_12_gram46
private theorem box30300_12_gram44_checked : box30300_12_gram44.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram40_right = true :=
  Tree.checkToFrom_split_eq box30300_12_gram44_run box30300_12_gram44_left_eq box30300_12_gram44_right_eq box30300_12_gram45_checked box30300_12_gram46_checked

def box30300_12_gram40 : Tree 12 := .split 1 0x2194 5 6 (96733468659908) box30300_12_gram41 box30300_12_gram44
private theorem box30300_12_gram40_checked : box30300_12_gram40.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram39_left = true :=
  Tree.checkToFrom_split_eq box30300_12_gram40_run box30300_12_gram40_left_eq box30300_12_gram40_right_eq box30300_12_gram41_checked box30300_12_gram44_checked

private def box30300_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram39_right.bind (run row30300Orientation.signs 4 0xb1942194a6549154))).map Grid.toRows)
private def box30300_12_gram47_run0 : Option (Grid 12) := box30300_12_gram47_run0Rows.map Grid.ofRows
private theorem box30300_12_gram47_run0_eq : (box30300_12_gram39_right.bind (run row30300Orientation.signs 4 0xb1942194a6549154)) = box30300_12_gram47_run0 := by decide +kernel

private theorem box30300_12_gram47_run : box30300_12_gram39_right.bind (run row30300Orientation.signs 4 0xb1942194a6549154) = box30300_12_gram47_run0 :=
  box30300_12_gram47_run0_eq

private def box30300_12_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram47_run0 0 0 5 6 (96733468659908) false).map Grid.toRows)
private def box30300_12_gram47_left : Option (Grid 12) := box30300_12_gram47_leftRows.map Grid.ofRows
private theorem box30300_12_gram47_left_eq : splitChild? row30300Orientation.signs box30300_12_gram47_run0 0 0 5 6 (96733468659908) false = box30300_12_gram47_left := by decide +kernel

private def box30300_12_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram47_run0 0 0 5 6 (96733468659908) true).map Grid.toRows)
private def box30300_12_gram47_right : Option (Grid 12) := box30300_12_gram47_rightRows.map Grid.ofRows
private theorem box30300_12_gram47_right_eq : splitChild? row30300Orientation.signs box30300_12_gram47_run0 0 0 5 6 (96733468659908) true = box30300_12_gram47_right := by decide +kernel

private def box30300_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram47_left.bind (run row30300Orientation.signs 23 0x536153a83165ba61a361a195a954a94253a85398a2659254a3619361312093b8a685426521659864856496546154))).map Grid.toRows)
private def box30300_12_gram48_run0 : Option (Grid 12) := box30300_12_gram48_run0Rows.map Grid.ofRows
private theorem box30300_12_gram48_run0_eq : (box30300_12_gram47_left.bind (run row30300Orientation.signs 23 0x536153a83165ba61a361a195a954a94253a85398a2659254a3619361312093b8a685426521659864856496546154)) = box30300_12_gram48_run0 := by decide +kernel

private theorem box30300_12_gram48_run : box30300_12_gram47_left.bind (run row30300Orientation.signs 23 0x536153a83165ba61a361a195a954a94253a85398a2659254a3619361312093b8a685426521659864856496546154) = box30300_12_gram48_run0 :=
  box30300_12_gram48_run0_eq

private def box30300_12_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram48_run0 0 0 4 5 (86277496316780) false).map Grid.toRows)
private def box30300_12_gram48_left : Option (Grid 12) := box30300_12_gram48_leftRows.map Grid.ofRows
private theorem box30300_12_gram48_left_eq : splitChild? row30300Orientation.signs box30300_12_gram48_run0 0 0 4 5 (86277496316780) false = box30300_12_gram48_left := by decide +kernel

private def box30300_12_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram48_run0 0 0 4 5 (86277496316780) true).map Grid.toRows)
private def box30300_12_gram48_right : Option (Grid 12) := box30300_12_gram48_rightRows.map Grid.ofRows
private theorem box30300_12_gram48_right_eq : splitChild? row30300Orientation.signs box30300_12_gram48_run0 0 0 4 5 (86277496316780) true = box30300_12_gram48_right := by decide +kernel

private def box30300_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram48_left.bind (run row30300Orientation.signs 15 0x856353626352321063a8a36531655362321053a831a6a685216585646154))).map Grid.toRows)
private def box30300_12_gram49_run0 : Option (Grid 12) := box30300_12_gram49_run0Rows.map Grid.ofRows
private theorem box30300_12_gram49_run0_eq : (box30300_12_gram48_left.bind (run row30300Orientation.signs 15 0x856353626352321063a8a36531655362321053a831a6a685216585646154)) = box30300_12_gram49_run0 := by decide +kernel

private theorem box30300_12_gram49_run : box30300_12_gram48_left.bind (run row30300Orientation.signs 15 0x856353626352321063a8a36531655362321053a831a6a685216585646154) = box30300_12_gram49_run0 :=
  box30300_12_gram49_run0_eq

def box30300_12_gram49 : Tree 12 := .close 15 0x856353626352321063a8a36531655362321053a831a6a685216585646154
private theorem box30300_12_gram49_checked : box30300_12_gram49.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram48_left = true :=
  Tree.checkToFrom_close_eq box30300_12_gram49_run (by decide +kernel)

private def box30300_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram48_right.bind (run row30300Orientation.signs 32 0x80638043604343928092409243829032603263919051405193419231503150212130312032106398329893b7b3a73195b385a3658293ba7393824382536297323210639893b7b3a7b385a3654365316572a4938253629732ba61321063a872b674a59385a365316572a4b194925493825362321075ba53a8b598b29874a5a195a985a685b4657465826542653165216598648564a6549654a254925491546154))).map Grid.toRows)
private def box30300_12_gram50_run0 : Option (Grid 12) := box30300_12_gram50_run0Rows.map Grid.ofRows
private theorem box30300_12_gram50_run0_eq : (box30300_12_gram48_right.bind (run row30300Orientation.signs 32 0x80638043604343928092409243829032603263919051405193419231503150212130312032106398329893b7b3a73195b385a3658293ba7393824382536297323210639893b7b3a7b385a3654365316572a4938253629732ba61321063a872b674a59385a365316572a4b194925493825362321075ba53a8b598b29874a5a195a985a685b4657465826542653165216598648564a6549654a254925491546154)) = box30300_12_gram50_run0 := by decide +kernel

private def box30300_12_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram50_run0.bind (run row30300Orientation.signs 32 0x80638043604343928092409243829032603263919051405193419231503150212130312032106398329893b7b3a73195b385a3658293ba7393824382536297323210639893b7b3a7b385a3654365316572a4938253629732ba61321063a872b6))).map Grid.toRows)
private def box30300_12_gram50_run32 : Option (Grid 12) := box30300_12_gram50_run32Rows.map Grid.ofRows
private theorem box30300_12_gram50_run32_eq : (box30300_12_gram50_run0.bind (run row30300Orientation.signs 32 0x80638043604343928092409243829032603263919051405193419231503150212130312032106398329893b7b3a73195b385a3658293ba7393824382536297323210639893b7b3a7b385a3654365316572a4938253629732ba61321063a872b6)) = box30300_12_gram50_run32 := by decide +kernel

private def box30300_12_gram50_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram50_run32.bind (run row30300Orientation.signs 16 0x8063804360434392809240924382903260326391905140519341923150315021))).map Grid.toRows)
private def box30300_12_gram50_run64 : Option (Grid 12) := box30300_12_gram50_run64Rows.map Grid.ofRows
private theorem box30300_12_gram50_run64_eq : (box30300_12_gram50_run32.bind (run row30300Orientation.signs 16 0x8063804360434392809240924382903260326391905140519341923150315021)) = box30300_12_gram50_run64 := by decide +kernel

private theorem box30300_12_gram50_run : box30300_12_gram48_right.bind (run row30300Orientation.signs 80 0x80638043604343928092409243829032603263919051405193419231503150212130312032106398329893b7b3a73195b385a3658293ba7393824382536297323210639893b7b3a7b385a3654365316572a4938253629732ba61321063a872b674a59385a365316572a4b194925493825362321075ba53a8b598b29874a5a195a985a685b4657465826542653165216598648564a6549654a254925491546154) = box30300_12_gram50_run64 :=
  run_from_eq row30300Orientation.signs 32 48 0x80638043604343928092409243829032603263919051405193419231503150212130312032106398329893b7b3a73195b385a3658293ba7393824382536297323210639893b7b3a7b385a3654365316572a4938253629732ba61321063a872b674a59385a365316572a4b194925493825362321075ba53a8b598b29874a5a195a985a685b4657465826542653165216598648564a6549654a254925491546154 box30300_12_gram50_run0_eq (run_from_eq row30300Orientation.signs 32 16 0x80638043604343928092409243829032603263919051405193419231503150212130312032106398329893b7b3a73195b385a3658293ba7393824382536297323210639893b7b3a7b385a3654365316572a4938253629732ba61321063a872b6 box30300_12_gram50_run32_eq (box30300_12_gram50_run64_eq))

def box30300_12_gram50 : Tree 12 := .close 80 0x80638043604343928092409243829032603263919051405193419231503150212130312032106398329893b7b3a73195b385a3658293ba7393824382536297323210639893b7b3a7b385a3654365316572a4938253629732ba61321063a872b674a59385a365316572a4b194925493825362321075ba53a8b598b29874a5a195a985a685b4657465826542653165216598648564a6549654a254925491546154
private theorem box30300_12_gram50_checked : box30300_12_gram50.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram48_right = true :=
  Tree.checkToFrom_close_eq box30300_12_gram50_run (by decide +kernel)

def box30300_12_gram48 : Tree 12 := .split 23 0x536153a83165ba61a361a195a954a94253a85398a2659254a3619361312093b8a685426521659864856496546154 4 5 (86277496316780) box30300_12_gram49 box30300_12_gram50
private theorem box30300_12_gram48_checked : box30300_12_gram48.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram47_left = true :=
  Tree.checkToFrom_split_eq box30300_12_gram48_run box30300_12_gram48_left_eq box30300_12_gram48_right_eq box30300_12_gram49_checked box30300_12_gram50_checked

private def box30300_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram47_right.bind (run row30300Orientation.signs 5 0x8196b4658564a6549654))).map Grid.toRows)
private def box30300_12_gram51_run0 : Option (Grid 12) := box30300_12_gram51_run0Rows.map Grid.ofRows
private theorem box30300_12_gram51_run0_eq : (box30300_12_gram47_right.bind (run row30300Orientation.signs 5 0x8196b4658564a6549654)) = box30300_12_gram51_run0 := by decide +kernel

private theorem box30300_12_gram51_run : box30300_12_gram47_right.bind (run row30300Orientation.signs 5 0x8196b4658564a6549654) = box30300_12_gram51_run0 :=
  box30300_12_gram51_run0_eq

private def box30300_12_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram51_run0 0 0 4 5 (86277496316780) false).map Grid.toRows)
private def box30300_12_gram51_left : Option (Grid 12) := box30300_12_gram51_leftRows.map Grid.ofRows
private theorem box30300_12_gram51_left_eq : splitChild? row30300Orientation.signs box30300_12_gram51_run0 0 0 4 5 (86277496316780) false = box30300_12_gram51_left := by decide +kernel

private def box30300_12_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram51_run0 0 0 4 5 (86277496316780) true).map Grid.toRows)
private def box30300_12_gram51_right : Option (Grid 12) := box30300_12_gram51_rightRows.map Grid.ofRows
private theorem box30300_12_gram51_right_eq : splitChild? row30300Orientation.signs box30300_12_gram51_run0 0 0 4 5 (86277496316780) true = box30300_12_gram51_right := by decide +kernel

private def box30300_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram51_left.bind (run row30300Orientation.signs 24 0x63a8a365536232103165536153a853989254ba61a3619361312093b8a68542652165b194986485649654a15491546154))).map Grid.toRows)
private def box30300_12_gram52_run0 : Option (Grid 12) := box30300_12_gram52_run0Rows.map Grid.ofRows
private theorem box30300_12_gram52_run0_eq : (box30300_12_gram51_left.bind (run row30300Orientation.signs 24 0x63a8a365536232103165536153a853989254ba61a3619361312093b8a68542652165b194986485649654a15491546154)) = box30300_12_gram52_run0 := by decide +kernel

private theorem box30300_12_gram52_run : box30300_12_gram51_left.bind (run row30300Orientation.signs 24 0x63a8a365536232103165536153a853989254ba61a3619361312093b8a68542652165b194986485649654a15491546154) = box30300_12_gram52_run0 :=
  box30300_12_gram52_run0_eq

private def box30300_12_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram52_run0 0 0 5 6 (101743847743869) false).map Grid.toRows)
private def box30300_12_gram52_left : Option (Grid 12) := box30300_12_gram52_leftRows.map Grid.ofRows
private theorem box30300_12_gram52_left_eq : splitChild? row30300Orientation.signs box30300_12_gram52_run0 0 0 5 6 (101743847743869) false = box30300_12_gram52_left := by decide +kernel

private def box30300_12_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram52_run0 0 0 5 6 (101743847743869) true).map Grid.toRows)
private def box30300_12_gram52_right : Option (Grid 12) := box30300_12_gram52_rightRows.map Grid.ofRows
private theorem box30300_12_gram52_right_eq : splitChild? row30300Orientation.signs box30300_12_gram52_run0 0 0 5 6 (101743847743869) true = box30300_12_gram52_right := by decide +kernel

private def box30300_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram52_left.bind (run row30300Orientation.signs 9 0x856353626352321053a83165216585646154))).map Grid.toRows)
private def box30300_12_gram53_run0 : Option (Grid 12) := box30300_12_gram53_run0Rows.map Grid.ofRows
private theorem box30300_12_gram53_run0_eq : (box30300_12_gram52_left.bind (run row30300Orientation.signs 9 0x856353626352321053a83165216585646154)) = box30300_12_gram53_run0 := by decide +kernel

private theorem box30300_12_gram53_run : box30300_12_gram52_left.bind (run row30300Orientation.signs 9 0x856353626352321053a83165216585646154) = box30300_12_gram53_run0 :=
  box30300_12_gram53_run0_eq

def box30300_12_gram53 : Tree 12 := .close 9 0x856353626352321053a83165216585646154
private theorem box30300_12_gram53_checked : box30300_12_gram53.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram52_left = true :=
  Tree.checkToFrom_close_eq box30300_12_gram53_run (by decide +kernel)

private def box30300_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram52_right.bind (run row30300Orientation.signs 32 0x9321213031203298319893b7b3a797b5b385a36575a4925481547453438253627432ba61321075ba63a853a872a8b59872b6b896b296b286a68543857465a3654365a265826542653165216598648564a654965461545362))).map Grid.toRows)
private def box30300_12_gram54_run0 : Option (Grid 12) := box30300_12_gram54_run0Rows.map Grid.ofRows
private theorem box30300_12_gram54_run0_eq : (box30300_12_gram52_right.bind (run row30300Orientation.signs 32 0x9321213031203298319893b7b3a797b5b385a36575a4925481547453438253627432ba61321075ba63a853a872a8b59872b6b896b296b286a68543857465a3654365a265826542653165216598648564a654965461545362)) = box30300_12_gram54_run0 := by decide +kernel

private def box30300_12_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram54_run0.bind (run row30300Orientation.signs 12 0x9321213031203298319893b7b3a797b5b385a36575a49254))).map Grid.toRows)
private def box30300_12_gram54_run32 : Option (Grid 12) := box30300_12_gram54_run32Rows.map Grid.ofRows
private theorem box30300_12_gram54_run32_eq : (box30300_12_gram54_run0.bind (run row30300Orientation.signs 12 0x9321213031203298319893b7b3a797b5b385a36575a49254)) = box30300_12_gram54_run32 := by decide +kernel

private theorem box30300_12_gram54_run : box30300_12_gram52_right.bind (run row30300Orientation.signs 44 0x9321213031203298319893b7b3a797b5b385a36575a4925481547453438253627432ba61321075ba63a853a872a8b59872b6b896b296b286a68543857465a3654365a265826542653165216598648564a654965461545362) = box30300_12_gram54_run32 :=
  run_from_eq row30300Orientation.signs 32 12 0x9321213031203298319893b7b3a797b5b385a36575a4925481547453438253627432ba61321075ba63a853a872a8b59872b6b896b296b286a68543857465a3654365a265826542653165216598648564a654965461545362 box30300_12_gram54_run0_eq (box30300_12_gram54_run32_eq)

def box30300_12_gram54 : Tree 12 := .close 44 0x9321213031203298319893b7b3a797b5b385a36575a4925481547453438253627432ba61321075ba63a853a872a8b59872b6b896b296b286a68543857465a3654365a265826542653165216598648564a654965461545362
private theorem box30300_12_gram54_checked : box30300_12_gram54.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram52_right = true :=
  Tree.checkToFrom_close_eq box30300_12_gram54_run (by decide +kernel)

def box30300_12_gram52 : Tree 12 := .split 24 0x63a8a365536232103165536153a853989254ba61a3619361312093b8a68542652165b194986485649654a15491546154 5 6 (101743847743869) box30300_12_gram53 box30300_12_gram54
private theorem box30300_12_gram52_checked : box30300_12_gram52.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram51_left = true :=
  Tree.checkToFrom_split_eq box30300_12_gram52_run box30300_12_gram52_left_eq box30300_12_gram52_right_eq box30300_12_gram53_checked box30300_12_gram54_checked

private def box30300_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram51_right.bind (run row30300Orientation.signs 32 0xa361936163a8a36163a871a574656052a361a6b15021312075ba93b8a1952165b594b194b864a9546154ba61a941b465b19461849864a6549654a15491548154))).map Grid.toRows)
private def box30300_12_gram55_run0 : Option (Grid 12) := box30300_12_gram55_run0Rows.map Grid.ofRows
private theorem box30300_12_gram55_run0_eq : (box30300_12_gram51_right.bind (run row30300Orientation.signs 32 0xa361936163a8a36163a871a574656052a361a6b15021312075ba93b8a1952165b594b194b864a9546154ba61a941b465b19461849864a6549654a15491548154)) = box30300_12_gram55_run0 := by decide +kernel

private theorem box30300_12_gram55_run : box30300_12_gram51_right.bind (run row30300Orientation.signs 32 0xa361936163a8a36163a871a574656052a361a6b15021312075ba93b8a1952165b594b194b864a9546154ba61a941b465b19461849864a6549654a15491548154) = box30300_12_gram55_run0 :=
  box30300_12_gram55_run0_eq

private def box30300_12_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram55_run0 0 0 5 6 (101743847743869) false).map Grid.toRows)
private def box30300_12_gram55_left : Option (Grid 12) := box30300_12_gram55_leftRows.map Grid.ofRows
private theorem box30300_12_gram55_left_eq : splitChild? row30300Orientation.signs box30300_12_gram55_run0 0 0 5 6 (101743847743869) false = box30300_12_gram55_left := by decide +kernel

private def box30300_12_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram55_run0 0 0 5 6 (101743847743869) true).map Grid.toRows)
private def box30300_12_gram55_right : Option (Grid 12) := box30300_12_gram55_rightRows.map Grid.ofRows
private theorem box30300_12_gram55_right_eq : splitChild? row30300Orientation.signs box30300_12_gram55_run0 0 0 5 6 (101743847743869) true = box30300_12_gram55_right := by decide +kernel

private def box30300_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram55_left.bind (run row30300Orientation.signs 32 0x93b7b3a7b385a365938253626352973293613160321063a89385316572a4925460525042ba61a361536140515021312074b953a8b598539897b5a195a985a6857465a26582654265216575a49864856496546154))).map Grid.toRows)
private def box30300_12_gram56_run0 : Option (Grid 12) := box30300_12_gram56_run0Rows.map Grid.ofRows
private theorem box30300_12_gram56_run0_eq : (box30300_12_gram55_left.bind (run row30300Orientation.signs 32 0x93b7b3a7b385a365938253626352973293613160321063a89385316572a4925460525042ba61a361536140515021312074b953a8b598539897b5a195a985a6857465a26582654265216575a49864856496546154)) = box30300_12_gram56_run0 := by decide +kernel

private def box30300_12_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram56_run0.bind (run row30300Orientation.signs 10 0x93b7b3a7b385a365938253626352973293613160))).map Grid.toRows)
private def box30300_12_gram56_run32 : Option (Grid 12) := box30300_12_gram56_run32Rows.map Grid.ofRows
private theorem box30300_12_gram56_run32_eq : (box30300_12_gram56_run0.bind (run row30300Orientation.signs 10 0x93b7b3a7b385a365938253626352973293613160)) = box30300_12_gram56_run32 := by decide +kernel

private theorem box30300_12_gram56_run : box30300_12_gram55_left.bind (run row30300Orientation.signs 42 0x93b7b3a7b385a365938253626352973293613160321063a89385316572a4925460525042ba61a361536140515021312074b953a8b598539897b5a195a985a6857465a26582654265216575a49864856496546154) = box30300_12_gram56_run32 :=
  run_from_eq row30300Orientation.signs 32 10 0x93b7b3a7b385a365938253626352973293613160321063a89385316572a4925460525042ba61a361536140515021312074b953a8b598539897b5a195a985a6857465a26582654265216575a49864856496546154 box30300_12_gram56_run0_eq (box30300_12_gram56_run32_eq)

def box30300_12_gram56 : Tree 12 := .close 42 0x93b7b3a7b385a365938253626352973293613160321063a89385316572a4925460525042ba61a361536140515021312074b953a8b598539897b5a195a985a6857465a26582654265216575a49864856496546154
private theorem box30300_12_gram56_checked : box30300_12_gram56.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram55_left = true :=
  Tree.checkToFrom_close_eq box30300_12_gram56_run (by decide +kernel)

private def box30300_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram55_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7b385a36597635362973276a193613160321063a893b73196b37671a5b38572a453626052a6b15061329075ba74b963a893b7b37697b5b385a26575a4b594b194925481546052a6b176a1ba61a36193615361905150215360316075ba63a853a8b5985398b465746582654265b165216575a498648564a6549654615460525061))).map Grid.toRows)
private def box30300_12_gram57_run0 : Option (Grid 12) := box30300_12_gram57_run0Rows.map Grid.ofRows
private theorem box30300_12_gram57_run0_eq : (box30300_12_gram55_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7b385a36597635362973276a193613160321063a893b73196b37671a5b38572a453626052a6b15061329075ba74b963a893b7b37697b5b385a26575a4b594b194925481546052a6b176a1ba61a36193615361905150215360316075ba63a853a8b5985398b465746582654265b165216575a498648564a6549654615460525061)) = box30300_12_gram57_run0 := by decide +kernel

private def box30300_12_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram57_run0.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7b385a36597635362973276a193613160321063a893b73196b37671a5b38572a453626052a6b15061329075ba74b963a893b7b37697b5b385a26575a4b594b194))).map Grid.toRows)
private def box30300_12_gram57_run32 : Option (Grid 12) := box30300_12_gram57_run32Rows.map Grid.ofRows
private theorem box30300_12_gram57_run32_eq : (box30300_12_gram57_run0.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7b385a36597635362973276a193613160321063a893b73196b37671a5b38572a453626052a6b15061329075ba74b963a893b7b37697b5b385a26575a4b594b194)) = box30300_12_gram57_run32 := by decide +kernel

private def box30300_12_gram57_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram57_run32.bind (run row30300Orientation.signs 5 0x32103298319893b7b3a7))).map Grid.toRows)
private def box30300_12_gram57_run64 : Option (Grid 12) := box30300_12_gram57_run64Rows.map Grid.ofRows
private theorem box30300_12_gram57_run64_eq : (box30300_12_gram57_run32.bind (run row30300Orientation.signs 5 0x32103298319893b7b3a7)) = box30300_12_gram57_run64 := by decide +kernel

private theorem box30300_12_gram57_run : box30300_12_gram55_right.bind (run row30300Orientation.signs 69 0x32103298319893b7b3a7b385a36597635362973276a193613160321063a893b73196b37671a5b38572a453626052a6b15061329075ba74b963a893b7b37697b5b385a26575a4b594b194925481546052a6b176a1ba61a36193615361905150215360316075ba63a853a8b5985398b465746582654265b165216575a498648564a6549654615460525061) = box30300_12_gram57_run64 :=
  run_from_eq row30300Orientation.signs 32 37 0x32103298319893b7b3a7b385a36597635362973276a193613160321063a893b73196b37671a5b38572a453626052a6b15061329075ba74b963a893b7b37697b5b385a26575a4b594b194925481546052a6b176a1ba61a36193615361905150215360316075ba63a853a8b5985398b465746582654265b165216575a498648564a6549654615460525061 box30300_12_gram57_run0_eq (run_from_eq row30300Orientation.signs 32 5 0x32103298319893b7b3a7b385a36597635362973276a193613160321063a893b73196b37671a5b38572a453626052a6b15061329075ba74b963a893b7b37697b5b385a26575a4b594b194 box30300_12_gram57_run32_eq (box30300_12_gram57_run64_eq))

def box30300_12_gram57 : Tree 12 := .close 69 0x32103298319893b7b3a7b385a36597635362973276a193613160321063a893b73196b37671a5b38572a453626052a6b15061329075ba74b963a893b7b37697b5b385a26575a4b594b194925481546052a6b176a1ba61a36193615361905150215360316075ba63a853a8b5985398b465746582654265b165216575a498648564a6549654615460525061
private theorem box30300_12_gram57_checked : box30300_12_gram57.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram55_right = true :=
  Tree.checkToFrom_close_eq box30300_12_gram57_run (by decide +kernel)

def box30300_12_gram55 : Tree 12 := .split 32 0xa361936163a8a36163a871a574656052a361a6b15021312075ba93b8a1952165b594b194b864a9546154ba61a941b465b19461849864a6549654a15491548154 5 6 (101743847743869) box30300_12_gram56 box30300_12_gram57
private theorem box30300_12_gram55_checked : box30300_12_gram55.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram51_right = true :=
  Tree.checkToFrom_split_eq box30300_12_gram55_run box30300_12_gram55_left_eq box30300_12_gram55_right_eq box30300_12_gram56_checked box30300_12_gram57_checked

def box30300_12_gram51 : Tree 12 := .split 5 0x8196b4658564a6549654 4 5 (86277496316780) box30300_12_gram52 box30300_12_gram55
private theorem box30300_12_gram51_checked : box30300_12_gram51.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram47_right = true :=
  Tree.checkToFrom_split_eq box30300_12_gram51_run box30300_12_gram51_left_eq box30300_12_gram51_right_eq box30300_12_gram52_checked box30300_12_gram55_checked

def box30300_12_gram47 : Tree 12 := .split 4 0xb1942194a6549154 5 6 (96733468659908) box30300_12_gram48 box30300_12_gram51
private theorem box30300_12_gram47_checked : box30300_12_gram47.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram39_right = true :=
  Tree.checkToFrom_split_eq box30300_12_gram47_run box30300_12_gram47_left_eq box30300_12_gram47_right_eq box30300_12_gram48_checked box30300_12_gram51_checked

def box30300_12_gram39 : Tree 12 := .split 0 0x0 4 5 (80851193150205) box30300_12_gram40 box30300_12_gram47
private theorem box30300_12_gram39_checked : box30300_12_gram39.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram29_right = true :=
  Tree.checkToFrom_split_eq box30300_12_gram39_run box30300_12_gram39_left_eq box30300_12_gram39_right_eq box30300_12_gram40_checked box30300_12_gram47_checked

def box30300_12_gram29 : Tree 12 := .split 1 0x9154 5 6 (86712710491987) box30300_12_gram30 box30300_12_gram39
theorem box30300_12_gram29_checked : box30300_12_gram29.checkToFrom row30300Orientation.signs (fun _ => false) box30300_12_gram28_left = true :=
  Tree.checkToFrom_split_eq box30300_12_gram29_run box30300_12_gram29_left_eq box30300_12_gram29_right_eq box30300_12_gram30_checked box30300_12_gram39_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
