module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box13.Bounds

/-! # Gram checks for row 30300 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30300_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram31_left.bind (run row30300Orientation.signs 2 0x21944265))).map Grid.toRows)
private def box30300_13_gram32_run0 : Option (Grid 12) := box30300_13_gram32_run0Rows.map Grid.ofRows
private theorem box30300_13_gram32_run0_eq : (box30300_13_gram31_left.bind (run row30300Orientation.signs 2 0x21944265)) = box30300_13_gram32_run0 := by decide +kernel

private theorem box30300_13_gram32_run : box30300_13_gram31_left.bind (run row30300Orientation.signs 2 0x21944265) = box30300_13_gram32_run0 :=
  box30300_13_gram32_run0_eq

private def box30300_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram32_run0 0 0 4 5 (81014471149383) false).map Grid.toRows)
private def box30300_13_gram32_left : Option (Grid 12) := box30300_13_gram32_leftRows.map Grid.ofRows
private theorem box30300_13_gram32_left_eq : splitChild? row30300Orientation.signs box30300_13_gram32_run0 0 0 4 5 (81014471149383) false = box30300_13_gram32_left := by decide +kernel

private def box30300_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram32_run0 0 0 4 5 (81014471149383) true).map Grid.toRows)
private def box30300_13_gram32_right : Option (Grid 12) := box30300_13_gram32_rightRows.map Grid.ofRows
private theorem box30300_13_gram32_right_eq : splitChild? row30300Orientation.signs box30300_13_gram32_run0 0 0 4 5 (81014471149383) true = box30300_13_gram32_right := by decide +kernel

private def box30300_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram32_left.bind (run row30300Orientation.signs 10 0xa361312053a8a3615386a6852165856491546154))).map Grid.toRows)
private def box30300_13_gram33_run0 : Option (Grid 12) := box30300_13_gram33_run0Rows.map Grid.ofRows
private theorem box30300_13_gram33_run0_eq : (box30300_13_gram32_left.bind (run row30300Orientation.signs 10 0xa361312053a8a3615386a6852165856491546154)) = box30300_13_gram33_run0 := by decide +kernel

private theorem box30300_13_gram33_run : box30300_13_gram32_left.bind (run row30300Orientation.signs 10 0xa361312053a8a3615386a6852165856491546154) = box30300_13_gram33_run0 :=
  box30300_13_gram33_run0_eq

private def box30300_13_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram33_run0 0 0 5 6 (77190052702837) false).map Grid.toRows)
private def box30300_13_gram33_left : Option (Grid 12) := box30300_13_gram33_leftRows.map Grid.ofRows
private theorem box30300_13_gram33_left_eq : splitChild? row30300Orientation.signs box30300_13_gram33_run0 0 0 5 6 (77190052702837) false = box30300_13_gram33_left := by decide +kernel

private def box30300_13_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram33_run0 0 0 5 6 (77190052702837) true).map Grid.toRows)
private def box30300_13_gram33_right : Option (Grid 12) := box30300_13_gram33_rightRows.map Grid.ofRows
private theorem box30300_13_gram33_right_eq : splitChild? row30300Orientation.signs box30300_13_gram33_run0 0 0 5 6 (77190052702837) true = box30300_13_gram33_right := by decide +kernel

private def box30300_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram33_left.bind (run row30300Orientation.signs 32 0x51b9b598b198b896986496b3b563b16363b19361b3a7ba73b163ba61b36193b8a3b7b3a7a365ba73b1635362ba61b3613210b198b3a7a195a3653165a9548154ba615361312053a8b198a6858165316521656194a96498648564a6549654))).map Grid.toRows)
private def box30300_13_gram34_run0 : Option (Grid 12) := box30300_13_gram34_run0Rows.map Grid.ofRows
private theorem box30300_13_gram34_run0_eq : (box30300_13_gram33_left.bind (run row30300Orientation.signs 32 0x51b9b598b198b896986496b3b563b16363b19361b3a7ba73b163ba61b36193b8a3b7b3a7a365ba73b1635362ba61b3613210b198b3a7a195a3653165a9548154ba615361312053a8b198a6858165316521656194a96498648564a6549654)) = box30300_13_gram34_run0 := by decide +kernel

private def box30300_13_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram34_run0.bind (run row30300Orientation.signs 15 0x51b9b598b198b896986496b3b563b16363b19361b3a7ba73b163ba61b361))).map Grid.toRows)
private def box30300_13_gram34_run32 : Option (Grid 12) := box30300_13_gram34_run32Rows.map Grid.ofRows
private theorem box30300_13_gram34_run32_eq : (box30300_13_gram34_run0.bind (run row30300Orientation.signs 15 0x51b9b598b198b896986496b3b563b16363b19361b3a7ba73b163ba61b361)) = box30300_13_gram34_run32 := by decide +kernel

private theorem box30300_13_gram34_run : box30300_13_gram33_left.bind (run row30300Orientation.signs 47 0x51b9b598b198b896986496b3b563b16363b19361b3a7ba73b163ba61b36193b8a3b7b3a7a365ba73b1635362ba61b3613210b198b3a7a195a3653165a9548154ba615361312053a8b198a6858165316521656194a96498648564a6549654) = box30300_13_gram34_run32 :=
  run_from_eq row30300Orientation.signs 32 15 0x51b9b598b198b896986496b3b563b16363b19361b3a7ba73b163ba61b36193b8a3b7b3a7a365ba73b1635362ba61b3613210b198b3a7a195a3653165a9548154ba615361312053a8b198a6858165316521656194a96498648564a6549654 box30300_13_gram34_run0_eq (box30300_13_gram34_run32_eq)

def box30300_13_gram34 : Tree 12 := .close 47 0x51b9b598b198b896986496b3b563b16363b19361b3a7ba73b163ba61b36193b8a3b7b3a7a365ba73b1635362ba61b3613210b198b3a7a195a3653165a9548154ba615361312053a8b198a6858165316521656194a96498648564a6549654
private theorem box30300_13_gram34_checked : box30300_13_gram34.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram33_left = true :=
  Tree.checkToFrom_close_eq box30300_13_gram34_run (by decide +kernel)

private def box30300_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram33_right.bind (run row30300Orientation.signs 23 0xb3a7a3655362ba613210b198a1953165a9548154a9615361312053a88196a68531652165619498648564a6549654))).map Grid.toRows)
private def box30300_13_gram35_run0 : Option (Grid 12) := box30300_13_gram35_run0Rows.map Grid.ofRows
private theorem box30300_13_gram35_run0_eq : (box30300_13_gram33_right.bind (run row30300Orientation.signs 23 0xb3a7a3655362ba613210b198a1953165a9548154a9615361312053a88196a68531652165619498648564a6549654)) = box30300_13_gram35_run0 := by decide +kernel

private theorem box30300_13_gram35_run : box30300_13_gram33_right.bind (run row30300Orientation.signs 23 0xb3a7a3655362ba613210b198a1953165a9548154a9615361312053a88196a68531652165619498648564a6549654) = box30300_13_gram35_run0 :=
  box30300_13_gram35_run0_eq

private def box30300_13_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram35_run0 0 0 4 5 (75681253244677) false).map Grid.toRows)
private def box30300_13_gram35_left : Option (Grid 12) := box30300_13_gram35_leftRows.map Grid.ofRows
private theorem box30300_13_gram35_left_eq : splitChild? row30300Orientation.signs box30300_13_gram35_run0 0 0 4 5 (75681253244677) false = box30300_13_gram35_left := by decide +kernel

private def box30300_13_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram35_run0 0 0 4 5 (75681253244677) true).map Grid.toRows)
private def box30300_13_gram35_right : Option (Grid 12) := box30300_13_gram35_rightRows.map Grid.ofRows
private theorem box30300_13_gram35_right_eq : splitChild? row30300Orientation.signs box30300_13_gram35_run0 0 0 4 5 (75681253244677) true = box30300_13_gram35_right := by decide +kernel

private def box30300_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram35_left.bind (run row30300Orientation.signs 16 0xa3b7a3655362ba61b3613120321031a6b196a195a685216561948564a9549654))).map Grid.toRows)
private def box30300_13_gram36_run0 : Option (Grid 12) := box30300_13_gram36_run0Rows.map Grid.ofRows
private theorem box30300_13_gram36_run0_eq : (box30300_13_gram35_left.bind (run row30300Orientation.signs 16 0xa3b7a3655362ba61b3613120321031a6b196a195a685216561948564a9549654)) = box30300_13_gram36_run0 := by decide +kernel

private theorem box30300_13_gram36_run : box30300_13_gram35_left.bind (run row30300Orientation.signs 16 0xa3b7a3655362ba61b3613120321031a6b196a195a685216561948564a9549654) = box30300_13_gram36_run0 :=
  box30300_13_gram36_run0_eq

def box30300_13_gram36 : Tree 12 := .close 16 0xa3b7a3655362ba61b3613120321031a6b196a195a685216561948564a9549654
private theorem box30300_13_gram36_checked : box30300_13_gram36.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram35_left = true :=
  Tree.checkToFrom_close_eq box30300_13_gram36_run (by decide +kernel)

private def box30300_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram35_right.bind (run row30300Orientation.signs 28 0xa3b7b39693866385a365938253626352ba619361321053a893b6b196a195a985a68582653165216598648564a954a6549654925491546154))).map Grid.toRows)
private def box30300_13_gram37_run0 : Option (Grid 12) := box30300_13_gram37_run0Rows.map Grid.ofRows
private theorem box30300_13_gram37_run0_eq : (box30300_13_gram35_right.bind (run row30300Orientation.signs 28 0xa3b7b39693866385a365938253626352ba619361321053a893b6b196a195a985a68582653165216598648564a954a6549654925491546154)) = box30300_13_gram37_run0 := by decide +kernel

private theorem box30300_13_gram37_run : box30300_13_gram35_right.bind (run row30300Orientation.signs 28 0xa3b7b39693866385a365938253626352ba619361321053a893b6b196a195a985a68582653165216598648564a954a6549654925491546154) = box30300_13_gram37_run0 :=
  box30300_13_gram37_run0_eq

def box30300_13_gram37 : Tree 12 := .close 28 0xa3b7b39693866385a365938253626352ba619361321053a893b6b196a195a985a68582653165216598648564a954a6549654925491546154
private theorem box30300_13_gram37_checked : box30300_13_gram37.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram35_right = true :=
  Tree.checkToFrom_close_eq box30300_13_gram37_run (by decide +kernel)

def box30300_13_gram35 : Tree 12 := .split 23 0xb3a7a3655362ba613210b198a1953165a9548154a9615361312053a88196a68531652165619498648564a6549654 4 5 (75681253244677) box30300_13_gram36 box30300_13_gram37
private theorem box30300_13_gram35_checked : box30300_13_gram35.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram33_right = true :=
  Tree.checkToFrom_split_eq box30300_13_gram35_run box30300_13_gram35_left_eq box30300_13_gram35_right_eq box30300_13_gram36_checked box30300_13_gram37_checked

def box30300_13_gram33 : Tree 12 := .split 10 0xa361312053a8a3615386a6852165856491546154 5 6 (77190052702837) box30300_13_gram34 box30300_13_gram35
private theorem box30300_13_gram33_checked : box30300_13_gram33.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram32_left = true :=
  Tree.checkToFrom_split_eq box30300_13_gram33_run box30300_13_gram33_left_eq box30300_13_gram33_right_eq box30300_13_gram34_checked box30300_13_gram35_checked

private def box30300_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram32_right.bind (run row30300Orientation.signs 1 0x9154))).map Grid.toRows)
private def box30300_13_gram38_run0 : Option (Grid 12) := box30300_13_gram38_run0Rows.map Grid.ofRows
private theorem box30300_13_gram38_run0_eq : (box30300_13_gram32_right.bind (run row30300Orientation.signs 1 0x9154)) = box30300_13_gram38_run0 := by decide +kernel

private theorem box30300_13_gram38_run : box30300_13_gram32_right.bind (run row30300Orientation.signs 1 0x9154) = box30300_13_gram38_run0 :=
  box30300_13_gram38_run0_eq

private def box30300_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram38_run0 0 0 5 6 (77190052702837) false).map Grid.toRows)
private def box30300_13_gram38_left : Option (Grid 12) := box30300_13_gram38_leftRows.map Grid.ofRows
private theorem box30300_13_gram38_left_eq : splitChild? row30300Orientation.signs box30300_13_gram38_run0 0 0 5 6 (77190052702837) false = box30300_13_gram38_left := by decide +kernel

private def box30300_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram38_run0 0 0 5 6 (77190052702837) true).map Grid.toRows)
private def box30300_13_gram38_right : Option (Grid 12) := box30300_13_gram38_rightRows.map Grid.ofRows
private theorem box30300_13_gram38_right_eq : splitChild? row30300Orientation.signs box30300_13_gram38_run0 0 0 5 6 (77190052702837) true = box30300_13_gram38_right := by decide +kernel

private def box30300_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram38_left.bind (run row30300Orientation.signs 10 0x536153a8a961a3613120a6852165619485649654))).map Grid.toRows)
private def box30300_13_gram39_run0 : Option (Grid 12) := box30300_13_gram39_run0Rows.map Grid.ofRows
private theorem box30300_13_gram39_run0_eq : (box30300_13_gram38_left.bind (run row30300Orientation.signs 10 0x536153a8a961a3613120a6852165619485649654)) = box30300_13_gram39_run0 := by decide +kernel

private theorem box30300_13_gram39_run : box30300_13_gram38_left.bind (run row30300Orientation.signs 10 0x536153a8a961a3613120a6852165619485649654) = box30300_13_gram39_run0 :=
  box30300_13_gram39_run0_eq

private def box30300_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram39_run0 0 0 4 5 (86347689054088) false).map Grid.toRows)
private def box30300_13_gram39_left : Option (Grid 12) := box30300_13_gram39_leftRows.map Grid.ofRows
private theorem box30300_13_gram39_left_eq : splitChild? row30300Orientation.signs box30300_13_gram39_run0 0 0 4 5 (86347689054088) false = box30300_13_gram39_left := by decide +kernel

private def box30300_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram39_run0 0 0 4 5 (86347689054088) true).map Grid.toRows)
private def box30300_13_gram39_right : Option (Grid 12) := box30300_13_gram39_rightRows.map Grid.ofRows
private theorem box30300_13_gram39_right_eq : splitChild? row30300Orientation.signs box30300_13_gram39_run0 0 0 4 5 (86347689054088) true = box30300_13_gram39_right := by decide +kernel

private def box30300_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram39_left.bind (run row30300Orientation.signs 18 0xa3b7a3655362ba61b36131203210b196a195a985a6853165216561949864856496549154))).map Grid.toRows)
private def box30300_13_gram40_run0 : Option (Grid 12) := box30300_13_gram40_run0Rows.map Grid.ofRows
private theorem box30300_13_gram40_run0_eq : (box30300_13_gram39_left.bind (run row30300Orientation.signs 18 0xa3b7a3655362ba61b36131203210b196a195a985a6853165216561949864856496549154)) = box30300_13_gram40_run0 := by decide +kernel

private theorem box30300_13_gram40_run : box30300_13_gram39_left.bind (run row30300Orientation.signs 18 0xa3b7a3655362ba61b36131203210b196a195a985a6853165216561949864856496549154) = box30300_13_gram40_run0 :=
  box30300_13_gram40_run0_eq

def box30300_13_gram40 : Tree 12 := .close 18 0xa3b7a3655362ba61b36131203210b196a195a985a6853165216561949864856496549154
private theorem box30300_13_gram40_checked : box30300_13_gram40.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram39_left = true :=
  Tree.checkToFrom_close_eq box30300_13_gram40_run (by decide +kernel)

private def box30300_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram39_right.bind (run row30300Orientation.signs 17 0xa3b7ba61b361a3613120b196a195a985a68531652165619498648564a95496549154))).map Grid.toRows)
private def box30300_13_gram41_run0 : Option (Grid 12) := box30300_13_gram41_run0Rows.map Grid.ofRows
private theorem box30300_13_gram41_run0_eq : (box30300_13_gram39_right.bind (run row30300Orientation.signs 17 0xa3b7ba61b361a3613120b196a195a985a68531652165619498648564a95496549154)) = box30300_13_gram41_run0 := by decide +kernel

private theorem box30300_13_gram41_run : box30300_13_gram39_right.bind (run row30300Orientation.signs 17 0xa3b7ba61b361a3613120b196a195a985a68531652165619498648564a95496549154) = box30300_13_gram41_run0 :=
  box30300_13_gram41_run0_eq

def box30300_13_gram41 : Tree 12 := .close 17 0xa3b7ba61b361a3613120b196a195a985a68531652165619498648564a95496549154
private theorem box30300_13_gram41_checked : box30300_13_gram41.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram39_right = true :=
  Tree.checkToFrom_close_eq box30300_13_gram41_run (by decide +kernel)

def box30300_13_gram39 : Tree 12 := .split 10 0x536153a8a961a3613120a6852165619485649654 4 5 (86347689054088) box30300_13_gram40 box30300_13_gram41
private theorem box30300_13_gram39_checked : box30300_13_gram39.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram38_left = true :=
  Tree.checkToFrom_split_eq box30300_13_gram39_run box30300_13_gram39_left_eq box30300_13_gram39_right_eq box30300_13_gram40_checked box30300_13_gram41_checked

private def box30300_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram38_right.bind (run row30300Orientation.signs 17 0x53a85398a961a3619361312093b8a68574654265b165216598648564a65496546154))).map Grid.toRows)
private def box30300_13_gram42_run0 : Option (Grid 12) := box30300_13_gram42_run0Rows.map Grid.ofRows
private theorem box30300_13_gram42_run0_eq : (box30300_13_gram38_right.bind (run row30300Orientation.signs 17 0x53a85398a961a3619361312093b8a68574654265b165216598648564a65496546154)) = box30300_13_gram42_run0 := by decide +kernel

private theorem box30300_13_gram42_run : box30300_13_gram38_right.bind (run row30300Orientation.signs 17 0x53a85398a961a3619361312093b8a68574654265b165216598648564a65496546154) = box30300_13_gram42_run0 :=
  box30300_13_gram42_run0_eq

private def box30300_13_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram42_run0 0 0 4 5 (86347689054088) false).map Grid.toRows)
private def box30300_13_gram42_left : Option (Grid 12) := box30300_13_gram42_leftRows.map Grid.ofRows
private theorem box30300_13_gram42_left_eq : splitChild? row30300Orientation.signs box30300_13_gram42_run0 0 0 4 5 (86347689054088) false = box30300_13_gram42_left := by decide +kernel

private def box30300_13_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram42_run0 0 0 4 5 (86347689054088) true).map Grid.toRows)
private def box30300_13_gram42_right : Option (Grid 12) := box30300_13_gram42_rightRows.map Grid.ofRows
private theorem box30300_13_gram42_right_eq : splitChild? row30300Orientation.signs box30300_13_gram42_run0 0 0 4 5 (86347689054088) true = box30300_13_gram42_right := by decide +kernel

private def box30300_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram42_left.bind (run row30300Orientation.signs 26 0x63b993b8b3a793856385a36593825362ba61b361321053a831a6b196a195a985a6858265216598648564a9549654925491546154))).map Grid.toRows)
private def box30300_13_gram43_run0 : Option (Grid 12) := box30300_13_gram43_run0Rows.map Grid.ofRows
private theorem box30300_13_gram43_run0_eq : (box30300_13_gram42_left.bind (run row30300Orientation.signs 26 0x63b993b8b3a793856385a36593825362ba61b361321053a831a6b196a195a985a6858265216598648564a9549654925491546154)) = box30300_13_gram43_run0 := by decide +kernel

private theorem box30300_13_gram43_run : box30300_13_gram42_left.bind (run row30300Orientation.signs 26 0x63b993b8b3a793856385a36593825362ba61b361321053a831a6b196a195a985a6858265216598648564a9549654925491546154) = box30300_13_gram43_run0 :=
  box30300_13_gram43_run0_eq

def box30300_13_gram43 : Tree 12 := .close 26 0x63b993b8b3a793856385a36593825362ba61b361321053a831a6b196a195a985a6858265216598648564a9549654925491546154
private theorem box30300_13_gram43_checked : box30300_13_gram43.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram42_left = true :=
  Tree.checkToFrom_close_eq box30300_13_gram43_run (by decide +kernel)

private def box30300_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram42_right.bind (run row30300Orientation.signs 32 0x9832321093b831b893b7b3a7925481549732ba61b361a361936131203210b1968196a195a985a6859385826542653165216572a4619498648564a954a6549654a25492549154))).map Grid.toRows)
private def box30300_13_gram44_run0 : Option (Grid 12) := box30300_13_gram44_run0Rows.map Grid.ofRows
private theorem box30300_13_gram44_run0_eq : (box30300_13_gram42_right.bind (run row30300Orientation.signs 32 0x9832321093b831b893b7b3a7925481549732ba61b361a361936131203210b1968196a195a985a6859385826542653165216572a4619498648564a954a6549654a25492549154)) = box30300_13_gram44_run0 := by decide +kernel

private def box30300_13_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram44_run0.bind (run row30300Orientation.signs 3 0x9832321093b8))).map Grid.toRows)
private def box30300_13_gram44_run32 : Option (Grid 12) := box30300_13_gram44_run32Rows.map Grid.ofRows
private theorem box30300_13_gram44_run32_eq : (box30300_13_gram44_run0.bind (run row30300Orientation.signs 3 0x9832321093b8)) = box30300_13_gram44_run32 := by decide +kernel

private theorem box30300_13_gram44_run : box30300_13_gram42_right.bind (run row30300Orientation.signs 35 0x9832321093b831b893b7b3a7925481549732ba61b361a361936131203210b1968196a195a985a6859385826542653165216572a4619498648564a954a6549654a25492549154) = box30300_13_gram44_run32 :=
  run_from_eq row30300Orientation.signs 32 3 0x9832321093b831b893b7b3a7925481549732ba61b361a361936131203210b1968196a195a985a6859385826542653165216572a4619498648564a954a6549654a25492549154 box30300_13_gram44_run0_eq (box30300_13_gram44_run32_eq)

def box30300_13_gram44 : Tree 12 := .close 35 0x9832321093b831b893b7b3a7925481549732ba61b361a361936131203210b1968196a195a985a6859385826542653165216572a4619498648564a954a6549654a25492549154
private theorem box30300_13_gram44_checked : box30300_13_gram44.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram42_right = true :=
  Tree.checkToFrom_close_eq box30300_13_gram44_run (by decide +kernel)

def box30300_13_gram42 : Tree 12 := .split 17 0x53a85398a961a3619361312093b8a68574654265b165216598648564a65496546154 4 5 (86347689054088) box30300_13_gram43 box30300_13_gram44
private theorem box30300_13_gram42_checked : box30300_13_gram42.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram38_right = true :=
  Tree.checkToFrom_split_eq box30300_13_gram42_run box30300_13_gram42_left_eq box30300_13_gram42_right_eq box30300_13_gram43_checked box30300_13_gram44_checked

def box30300_13_gram38 : Tree 12 := .split 1 0x9154 5 6 (77190052702837) box30300_13_gram39 box30300_13_gram42
private theorem box30300_13_gram38_checked : box30300_13_gram38.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram32_right = true :=
  Tree.checkToFrom_split_eq box30300_13_gram38_run box30300_13_gram38_left_eq box30300_13_gram38_right_eq box30300_13_gram39_checked box30300_13_gram42_checked

def box30300_13_gram32 : Tree 12 := .split 2 0x21944265 4 5 (81014471149383) box30300_13_gram33 box30300_13_gram38
theorem box30300_13_gram32_checked : box30300_13_gram32.checkToFrom row30300Orientation.signs (fun _ => false) box30300_13_gram31_left = true :=
  Tree.checkToFrom_split_eq box30300_13_gram32_run box30300_13_gram32_left_eq box30300_13_gram32_right_eq box30300_13_gram33_checked box30300_13_gram38_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
