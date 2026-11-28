module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box13.Bounds

/-! # Gram checks for row 27689 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27689_13_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram0_right.bind (run row27689Orientation.signs 8 0x21303210213032102130b39770933271))).map Grid.toRows)
private def box27689_13_gram112_run0 : Option (Grid 12) := box27689_13_gram112_run0Rows.map Grid.ofRows
private theorem box27689_13_gram112_run0_eq : (box27689_13_gram0_right.bind (run row27689Orientation.signs 8 0x21303210213032102130b39770933271)) = box27689_13_gram112_run0 := by decide +kernel

private theorem box27689_13_gram112_run : box27689_13_gram0_right.bind (run row27689Orientation.signs 8 0x21303210213032102130b39770933271) = box27689_13_gram112_run0 :=
  box27689_13_gram112_run0_eq

private def box27689_13_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram112_run0 0 0 3 7 (164640929912196) false).map Grid.toRows)
private def box27689_13_gram112_left : Option (Grid 12) := box27689_13_gram112_leftRows.map Grid.ofRows
private theorem box27689_13_gram112_left_eq : splitChild? row27689Orientation.signs box27689_13_gram112_run0 0 0 3 7 (164640929912196) false = box27689_13_gram112_left := by decide +kernel

private def box27689_13_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram112_run0 0 0 3 7 (164640929912196) true).map Grid.toRows)
private def box27689_13_gram112_right : Option (Grid 12) := box27689_13_gram112_rightRows.map Grid.ofRows
private theorem box27689_13_gram112_right_eq : splitChild? row27689Orientation.signs box27689_13_gram112_run0 0 0 3 7 (164640929912196) true = box27689_13_gram112_right := by decide +kernel

private def box27689_13_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram112_left.bind (run row27689Orientation.signs 1 0xa387))).map Grid.toRows)
private def box27689_13_gram113_run0 : Option (Grid 12) := box27689_13_gram113_run0Rows.map Grid.ofRows
private theorem box27689_13_gram113_run0_eq : (box27689_13_gram112_left.bind (run row27689Orientation.signs 1 0xa387)) = box27689_13_gram113_run0 := by decide +kernel

private theorem box27689_13_gram113_run : box27689_13_gram112_left.bind (run row27689Orientation.signs 1 0xa387) = box27689_13_gram113_run0 :=
  box27689_13_gram113_run0_eq

private def box27689_13_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram113_run0 0 0 1 7 (-70027514773737) false).map Grid.toRows)
private def box27689_13_gram113_left : Option (Grid 12) := box27689_13_gram113_leftRows.map Grid.ofRows
private theorem box27689_13_gram113_left_eq : splitChild? row27689Orientation.signs box27689_13_gram113_run0 0 0 1 7 (-70027514773737) false = box27689_13_gram113_left := by decide +kernel

private def box27689_13_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram113_run0 0 0 1 7 (-70027514773737) true).map Grid.toRows)
private def box27689_13_gram113_right : Option (Grid 12) := box27689_13_gram113_rightRows.map Grid.ofRows
private theorem box27689_13_gram113_right_eq : splitChild? row27689Orientation.signs box27689_13_gram113_run0 0 0 1 7 (-70027514773737) true = box27689_13_gram113_right := by decide +kernel

private def box27689_13_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram113_left.bind (run row27689Orientation.signs 4 0x207575a352a37531))).map Grid.toRows)
private def box27689_13_gram114_run0 : Option (Grid 12) := box27689_13_gram114_run0Rows.map Grid.ofRows
private theorem box27689_13_gram114_run0_eq : (box27689_13_gram113_left.bind (run row27689Orientation.signs 4 0x207575a352a37531)) = box27689_13_gram114_run0 := by decide +kernel

private theorem box27689_13_gram114_run : box27689_13_gram113_left.bind (run row27689Orientation.signs 4 0x207575a352a37531) = box27689_13_gram114_run0 :=
  box27689_13_gram114_run0_eq

def box27689_13_gram114 : Tree 12 := .close 4 0x207575a352a37531
private theorem box27689_13_gram114_checked : box27689_13_gram114.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram113_left = true :=
  Tree.checkToFrom_close_eq box27689_13_gram114_run (by decide +kernel)

private theorem box27689_13_gram115_run : box27689_13_gram113_right.bind (run row27689Orientation.signs 0 0x0) = box27689_13_gram113_right :=
  run_from_zero row27689Orientation.signs 0 box27689_13_gram113_right

private def box27689_13_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram113_right 0 0 3 7 (142481401950508) false).map Grid.toRows)
private def box27689_13_gram115_left : Option (Grid 12) := box27689_13_gram115_leftRows.map Grid.ofRows
private theorem box27689_13_gram115_left_eq : splitChild? row27689Orientation.signs box27689_13_gram113_right 0 0 3 7 (142481401950508) false = box27689_13_gram115_left := by decide +kernel

private def box27689_13_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram113_right 0 0 3 7 (142481401950508) true).map Grid.toRows)
private def box27689_13_gram115_right : Option (Grid 12) := box27689_13_gram115_rightRows.map Grid.ofRows
private theorem box27689_13_gram115_right_eq : splitChild? row27689Orientation.signs box27689_13_gram113_right 0 0 3 7 (142481401950508) true = box27689_13_gram115_right := by decide +kernel

private def box27689_13_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram115_left.bind (run row27689Orientation.signs 4 0x75a3752152a3a387))).map Grid.toRows)
private def box27689_13_gram116_run0 : Option (Grid 12) := box27689_13_gram116_run0Rows.map Grid.ofRows
private theorem box27689_13_gram116_run0_eq : (box27689_13_gram115_left.bind (run row27689Orientation.signs 4 0x75a3752152a3a387)) = box27689_13_gram116_run0 := by decide +kernel

private theorem box27689_13_gram116_run : box27689_13_gram115_left.bind (run row27689Orientation.signs 4 0x75a3752152a3a387) = box27689_13_gram116_run0 :=
  box27689_13_gram116_run0_eq

private def box27689_13_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram116_run0 0 0 1 7 (-48854903438033) false).map Grid.toRows)
private def box27689_13_gram116_left : Option (Grid 12) := box27689_13_gram116_leftRows.map Grid.ofRows
private theorem box27689_13_gram116_left_eq : splitChild? row27689Orientation.signs box27689_13_gram116_run0 0 0 1 7 (-48854903438033) false = box27689_13_gram116_left := by decide +kernel

private def box27689_13_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram116_run0 0 0 1 7 (-48854903438033) true).map Grid.toRows)
private def box27689_13_gram116_right : Option (Grid 12) := box27689_13_gram116_rightRows.map Grid.ofRows
private theorem box27689_13_gram116_right_eq : splitChild? row27689Orientation.signs box27689_13_gram116_run0 0 0 1 7 (-48854903438033) true = box27689_13_gram116_right := by decide +kernel

private def box27689_13_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram116_left.bind (run row27689Orientation.signs 6 0xa175a153a132537132717531))).map Grid.toRows)
private def box27689_13_gram117_run0 : Option (Grid 12) := box27689_13_gram117_run0Rows.map Grid.ofRows
private theorem box27689_13_gram117_run0_eq : (box27689_13_gram116_left.bind (run row27689Orientation.signs 6 0xa175a153a132537132717531)) = box27689_13_gram117_run0 := by decide +kernel

private theorem box27689_13_gram117_run : box27689_13_gram116_left.bind (run row27689Orientation.signs 6 0xa175a153a132537132717531) = box27689_13_gram117_run0 :=
  box27689_13_gram117_run0_eq

def box27689_13_gram117 : Tree 12 := .close 6 0xa175a153a132537132717531
private theorem box27689_13_gram117_checked : box27689_13_gram117.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram116_left = true :=
  Tree.checkToFrom_close_eq box27689_13_gram117_run (by decide +kernel)

private def box27689_13_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram116_right.bind (run row27689Orientation.signs 21 0x40519541534154a3a47153715031439054878573a187a175b17475a3b193914350438671547153714371))).map Grid.toRows)
private def box27689_13_gram118_run0 : Option (Grid 12) := box27689_13_gram118_run0Rows.map Grid.ofRows
private theorem box27689_13_gram118_run0_eq : (box27689_13_gram116_right.bind (run row27689Orientation.signs 21 0x40519541534154a3a47153715031439054878573a187a175b17475a3b193914350438671547153714371)) = box27689_13_gram118_run0 := by decide +kernel

private theorem box27689_13_gram118_run : box27689_13_gram116_right.bind (run row27689Orientation.signs 21 0x40519541534154a3a47153715031439054878573a187a175b17475a3b193914350438671547153714371) = box27689_13_gram118_run0 :=
  box27689_13_gram118_run0_eq

private def box27689_13_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram118_run0 0 0 3 7 (131401637969664) false).map Grid.toRows)
private def box27689_13_gram118_left : Option (Grid 12) := box27689_13_gram118_leftRows.map Grid.ofRows
private theorem box27689_13_gram118_left_eq : splitChild? row27689Orientation.signs box27689_13_gram118_run0 0 0 3 7 (131401637969664) false = box27689_13_gram118_left := by decide +kernel

private def box27689_13_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram118_run0 0 0 3 7 (131401637969664) true).map Grid.toRows)
private def box27689_13_gram118_right : Option (Grid 12) := box27689_13_gram118_rightRows.map Grid.ofRows
private theorem box27689_13_gram118_right_eq : splitChild? row27689Orientation.signs box27689_13_gram118_run0 0 0 3 7 (131401637969664) true = box27689_13_gram118_right := by decide +kernel

private def box27689_13_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram118_left.bind (run row27689Orientation.signs 32 0x85b995b7b59798b6b576967595a3b781867176212180a940b197b17661758573807397538271a0517051403176212180a1756175618495a375a38073a453a153a043904376b2b28182714351705153412180a940984084a7648575a354a385738073a453a0438271a0517051218085a7a38775a38273a173817380737031))).map Grid.toRows)
private def box27689_13_gram119_run0 : Option (Grid 12) := box27689_13_gram119_run0Rows.map Grid.ofRows
private theorem box27689_13_gram119_run0_eq : (box27689_13_gram118_left.bind (run row27689Orientation.signs 32 0x85b995b7b59798b6b576967595a3b781867176212180a940b197b17661758573807397538271a0517051403176212180a1756175618495a375a38073a453a153a043904376b2b28182714351705153412180a940984084a7648575a354a385738073a453a0438271a0517051218085a7a38775a38273a173817380737031)) = box27689_13_gram119_run0 := by decide +kernel

private def box27689_13_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram119_run0.bind (run row27689Orientation.signs 31 0x85b995b7b59798b6b576967595a3b781867176212180a940b197b17661758573807397538271a0517051403176212180a1756175618495a375a38073a453))).map Grid.toRows)
private def box27689_13_gram119_run32 : Option (Grid 12) := box27689_13_gram119_run32Rows.map Grid.ofRows
private theorem box27689_13_gram119_run32_eq : (box27689_13_gram119_run0.bind (run row27689Orientation.signs 31 0x85b995b7b59798b6b576967595a3b781867176212180a940b197b17661758573807397538271a0517051403176212180a1756175618495a375a38073a453)) = box27689_13_gram119_run32 := by decide +kernel

private theorem box27689_13_gram119_run : box27689_13_gram118_left.bind (run row27689Orientation.signs 63 0x85b995b7b59798b6b576967595a3b781867176212180a940b197b17661758573807397538271a0517051403176212180a1756175618495a375a38073a453a153a043904376b2b28182714351705153412180a940984084a7648575a354a385738073a453a0438271a0517051218085a7a38775a38273a173817380737031) = box27689_13_gram119_run32 :=
  run_from_eq row27689Orientation.signs 32 31 0x85b995b7b59798b6b576967595a3b781867176212180a940b197b17661758573807397538271a0517051403176212180a1756175618495a375a38073a453a153a043904376b2b28182714351705153412180a940984084a7648575a354a385738073a453a0438271a0517051218085a7a38775a38273a173817380737031 box27689_13_gram119_run0_eq (box27689_13_gram119_run32_eq)

def box27689_13_gram119 : Tree 12 := .close 63 0x85b995b7b59798b6b576967595a3b781867176212180a940b197b17661758573807397538271a0517051403176212180a1756175618495a375a38073a453a153a043904376b2b28182714351705153412180a940984084a7648575a354a385738073a453a0438271a0517051218085a7a38775a38273a173817380737031
private theorem box27689_13_gram119_checked : box27689_13_gram119.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram118_left = true :=
  Tree.checkToFrom_close_eq box27689_13_gram119_run (by decide +kernel)

private def box27689_13_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram118_right.bind (run row27689Orientation.signs 4 0x7043435154a34371))).map Grid.toRows)
private def box27689_13_gram120_run0 : Option (Grid 12) := box27689_13_gram120_run0Rows.map Grid.ofRows
private theorem box27689_13_gram120_run0_eq : (box27689_13_gram118_right.bind (run row27689Orientation.signs 4 0x7043435154a34371)) = box27689_13_gram120_run0 := by decide +kernel

private theorem box27689_13_gram120_run : box27689_13_gram118_right.bind (run row27689Orientation.signs 4 0x7043435154a34371) = box27689_13_gram120_run0 :=
  box27689_13_gram120_run0_eq

def box27689_13_gram120 : Tree 12 := .close 4 0x7043435154a34371
private theorem box27689_13_gram120_checked : box27689_13_gram120.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram118_right = true :=
  Tree.checkToFrom_close_eq box27689_13_gram120_run (by decide +kernel)

def box27689_13_gram118 : Tree 12 := .split 21 0x40519541534154a3a47153715031439054878573a187a175b17475a3b193914350438671547153714371 3 7 (131401637969664) box27689_13_gram119 box27689_13_gram120
private theorem box27689_13_gram118_checked : box27689_13_gram118.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram116_right = true :=
  Tree.checkToFrom_split_eq box27689_13_gram118_run box27689_13_gram118_left_eq box27689_13_gram118_right_eq box27689_13_gram119_checked box27689_13_gram120_checked

def box27689_13_gram116 : Tree 12 := .split 4 0x75a3752152a3a387 1 7 (-48854903438033) box27689_13_gram117 box27689_13_gram118
private theorem box27689_13_gram116_checked : box27689_13_gram116.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram115_left = true :=
  Tree.checkToFrom_split_eq box27689_13_gram116_run box27689_13_gram116_left_eq box27689_13_gram116_right_eq box27689_13_gram117_checked box27689_13_gram118_checked

private def box27689_13_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram115_right.bind (run row27689Orientation.signs 21 0x43a743a5a47575a354a3a473439143715431752153217130213043a7a38752a370939173327175317031))).map Grid.toRows)
private def box27689_13_gram121_run0 : Option (Grid 12) := box27689_13_gram121_run0Rows.map Grid.ofRows
private theorem box27689_13_gram121_run0_eq : (box27689_13_gram115_right.bind (run row27689Orientation.signs 21 0x43a743a5a47575a354a3a473439143715431752153217130213043a7a38752a370939173327175317031)) = box27689_13_gram121_run0 := by decide +kernel

private theorem box27689_13_gram121_run : box27689_13_gram115_right.bind (run row27689Orientation.signs 21 0x43a743a5a47575a354a3a473439143715431752153217130213043a7a38752a370939173327175317031) = box27689_13_gram121_run0 :=
  box27689_13_gram121_run0_eq

def box27689_13_gram121 : Tree 12 := .close 21 0x43a743a5a47575a354a3a473439143715431752153217130213043a7a38752a370939173327175317031
private theorem box27689_13_gram121_checked : box27689_13_gram121.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram115_right = true :=
  Tree.checkToFrom_close_eq box27689_13_gram121_run (by decide +kernel)

def box27689_13_gram115 : Tree 12 := .split 0 0x0 3 7 (142481401950508) box27689_13_gram116 box27689_13_gram121
private theorem box27689_13_gram115_checked : box27689_13_gram115.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram113_right = true :=
  Tree.checkToFrom_split_eq box27689_13_gram115_run box27689_13_gram115_left_eq box27689_13_gram115_right_eq box27689_13_gram116_checked box27689_13_gram121_checked

def box27689_13_gram113 : Tree 12 := .split 1 0xa387 1 7 (-70027514773737) box27689_13_gram114 box27689_13_gram115
private theorem box27689_13_gram113_checked : box27689_13_gram113.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram112_left = true :=
  Tree.checkToFrom_split_eq box27689_13_gram113_run box27689_13_gram113_left_eq box27689_13_gram113_right_eq box27689_13_gram114_checked box27689_13_gram115_checked

private def box27689_13_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram112_right.bind (run row27689Orientation.signs 2 0x97317130))).map Grid.toRows)
private def box27689_13_gram122_run0 : Option (Grid 12) := box27689_13_gram122_run0Rows.map Grid.ofRows
private theorem box27689_13_gram122_run0_eq : (box27689_13_gram112_right.bind (run row27689Orientation.signs 2 0x97317130)) = box27689_13_gram122_run0 := by decide +kernel

private theorem box27689_13_gram122_run : box27689_13_gram112_right.bind (run row27689Orientation.signs 2 0x97317130) = box27689_13_gram122_run0 :=
  box27689_13_gram122_run0_eq

def box27689_13_gram122 : Tree 12 := .close 2 0x97317130
private theorem box27689_13_gram122_checked : box27689_13_gram122.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram112_right = true :=
  Tree.checkToFrom_close_eq box27689_13_gram122_run (by decide +kernel)

def box27689_13_gram112 : Tree 12 := .split 8 0x21303210213032102130b39770933271 3 7 (164640929912196) box27689_13_gram113 box27689_13_gram122
theorem box27689_13_gram112_checked : box27689_13_gram112.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box27689_13_gram112_run box27689_13_gram112_left_eq box27689_13_gram112_right_eq box27689_13_gram113_checked box27689_13_gram122_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
