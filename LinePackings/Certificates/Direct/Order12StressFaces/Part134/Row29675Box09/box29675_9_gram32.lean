module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box09.Bounds

/-! # Gram checks for row 29675 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29675_9_gram32_run : box29675_9_gram2_right.bind (run row29675Orientation.signs 0 0x0) = box29675_9_gram2_right :=
  run_from_zero row29675Orientation.signs 0 box29675_9_gram2_right

private def box29675_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_9_gram2_right 0 0 1 8 (-69094882116934) false).map Grid.toRows)
private def box29675_9_gram32_left : Option (Grid 12) := box29675_9_gram32_leftRows.map Grid.ofRows
private theorem box29675_9_gram32_left_eq : splitChild? row29675Orientation.signs box29675_9_gram2_right 0 0 1 8 (-69094882116934) false = box29675_9_gram32_left := by decide +kernel

private def box29675_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_9_gram2_right 0 0 1 8 (-69094882116934) true).map Grid.toRows)
private def box29675_9_gram32_right : Option (Grid 12) := box29675_9_gram32_rightRows.map Grid.ofRows
private theorem box29675_9_gram32_right_eq : splitChild? row29675Orientation.signs box29675_9_gram2_right 0 0 1 8 (-69094882116934) true = box29675_9_gram32_right := by decide +kernel

private def box29675_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram32_left.bind (run row29675Orientation.signs 2 0xb8919081))).map Grid.toRows)
private def box29675_9_gram33_run0 : Option (Grid 12) := box29675_9_gram33_run0Rows.map Grid.ofRows
private theorem box29675_9_gram33_run0_eq : (box29675_9_gram32_left.bind (run row29675Orientation.signs 2 0xb8919081)) = box29675_9_gram33_run0 := by decide +kernel

private theorem box29675_9_gram33_run : box29675_9_gram32_left.bind (run row29675Orientation.signs 2 0xb8919081) = box29675_9_gram33_run0 :=
  box29675_9_gram33_run0_eq

private def box29675_9_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_9_gram33_run0 0 0 0 8 (159346052259352) false).map Grid.toRows)
private def box29675_9_gram33_left : Option (Grid 12) := box29675_9_gram33_leftRows.map Grid.ofRows
private theorem box29675_9_gram33_left_eq : splitChild? row29675Orientation.signs box29675_9_gram33_run0 0 0 0 8 (159346052259352) false = box29675_9_gram33_left := by decide +kernel

private def box29675_9_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_9_gram33_run0 0 0 0 8 (159346052259352) true).map Grid.toRows)
private def box29675_9_gram33_right : Option (Grid 12) := box29675_9_gram33_rightRows.map Grid.ofRows
private theorem box29675_9_gram33_right_eq : splitChild? row29675Orientation.signs box29675_9_gram33_run0 0 0 0 8 (159346052259352) true = box29675_9_gram33_right := by decide +kernel

private theorem box29675_9_gram34_run : box29675_9_gram33_left.bind (run row29675Orientation.signs 0 0x0) = box29675_9_gram33_left :=
  run_from_zero row29675Orientation.signs 0 box29675_9_gram33_left

private def box29675_9_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_9_gram33_left 0 0 1 8 (-91425377394320) false).map Grid.toRows)
private def box29675_9_gram34_left : Option (Grid 12) := box29675_9_gram34_leftRows.map Grid.ofRows
private theorem box29675_9_gram34_left_eq : splitChild? row29675Orientation.signs box29675_9_gram33_left 0 0 1 8 (-91425377394320) false = box29675_9_gram34_left := by decide +kernel

private def box29675_9_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_9_gram33_left 0 0 1 8 (-91425377394320) true).map Grid.toRows)
private def box29675_9_gram34_right : Option (Grid 12) := box29675_9_gram34_rightRows.map Grid.ofRows
private theorem box29675_9_gram34_right_eq : splitChild? row29675Orientation.signs box29675_9_gram33_left 0 0 1 8 (-91425377394320) true = box29675_9_gram34_right := by decide +kernel

private def box29675_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram34_left.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_9_gram35_run0 : Option (Grid 12) := box29675_9_gram35_run0Rows.map Grid.ofRows
private theorem box29675_9_gram35_run0_eq : (box29675_9_gram34_left.bind (run row29675Orientation.signs 1 0x8210)) = box29675_9_gram35_run0 := by decide +kernel

private theorem box29675_9_gram35_run : box29675_9_gram34_left.bind (run row29675Orientation.signs 1 0x8210) = box29675_9_gram35_run0 :=
  box29675_9_gram35_run0_eq

def box29675_9_gram35 : Tree 12 := .close 1 0x8210
private theorem box29675_9_gram35_checked : box29675_9_gram35.checkToFrom row29675Orientation.signs (fun _ => false) box29675_9_gram34_left = true :=
  Tree.checkToFrom_close_eq box29675_9_gram35_run (by decide +kernel)

private theorem box29675_9_gram36_run : box29675_9_gram34_right.bind (run row29675Orientation.signs 0 0x0) = box29675_9_gram34_right :=
  run_from_zero row29675Orientation.signs 0 box29675_9_gram34_right

private def box29675_9_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_9_gram34_right 0 0 0 8 (137445986011323) false).map Grid.toRows)
private def box29675_9_gram36_left : Option (Grid 12) := box29675_9_gram36_leftRows.map Grid.ofRows
private theorem box29675_9_gram36_left_eq : splitChild? row29675Orientation.signs box29675_9_gram34_right 0 0 0 8 (137445986011323) false = box29675_9_gram36_left := by decide +kernel

private def box29675_9_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_9_gram34_right 0 0 0 8 (137445986011323) true).map Grid.toRows)
private def box29675_9_gram36_right : Option (Grid 12) := box29675_9_gram36_rightRows.map Grid.ofRows
private theorem box29675_9_gram36_right_eq : splitChild? row29675Orientation.signs box29675_9_gram34_right 0 0 0 8 (137445986011323) true = box29675_9_gram36_right := by decide +kernel

private def box29675_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram36_left.bind (run row29675Orientation.signs 1 0x6082))).map Grid.toRows)
private def box29675_9_gram37_run0 : Option (Grid 12) := box29675_9_gram37_run0Rows.map Grid.ofRows
private theorem box29675_9_gram37_run0_eq : (box29675_9_gram36_left.bind (run row29675Orientation.signs 1 0x6082)) = box29675_9_gram37_run0 := by decide +kernel

private theorem box29675_9_gram37_run : box29675_9_gram36_left.bind (run row29675Orientation.signs 1 0x6082) = box29675_9_gram37_run0 :=
  box29675_9_gram37_run0_eq

private def box29675_9_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_9_gram37_run0 0 0 1 8 (-80260129755627) false).map Grid.toRows)
private def box29675_9_gram37_left : Option (Grid 12) := box29675_9_gram37_leftRows.map Grid.ofRows
private theorem box29675_9_gram37_left_eq : splitChild? row29675Orientation.signs box29675_9_gram37_run0 0 0 1 8 (-80260129755627) false = box29675_9_gram37_left := by decide +kernel

private def box29675_9_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_9_gram37_run0 0 0 1 8 (-80260129755627) true).map Grid.toRows)
private def box29675_9_gram37_right : Option (Grid 12) := box29675_9_gram37_rightRows.map Grid.ofRows
private theorem box29675_9_gram37_right_eq : splitChild? row29675Orientation.signs box29675_9_gram37_run0 0 0 1 8 (-80260129755627) true = box29675_9_gram37_right := by decide +kernel

private def box29675_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram37_left.bind (run row29675Orientation.signs 6 0x4350b485b185548190815081))).map Grid.toRows)
private def box29675_9_gram38_run0 : Option (Grid 12) := box29675_9_gram38_run0Rows.map Grid.ofRows
private theorem box29675_9_gram38_run0_eq : (box29675_9_gram37_left.bind (run row29675Orientation.signs 6 0x4350b485b185548190815081)) = box29675_9_gram38_run0 := by decide +kernel

private theorem box29675_9_gram38_run : box29675_9_gram37_left.bind (run row29675Orientation.signs 6 0x4350b485b185548190815081) = box29675_9_gram38_run0 :=
  box29675_9_gram38_run0_eq

private def box29675_9_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_9_gram38_run0 0 0 0 8 (126495952887309) false).map Grid.toRows)
private def box29675_9_gram38_left : Option (Grid 12) := box29675_9_gram38_leftRows.map Grid.ofRows
private theorem box29675_9_gram38_left_eq : splitChild? row29675Orientation.signs box29675_9_gram38_run0 0 0 0 8 (126495952887309) false = box29675_9_gram38_left := by decide +kernel

private def box29675_9_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_9_gram38_run0 0 0 0 8 (126495952887309) true).map Grid.toRows)
private def box29675_9_gram38_right : Option (Grid 12) := box29675_9_gram38_rightRows.map Grid.ofRows
private theorem box29675_9_gram38_right_eq : splitChild? row29675Orientation.signs box29675_9_gram38_run0 0 0 0 8 (126495952887309) true = box29675_9_gram38_right := by decide +kernel

private def box29675_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram38_left.bind (run row29675Orientation.signs 13 0xb7a67681ba407184a4708740b094403161806183438132808310))).map Grid.toRows)
private def box29675_9_gram39_run0 : Option (Grid 12) := box29675_9_gram39_run0Rows.map Grid.ofRows
private theorem box29675_9_gram39_run0_eq : (box29675_9_gram38_left.bind (run row29675Orientation.signs 13 0xb7a67681ba407184a4708740b094403161806183438132808310)) = box29675_9_gram39_run0 := by decide +kernel

private theorem box29675_9_gram39_run : box29675_9_gram38_left.bind (run row29675Orientation.signs 13 0xb7a67681ba407184a4708740b094403161806183438132808310) = box29675_9_gram39_run0 :=
  box29675_9_gram39_run0_eq

private def box29675_9_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_9_gram39_run0 0 0 1 8 (-85842753574974) false).map Grid.toRows)
private def box29675_9_gram39_left : Option (Grid 12) := box29675_9_gram39_leftRows.map Grid.ofRows
private theorem box29675_9_gram39_left_eq : splitChild? row29675Orientation.signs box29675_9_gram39_run0 0 0 1 8 (-85842753574974) false = box29675_9_gram39_left := by decide +kernel

private def box29675_9_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_9_gram39_run0 0 0 1 8 (-85842753574974) true).map Grid.toRows)
private def box29675_9_gram39_right : Option (Grid 12) := box29675_9_gram39_rightRows.map Grid.ofRows
private theorem box29675_9_gram39_right_eq : splitChild? row29675Orientation.signs box29675_9_gram39_run0 0 0 1 8 (-85842753574974) true = box29675_9_gram39_right := by decide +kernel

private def box29675_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram39_left.bind (run row29675Orientation.signs 24 0xb752b27175b0b7a0b750b2507540b185b075b09475847184528321839083b891b7819481548153815081408132808310))).map Grid.toRows)
private def box29675_9_gram40_run0 : Option (Grid 12) := box29675_9_gram40_run0Rows.map Grid.ofRows
private theorem box29675_9_gram40_run0_eq : (box29675_9_gram39_left.bind (run row29675Orientation.signs 24 0xb752b27175b0b7a0b750b2507540b185b075b09475847184528321839083b891b7819481548153815081408132808310)) = box29675_9_gram40_run0 := by decide +kernel

private theorem box29675_9_gram40_run : box29675_9_gram39_left.bind (run row29675Orientation.signs 24 0xb752b27175b0b7a0b750b2507540b185b075b09475847184528321839083b891b7819481548153815081408132808310) = box29675_9_gram40_run0 :=
  box29675_9_gram40_run0_eq

def box29675_9_gram40 : Tree 12 := .close 24 0xb752b27175b0b7a0b750b2507540b185b075b09475847184528321839083b891b7819481548153815081408132808310
private theorem box29675_9_gram40_checked : box29675_9_gram40.checkToFrom row29675Orientation.signs (fun _ => false) box29675_9_gram39_left = true :=
  Tree.checkToFrom_close_eq box29675_9_gram40_run (by decide +kernel)

private def box29675_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram39_right.bind (run row29675Orientation.signs 32 0xb27442b0b7a0b4a0b750b450b250b075b094b052b781b85150314280a47087407540b7a6b485b185b8917681534150414231403161877584718494815481438150812180))).map Grid.toRows)
private def box29675_9_gram41_run0 : Option (Grid 12) := box29675_9_gram41_run0Rows.map Grid.ofRows
private theorem box29675_9_gram41_run0_eq : (box29675_9_gram39_right.bind (run row29675Orientation.signs 32 0xb27442b0b7a0b4a0b750b450b250b075b094b052b781b85150314280a47087407540b7a6b485b185b8917681534150414231403161877584718494815481438150812180)) = box29675_9_gram41_run0 := by decide +kernel

private def box29675_9_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram41_run0.bind (run row29675Orientation.signs 2 0xb27442b0))).map Grid.toRows)
private def box29675_9_gram41_run32 : Option (Grid 12) := box29675_9_gram41_run32Rows.map Grid.ofRows
private theorem box29675_9_gram41_run32_eq : (box29675_9_gram41_run0.bind (run row29675Orientation.signs 2 0xb27442b0)) = box29675_9_gram41_run32 := by decide +kernel

private theorem box29675_9_gram41_run : box29675_9_gram39_right.bind (run row29675Orientation.signs 34 0xb27442b0b7a0b4a0b750b450b250b075b094b052b781b85150314280a47087407540b7a6b485b185b8917681534150414231403161877584718494815481438150812180) = box29675_9_gram41_run32 :=
  run_from_eq row29675Orientation.signs 32 2 0xb27442b0b7a0b4a0b750b450b250b075b094b052b781b85150314280a47087407540b7a6b485b185b8917681534150414231403161877584718494815481438150812180 box29675_9_gram41_run0_eq (box29675_9_gram41_run32_eq)

def box29675_9_gram41 : Tree 12 := .close 34 0xb27442b0b7a0b4a0b750b450b250b075b094b052b781b85150314280a47087407540b7a6b485b185b8917681534150414231403161877584718494815481438150812180
private theorem box29675_9_gram41_checked : box29675_9_gram41.checkToFrom row29675Orientation.signs (fun _ => false) box29675_9_gram39_right = true :=
  Tree.checkToFrom_close_eq box29675_9_gram41_run (by decide +kernel)

def box29675_9_gram39 : Tree 12 := .split 13 0xb7a67681ba407184a4708740b094403161806183438132808310 1 8 (-85842753574974) box29675_9_gram40 box29675_9_gram41
private theorem box29675_9_gram39_checked : box29675_9_gram39.checkToFrom row29675Orientation.signs (fun _ => false) box29675_9_gram38_left = true :=
  Tree.checkToFrom_split_eq box29675_9_gram39_run box29675_9_gram39_left_eq box29675_9_gram39_right_eq box29675_9_gram40_checked box29675_9_gram41_checked

private def box29675_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram38_right.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_9_gram42_run0 : Option (Grid 12) := box29675_9_gram42_run0Rows.map Grid.ofRows
private theorem box29675_9_gram42_run0_eq : (box29675_9_gram38_right.bind (run row29675Orientation.signs 1 0x8210)) = box29675_9_gram42_run0 := by decide +kernel

private theorem box29675_9_gram42_run : box29675_9_gram38_right.bind (run row29675Orientation.signs 1 0x8210) = box29675_9_gram42_run0 :=
  box29675_9_gram42_run0_eq

def box29675_9_gram42 : Tree 12 := .close 1 0x8210
private theorem box29675_9_gram42_checked : box29675_9_gram42.checkToFrom row29675Orientation.signs (fun _ => false) box29675_9_gram38_right = true :=
  Tree.checkToFrom_close_eq box29675_9_gram42_run (by decide +kernel)

def box29675_9_gram38 : Tree 12 := .split 6 0x4350b485b185548190815081 0 8 (126495952887309) box29675_9_gram39 box29675_9_gram42
private theorem box29675_9_gram38_checked : box29675_9_gram38.checkToFrom row29675Orientation.signs (fun _ => false) box29675_9_gram37_left = true :=
  Tree.checkToFrom_split_eq box29675_9_gram38_run box29675_9_gram38_left_eq box29675_9_gram38_right_eq box29675_9_gram39_checked box29675_9_gram42_checked

private def box29675_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram37_right.bind (run row29675Orientation.signs 4 0x4350b48554815081))).map Grid.toRows)
private def box29675_9_gram43_run0 : Option (Grid 12) := box29675_9_gram43_run0Rows.map Grid.ofRows
private theorem box29675_9_gram43_run0_eq : (box29675_9_gram37_right.bind (run row29675Orientation.signs 4 0x4350b48554815081)) = box29675_9_gram43_run0 := by decide +kernel

private theorem box29675_9_gram43_run : box29675_9_gram37_right.bind (run row29675Orientation.signs 4 0x4350b48554815081) = box29675_9_gram43_run0 :=
  box29675_9_gram43_run0_eq

private def box29675_9_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_9_gram43_run0 0 0 0 8 (126495952887309) false).map Grid.toRows)
private def box29675_9_gram43_left : Option (Grid 12) := box29675_9_gram43_leftRows.map Grid.ofRows
private theorem box29675_9_gram43_left_eq : splitChild? row29675Orientation.signs box29675_9_gram43_run0 0 0 0 8 (126495952887309) false = box29675_9_gram43_left := by decide +kernel

private def box29675_9_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_9_gram43_run0 0 0 0 8 (126495952887309) true).map Grid.toRows)
private def box29675_9_gram43_right : Option (Grid 12) := box29675_9_gram43_rightRows.map Grid.ofRows
private theorem box29675_9_gram43_right_eq : splitChild? row29675Orientation.signs box29675_9_gram43_run0 0 0 0 8 (126495952887309) true = box29675_9_gram43_right := by decide +kernel

private def box29675_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram43_left.bind (run row29675Orientation.signs 1 0x6082))).map Grid.toRows)
private def box29675_9_gram44_run0 : Option (Grid 12) := box29675_9_gram44_run0Rows.map Grid.ofRows
private theorem box29675_9_gram44_run0_eq : (box29675_9_gram43_left.bind (run row29675Orientation.signs 1 0x6082)) = box29675_9_gram44_run0 := by decide +kernel

private theorem box29675_9_gram44_run : box29675_9_gram43_left.bind (run row29675Orientation.signs 1 0x6082) = box29675_9_gram44_run0 :=
  box29675_9_gram44_run0_eq

private def box29675_9_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_9_gram44_run0 0 0 1 8 (-74677505936281) false).map Grid.toRows)
private def box29675_9_gram44_left : Option (Grid 12) := box29675_9_gram44_leftRows.map Grid.ofRows
private theorem box29675_9_gram44_left_eq : splitChild? row29675Orientation.signs box29675_9_gram44_run0 0 0 1 8 (-74677505936281) false = box29675_9_gram44_left := by decide +kernel

private def box29675_9_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_9_gram44_run0 0 0 1 8 (-74677505936281) true).map Grid.toRows)
private def box29675_9_gram44_right : Option (Grid 12) := box29675_9_gram44_rightRows.map Grid.ofRows
private theorem box29675_9_gram44_right_eq : splitChild? row29675Orientation.signs box29675_9_gram44_run0 0 0 1 8 (-74677505936281) true = box29675_9_gram44_right := by decide +kernel

private def box29675_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram44_left.bind (run row29675Orientation.signs 9 0xa47042504031b485b1855481438190818310))).map Grid.toRows)
private def box29675_9_gram45_run0 : Option (Grid 12) := box29675_9_gram45_run0Rows.map Grid.ofRows
private theorem box29675_9_gram45_run0_eq : (box29675_9_gram44_left.bind (run row29675Orientation.signs 9 0xa47042504031b485b1855481438190818310)) = box29675_9_gram45_run0 := by decide +kernel

private theorem box29675_9_gram45_run : box29675_9_gram44_left.bind (run row29675Orientation.signs 9 0xa47042504031b485b1855481438190818310) = box29675_9_gram45_run0 :=
  box29675_9_gram45_run0_eq

private def box29675_9_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_9_gram45_run0 0 0 0 8 (121020936325302) false).map Grid.toRows)
private def box29675_9_gram45_left : Option (Grid 12) := box29675_9_gram45_leftRows.map Grid.ofRows
private theorem box29675_9_gram45_left_eq : splitChild? row29675Orientation.signs box29675_9_gram45_run0 0 0 0 8 (121020936325302) false = box29675_9_gram45_left := by decide +kernel

private def box29675_9_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_9_gram45_run0 0 0 0 8 (121020936325302) true).map Grid.toRows)
private def box29675_9_gram45_right : Option (Grid 12) := box29675_9_gram45_rightRows.map Grid.ofRows
private theorem box29675_9_gram45_right_eq : splitChild? row29675Orientation.signs box29675_9_gram45_run0 0 0 0 8 (121020936325302) true = box29675_9_gram45_right := by decide +kernel

private def box29675_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram45_left.bind (run row29675Orientation.signs 32 0x21b6b275b17575847184618475a06480b7408740a5b6b7a6b4a6b4852184a093708265726472b0526432b89176804280a470ba40a9408740b094758450846183908361826532603243814081328087408310))).map Grid.toRows)
private def box29675_9_gram46_run0 : Option (Grid 12) := box29675_9_gram46_run0Rows.map Grid.ofRows
private theorem box29675_9_gram46_run0_eq : (box29675_9_gram45_left.bind (run row29675Orientation.signs 32 0x21b6b275b17575847184618475a06480b7408740a5b6b7a6b4a6b4852184a093708265726472b0526432b89176804280a470ba40a9408740b094758450846183908361826532603243814081328087408310)) = box29675_9_gram46_run0 := by decide +kernel

private def box29675_9_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram46_run0.bind (run row29675Orientation.signs 9 0x21b6b275b17575847184618475a06480b740))).map Grid.toRows)
private def box29675_9_gram46_run32 : Option (Grid 12) := box29675_9_gram46_run32Rows.map Grid.ofRows
private theorem box29675_9_gram46_run32_eq : (box29675_9_gram46_run0.bind (run row29675Orientation.signs 9 0x21b6b275b17575847184618475a06480b740)) = box29675_9_gram46_run32 := by decide +kernel

private theorem box29675_9_gram46_run : box29675_9_gram45_left.bind (run row29675Orientation.signs 41 0x21b6b275b17575847184618475a06480b7408740a5b6b7a6b4a6b4852184a093708265726472b0526432b89176804280a470ba40a9408740b094758450846183908361826532603243814081328087408310) = box29675_9_gram46_run32 :=
  run_from_eq row29675Orientation.signs 32 9 0x21b6b275b17575847184618475a06480b7408740a5b6b7a6b4a6b4852184a093708265726472b0526432b89176804280a470ba40a9408740b094758450846183908361826532603243814081328087408310 box29675_9_gram46_run0_eq (box29675_9_gram46_run32_eq)

def box29675_9_gram46 : Tree 12 := .close 41 0x21b6b275b17575847184618475a06480b7408740a5b6b7a6b4a6b4852184a093708265726472b0526432b89176804280a470ba40a9408740b094758450846183908361826532603243814081328087408310
private theorem box29675_9_gram46_checked : box29675_9_gram46.checkToFrom row29675Orientation.signs (fun _ => false) box29675_9_gram45_left = true :=
  Tree.checkToFrom_close_eq box29675_9_gram46_run (by decide +kernel)

private def box29675_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram45_right.bind (run row29675Orientation.signs 32 0xa07575845074875475a3a053735275a0a5b6657275a076808740a5407540a5b652836572534140317680ba408740b094758470826532603243815081328087408310))).map Grid.toRows)
private def box29675_9_gram47_run0 : Option (Grid 12) := box29675_9_gram47_run0Rows.map Grid.ofRows
private theorem box29675_9_gram47_run0_eq : (box29675_9_gram45_right.bind (run row29675Orientation.signs 32 0xa07575845074875475a3a053735275a0a5b6657275a076808740a5407540a5b652836572534140317680ba408740b094758470826532603243815081328087408310)) = box29675_9_gram47_run0 := by decide +kernel

private def box29675_9_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram47_run0.bind (run row29675Orientation.signs 1 0xa075))).map Grid.toRows)
private def box29675_9_gram47_run32 : Option (Grid 12) := box29675_9_gram47_run32Rows.map Grid.ofRows
private theorem box29675_9_gram47_run32_eq : (box29675_9_gram47_run0.bind (run row29675Orientation.signs 1 0xa075)) = box29675_9_gram47_run32 := by decide +kernel

private theorem box29675_9_gram47_run : box29675_9_gram45_right.bind (run row29675Orientation.signs 33 0xa07575845074875475a3a053735275a0a5b6657275a076808740a5407540a5b652836572534140317680ba408740b094758470826532603243815081328087408310) = box29675_9_gram47_run32 :=
  run_from_eq row29675Orientation.signs 32 1 0xa07575845074875475a3a053735275a0a5b6657275a076808740a5407540a5b652836572534140317680ba408740b094758470826532603243815081328087408310 box29675_9_gram47_run0_eq (box29675_9_gram47_run32_eq)

def box29675_9_gram47 : Tree 12 := .close 33 0xa07575845074875475a3a053735275a0a5b6657275a076808740a5407540a5b652836572534140317680ba408740b094758470826532603243815081328087408310
private theorem box29675_9_gram47_checked : box29675_9_gram47.checkToFrom row29675Orientation.signs (fun _ => false) box29675_9_gram45_right = true :=
  Tree.checkToFrom_close_eq box29675_9_gram47_run (by decide +kernel)

def box29675_9_gram45 : Tree 12 := .split 9 0xa47042504031b485b1855481438190818310 0 8 (121020936325302) box29675_9_gram46 box29675_9_gram47
private theorem box29675_9_gram45_checked : box29675_9_gram45.checkToFrom row29675Orientation.signs (fun _ => false) box29675_9_gram44_left = true :=
  Tree.checkToFrom_split_eq box29675_9_gram45_run box29675_9_gram45_left_eq box29675_9_gram45_right_eq box29675_9_gram46_checked box29675_9_gram47_checked

private def box29675_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram44_right.bind (run row29675Orientation.signs 12 0xba407584a47087404031b485b09494815481438150818310))).map Grid.toRows)
private def box29675_9_gram48_run0 : Option (Grid 12) := box29675_9_gram48_run0Rows.map Grid.ofRows
private theorem box29675_9_gram48_run0_eq : (box29675_9_gram44_right.bind (run row29675Orientation.signs 12 0xba407584a47087404031b485b09494815481438150818310)) = box29675_9_gram48_run0 := by decide +kernel

private theorem box29675_9_gram48_run : box29675_9_gram44_right.bind (run row29675Orientation.signs 12 0xba407584a47087404031b485b09494815481438150818310) = box29675_9_gram48_run0 :=
  box29675_9_gram48_run0_eq

private def box29675_9_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_9_gram48_run0 0 0 0 8 (121020936325302) false).map Grid.toRows)
private def box29675_9_gram48_left : Option (Grid 12) := box29675_9_gram48_leftRows.map Grid.ofRows
private theorem box29675_9_gram48_left_eq : splitChild? row29675Orientation.signs box29675_9_gram48_run0 0 0 0 8 (121020936325302) false = box29675_9_gram48_left := by decide +kernel

private def box29675_9_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_9_gram48_run0 0 0 0 8 (121020936325302) true).map Grid.toRows)
private def box29675_9_gram48_right : Option (Grid 12) := box29675_9_gram48_rightRows.map Grid.ofRows
private theorem box29675_9_gram48_right_eq : splitChild? row29675Orientation.signs box29675_9_gram48_run0 0 0 0 8 (121020936325302) true = box29675_9_gram48_right := by decide +kernel

private def box29675_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram48_left.bind (run row29675Orientation.signs 25 0xb075b0a4b0947584b754a0935081a470b450a450a9408740a5407540a5b6b7a6b09450846583908365724081768087408310))).map Grid.toRows)
private def box29675_9_gram49_run0 : Option (Grid 12) := box29675_9_gram49_run0Rows.map Grid.ofRows
private theorem box29675_9_gram49_run0_eq : (box29675_9_gram48_left.bind (run row29675Orientation.signs 25 0xb075b0a4b0947584b754a0935081a470b450a450a9408740a5407540a5b6b7a6b09450846583908365724081768087408310)) = box29675_9_gram49_run0 := by decide +kernel

private theorem box29675_9_gram49_run : box29675_9_gram48_left.bind (run row29675Orientation.signs 25 0xb075b0a4b0947584b754a0935081a470b450a450a9408740a5407540a5b6b7a6b09450846583908365724081768087408310) = box29675_9_gram49_run0 :=
  box29675_9_gram49_run0_eq

def box29675_9_gram49 : Tree 12 := .close 25 0xb075b0a4b0947584b754a0935081a470b450a450a9408740a5407540a5b6b7a6b09450846583908365724081768087408310
private theorem box29675_9_gram49_checked : box29675_9_gram49.checkToFrom row29675Orientation.signs (fun _ => false) box29675_9_gram48_left = true :=
  Tree.checkToFrom_close_eq box29675_9_gram49_run (by decide +kernel)

private def box29675_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram48_right.bind (run row29675Orientation.signs 32 0x20b5b0a5b275b075a07550a4758475a0b750a450ba408740a540a5b6b7a67082657275a07680a470ba408740a5407540a5b6b094a0936572408140317680ba40a9408740b09475849083708265326032438190815081328087408310))).map Grid.toRows)
private def box29675_9_gram50_run0 : Option (Grid 12) := box29675_9_gram50_run0Rows.map Grid.ofRows
private theorem box29675_9_gram50_run0_eq : (box29675_9_gram48_right.bind (run row29675Orientation.signs 32 0x20b5b0a5b275b075a07550a4758475a0b750a450ba408740a540a5b6b7a67082657275a07680a470ba408740a5407540a5b6b094a0936572408140317680ba40a9408740b09475849083708265326032438190815081328087408310)) = box29675_9_gram50_run0 := by decide +kernel

private def box29675_9_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram50_run0.bind (run row29675Orientation.signs 14 0x20b5b0a5b275b075a07550a4758475a0b750a450ba408740a540a5b6))).map Grid.toRows)
private def box29675_9_gram50_run32 : Option (Grid 12) := box29675_9_gram50_run32Rows.map Grid.ofRows
private theorem box29675_9_gram50_run32_eq : (box29675_9_gram50_run0.bind (run row29675Orientation.signs 14 0x20b5b0a5b275b075a07550a4758475a0b750a450ba408740a540a5b6)) = box29675_9_gram50_run32 := by decide +kernel

private theorem box29675_9_gram50_run : box29675_9_gram48_right.bind (run row29675Orientation.signs 46 0x20b5b0a5b275b075a07550a4758475a0b750a450ba408740a540a5b6b7a67082657275a07680a470ba408740a5407540a5b6b094a0936572408140317680ba40a9408740b09475849083708265326032438190815081328087408310) = box29675_9_gram50_run32 :=
  run_from_eq row29675Orientation.signs 32 14 0x20b5b0a5b275b075a07550a4758475a0b750a450ba408740a540a5b6b7a67082657275a07680a470ba408740a5407540a5b6b094a0936572408140317680ba40a9408740b09475849083708265326032438190815081328087408310 box29675_9_gram50_run0_eq (box29675_9_gram50_run32_eq)

def box29675_9_gram50 : Tree 12 := .close 46 0x20b5b0a5b275b075a07550a4758475a0b750a450ba408740a540a5b6b7a67082657275a07680a470ba408740a5407540a5b6b094a0936572408140317680ba40a9408740b09475849083708265326032438190815081328087408310
private theorem box29675_9_gram50_checked : box29675_9_gram50.checkToFrom row29675Orientation.signs (fun _ => false) box29675_9_gram48_right = true :=
  Tree.checkToFrom_close_eq box29675_9_gram50_run (by decide +kernel)

def box29675_9_gram48 : Tree 12 := .split 12 0xba407584a47087404031b485b09494815481438150818310 0 8 (121020936325302) box29675_9_gram49 box29675_9_gram50
private theorem box29675_9_gram48_checked : box29675_9_gram48.checkToFrom row29675Orientation.signs (fun _ => false) box29675_9_gram44_right = true :=
  Tree.checkToFrom_split_eq box29675_9_gram48_run box29675_9_gram48_left_eq box29675_9_gram48_right_eq box29675_9_gram49_checked box29675_9_gram50_checked

def box29675_9_gram44 : Tree 12 := .split 1 0x6082 1 8 (-74677505936281) box29675_9_gram45 box29675_9_gram48
private theorem box29675_9_gram44_checked : box29675_9_gram44.checkToFrom row29675Orientation.signs (fun _ => false) box29675_9_gram43_left = true :=
  Tree.checkToFrom_split_eq box29675_9_gram44_run box29675_9_gram44_left_eq box29675_9_gram44_right_eq box29675_9_gram45_checked box29675_9_gram48_checked

private def box29675_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram43_right.bind (run row29675Orientation.signs 17 0xa4707350ba407540b094534140317184618370826532438190815081328087408310))).map Grid.toRows)
private def box29675_9_gram51_run0 : Option (Grid 12) := box29675_9_gram51_run0Rows.map Grid.ofRows
private theorem box29675_9_gram51_run0_eq : (box29675_9_gram43_right.bind (run row29675Orientation.signs 17 0xa4707350ba407540b094534140317184618370826532438190815081328087408310)) = box29675_9_gram51_run0 := by decide +kernel

private theorem box29675_9_gram51_run : box29675_9_gram43_right.bind (run row29675Orientation.signs 17 0xa4707350ba407540b094534140317184618370826532438190815081328087408310) = box29675_9_gram51_run0 :=
  box29675_9_gram51_run0_eq

private def box29675_9_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_9_gram51_run0 0 0 1 8 (-74677505936281) false).map Grid.toRows)
private def box29675_9_gram51_left : Option (Grid 12) := box29675_9_gram51_leftRows.map Grid.ofRows
private theorem box29675_9_gram51_left_eq : splitChild? row29675Orientation.signs box29675_9_gram51_run0 0 0 1 8 (-74677505936281) false = box29675_9_gram51_left := by decide +kernel

private def box29675_9_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_9_gram51_run0 0 0 1 8 (-74677505936281) true).map Grid.toRows)
private def box29675_9_gram51_right : Option (Grid 12) := box29675_9_gram51_rightRows.map Grid.ofRows
private theorem box29675_9_gram51_right_eq : splitChild? row29675Orientation.signs box29675_9_gram51_run0 0 0 1 8 (-74677505936281) true = box29675_9_gram51_right := by decide +kernel

private def box29675_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram51_left.bind (run row29675Orientation.signs 32 0x50a7a5b6a0b5b075b09475847082657276324031b7a0b4507350ba408740a5407540a5b6b7a6b485b094528365727632b89194815481438190815081408132808310))).map Grid.toRows)
private def box29675_9_gram52_run0 : Option (Grid 12) := box29675_9_gram52_run0Rows.map Grid.ofRows
private theorem box29675_9_gram52_run0_eq : (box29675_9_gram51_left.bind (run row29675Orientation.signs 32 0x50a7a5b6a0b5b075b09475847082657276324031b7a0b4507350ba408740a5407540a5b6b7a6b485b094528365727632b89194815481438190815081408132808310)) = box29675_9_gram52_run0 := by decide +kernel

private def box29675_9_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram52_run0.bind (run row29675Orientation.signs 1 0x50a7))).map Grid.toRows)
private def box29675_9_gram52_run32 : Option (Grid 12) := box29675_9_gram52_run32Rows.map Grid.ofRows
private theorem box29675_9_gram52_run32_eq : (box29675_9_gram52_run0.bind (run row29675Orientation.signs 1 0x50a7)) = box29675_9_gram52_run32 := by decide +kernel

private theorem box29675_9_gram52_run : box29675_9_gram51_left.bind (run row29675Orientation.signs 33 0x50a7a5b6a0b5b075b09475847082657276324031b7a0b4507350ba408740a5407540a5b6b7a6b485b094528365727632b89194815481438190815081408132808310) = box29675_9_gram52_run32 :=
  run_from_eq row29675Orientation.signs 32 1 0x50a7a5b6a0b5b075b09475847082657276324031b7a0b4507350ba408740a5407540a5b6b7a6b485b094528365727632b89194815481438190815081408132808310 box29675_9_gram52_run0_eq (box29675_9_gram52_run32_eq)

def box29675_9_gram52 : Tree 12 := .close 33 0x50a7a5b6a0b5b075b09475847082657276324031b7a0b4507350ba408740a5407540a5b6b7a6b485b094528365727632b89194815481438190815081408132808310
private theorem box29675_9_gram52_checked : box29675_9_gram52.checkToFrom row29675Orientation.signs (fun _ => false) box29675_9_gram51_left = true :=
  Tree.checkToFrom_close_eq box29675_9_gram52_run (by decide +kernel)

private def box29675_9_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram51_right.bind (run row29675Orientation.signs 32 0xba70b750754050b7b0a7b7a6a0b5b0a5b075b09476a2b470ba40a540a5b6b7a6a275a25365727681a470b750a4508740a5407540a5b6b7546572763240317350b485758494815481438150816180))).map Grid.toRows)
private def box29675_9_gram53_run0 : Option (Grid 12) := box29675_9_gram53_run0Rows.map Grid.ofRows
private theorem box29675_9_gram53_run0_eq : (box29675_9_gram51_right.bind (run row29675Orientation.signs 32 0xba70b750754050b7b0a7b7a6a0b5b0a5b075b09476a2b470ba40a540a5b6b7a6a275a25365727681a470b750a4508740a5407540a5b6b7546572763240317350b485758494815481438150816180)) = box29675_9_gram53_run0 := by decide +kernel

private def box29675_9_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram53_run0.bind (run row29675Orientation.signs 7 0xba70b750754050b7b0a7b7a6a0b5))).map Grid.toRows)
private def box29675_9_gram53_run32 : Option (Grid 12) := box29675_9_gram53_run32Rows.map Grid.ofRows
private theorem box29675_9_gram53_run32_eq : (box29675_9_gram53_run0.bind (run row29675Orientation.signs 7 0xba70b750754050b7b0a7b7a6a0b5)) = box29675_9_gram53_run32 := by decide +kernel

private theorem box29675_9_gram53_run : box29675_9_gram51_right.bind (run row29675Orientation.signs 39 0xba70b750754050b7b0a7b7a6a0b5b0a5b075b09476a2b470ba40a540a5b6b7a6a275a25365727681a470b750a4508740a5407540a5b6b7546572763240317350b485758494815481438150816180) = box29675_9_gram53_run32 :=
  run_from_eq row29675Orientation.signs 32 7 0xba70b750754050b7b0a7b7a6a0b5b0a5b075b09476a2b470ba40a540a5b6b7a6a275a25365727681a470b750a4508740a5407540a5b6b7546572763240317350b485758494815481438150816180 box29675_9_gram53_run0_eq (box29675_9_gram53_run32_eq)

def box29675_9_gram53 : Tree 12 := .close 39 0xba70b750754050b7b0a7b7a6a0b5b0a5b075b09476a2b470ba40a540a5b6b7a6a275a25365727681a470b750a4508740a5407540a5b6b7546572763240317350b485758494815481438150816180
private theorem box29675_9_gram53_checked : box29675_9_gram53.checkToFrom row29675Orientation.signs (fun _ => false) box29675_9_gram51_right = true :=
  Tree.checkToFrom_close_eq box29675_9_gram53_run (by decide +kernel)

def box29675_9_gram51 : Tree 12 := .split 17 0xa4707350ba407540b094534140317184618370826532438190815081328087408310 1 8 (-74677505936281) box29675_9_gram52 box29675_9_gram53
private theorem box29675_9_gram51_checked : box29675_9_gram51.checkToFrom row29675Orientation.signs (fun _ => false) box29675_9_gram43_right = true :=
  Tree.checkToFrom_split_eq box29675_9_gram51_run box29675_9_gram51_left_eq box29675_9_gram51_right_eq box29675_9_gram52_checked box29675_9_gram53_checked

def box29675_9_gram43 : Tree 12 := .split 4 0x4350b48554815081 0 8 (126495952887309) box29675_9_gram44 box29675_9_gram51
private theorem box29675_9_gram43_checked : box29675_9_gram43.checkToFrom row29675Orientation.signs (fun _ => false) box29675_9_gram37_right = true :=
  Tree.checkToFrom_split_eq box29675_9_gram43_run box29675_9_gram43_left_eq box29675_9_gram43_right_eq box29675_9_gram44_checked box29675_9_gram51_checked

def box29675_9_gram37 : Tree 12 := .split 1 0x6082 1 8 (-80260129755627) box29675_9_gram38 box29675_9_gram43
private theorem box29675_9_gram37_checked : box29675_9_gram37.checkToFrom row29675Orientation.signs (fun _ => false) box29675_9_gram36_left = true :=
  Tree.checkToFrom_split_eq box29675_9_gram37_run box29675_9_gram37_left_eq box29675_9_gram37_right_eq box29675_9_gram38_checked box29675_9_gram43_checked

private def box29675_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram36_right.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_9_gram54_run0 : Option (Grid 12) := box29675_9_gram54_run0Rows.map Grid.ofRows
private theorem box29675_9_gram54_run0_eq : (box29675_9_gram36_right.bind (run row29675Orientation.signs 1 0x8210)) = box29675_9_gram54_run0 := by decide +kernel

private theorem box29675_9_gram54_run : box29675_9_gram36_right.bind (run row29675Orientation.signs 1 0x8210) = box29675_9_gram54_run0 :=
  box29675_9_gram54_run0_eq

def box29675_9_gram54 : Tree 12 := .close 1 0x8210
private theorem box29675_9_gram54_checked : box29675_9_gram54.checkToFrom row29675Orientation.signs (fun _ => false) box29675_9_gram36_right = true :=
  Tree.checkToFrom_close_eq box29675_9_gram54_run (by decide +kernel)

def box29675_9_gram36 : Tree 12 := .split 0 0x0 0 8 (137445986011323) box29675_9_gram37 box29675_9_gram54
private theorem box29675_9_gram36_checked : box29675_9_gram36.checkToFrom row29675Orientation.signs (fun _ => false) box29675_9_gram34_right = true :=
  Tree.checkToFrom_split_eq box29675_9_gram36_run box29675_9_gram36_left_eq box29675_9_gram36_right_eq box29675_9_gram37_checked box29675_9_gram54_checked

def box29675_9_gram34 : Tree 12 := .split 0 0x0 1 8 (-91425377394320) box29675_9_gram35 box29675_9_gram36
private theorem box29675_9_gram34_checked : box29675_9_gram34.checkToFrom row29675Orientation.signs (fun _ => false) box29675_9_gram33_left = true :=
  Tree.checkToFrom_split_eq box29675_9_gram34_run box29675_9_gram34_left_eq box29675_9_gram34_right_eq box29675_9_gram35_checked box29675_9_gram36_checked

private def box29675_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram33_right.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_9_gram55_run0 : Option (Grid 12) := box29675_9_gram55_run0Rows.map Grid.ofRows
private theorem box29675_9_gram55_run0_eq : (box29675_9_gram33_right.bind (run row29675Orientation.signs 1 0x8210)) = box29675_9_gram55_run0 := by decide +kernel

private theorem box29675_9_gram55_run : box29675_9_gram33_right.bind (run row29675Orientation.signs 1 0x8210) = box29675_9_gram55_run0 :=
  box29675_9_gram55_run0_eq

def box29675_9_gram55 : Tree 12 := .close 1 0x8210
private theorem box29675_9_gram55_checked : box29675_9_gram55.checkToFrom row29675Orientation.signs (fun _ => false) box29675_9_gram33_right = true :=
  Tree.checkToFrom_close_eq box29675_9_gram55_run (by decide +kernel)

def box29675_9_gram33 : Tree 12 := .split 2 0xb8919081 0 8 (159346052259352) box29675_9_gram34 box29675_9_gram55
private theorem box29675_9_gram33_checked : box29675_9_gram33.checkToFrom row29675Orientation.signs (fun _ => false) box29675_9_gram32_left = true :=
  Tree.checkToFrom_split_eq box29675_9_gram33_run box29675_9_gram33_left_eq box29675_9_gram33_right_eq box29675_9_gram34_checked box29675_9_gram55_checked

private def box29675_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram32_right.bind (run row29675Orientation.signs 11 0x54818154548181545481815454818154548181545481))).map Grid.toRows)
private def box29675_9_gram56_run0 : Option (Grid 12) := box29675_9_gram56_run0Rows.map Grid.ofRows
private theorem box29675_9_gram56_run0_eq : (box29675_9_gram32_right.bind (run row29675Orientation.signs 11 0x54818154548181545481815454818154548181545481)) = box29675_9_gram56_run0 := by decide +kernel

private theorem box29675_9_gram56_run : box29675_9_gram32_right.bind (run row29675Orientation.signs 11 0x54818154548181545481815454818154548181545481) = box29675_9_gram56_run0 :=
  box29675_9_gram56_run0_eq

def box29675_9_gram56 : Tree 12 := .close 11 0x54818154548181545481815454818154548181545481
private theorem box29675_9_gram56_checked : box29675_9_gram56.checkToFrom row29675Orientation.signs (fun _ => false) box29675_9_gram32_right = true :=
  Tree.checkToFrom_close_eq box29675_9_gram56_run (by decide +kernel)

def box29675_9_gram32 : Tree 12 := .split 0 0x0 1 8 (-69094882116934) box29675_9_gram33 box29675_9_gram56
theorem box29675_9_gram32_checked : box29675_9_gram32.checkToFrom row29675Orientation.signs (fun _ => false) box29675_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box29675_9_gram32_run box29675_9_gram32_left_eq box29675_9_gram32_right_eq box29675_9_gram33_checked box29675_9_gram56_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
