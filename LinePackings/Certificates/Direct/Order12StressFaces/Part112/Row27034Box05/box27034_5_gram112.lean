module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box05.Bounds

/-! # Gram checks for row 27034 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27034_5_gram112_run : box27034_5_gram111_left.bind (run row27034Orientation.signs 0 0x0) = box27034_5_gram111_left :=
  run_from_zero row27034Orientation.signs 0 box27034_5_gram111_left

private def box27034_5_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram111_left 0 0 4 6 (-112494026408898) false).map Grid.toRows)
private def box27034_5_gram112_left : Option (Grid 12) := box27034_5_gram112_leftRows.map Grid.ofRows
private theorem box27034_5_gram112_left_eq : splitChild? row27034Orientation.signs box27034_5_gram111_left 0 0 4 6 (-112494026408898) false = box27034_5_gram112_left := by decide +kernel

private def box27034_5_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram111_left 0 0 4 6 (-112494026408898) true).map Grid.toRows)
private def box27034_5_gram112_right : Option (Grid 12) := box27034_5_gram112_rightRows.map Grid.ofRows
private theorem box27034_5_gram112_right_eq : splitChild? row27034Orientation.signs box27034_5_gram111_left 0 0 4 6 (-112494026408898) true = box27034_5_gram112_right := by decide +kernel

private def box27034_5_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram112_left.bind (run row27034Orientation.signs 1 0xb496))).map Grid.toRows)
private def box27034_5_gram113_run0 : Option (Grid 12) := box27034_5_gram113_run0Rows.map Grid.ofRows
private theorem box27034_5_gram113_run0_eq : (box27034_5_gram112_left.bind (run row27034Orientation.signs 1 0xb496)) = box27034_5_gram113_run0 := by decide +kernel

private theorem box27034_5_gram113_run : box27034_5_gram112_left.bind (run row27034Orientation.signs 1 0xb496) = box27034_5_gram113_run0 :=
  box27034_5_gram113_run0_eq

private def box27034_5_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram113_run0 0 0 0 11 (63801106971717) false).map Grid.toRows)
private def box27034_5_gram113_left : Option (Grid 12) := box27034_5_gram113_leftRows.map Grid.ofRows
private theorem box27034_5_gram113_left_eq : splitChild? row27034Orientation.signs box27034_5_gram113_run0 0 0 0 11 (63801106971717) false = box27034_5_gram113_left := by decide +kernel

private def box27034_5_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram113_run0 0 0 0 11 (63801106971717) true).map Grid.toRows)
private def box27034_5_gram113_right : Option (Grid 12) := box27034_5_gram113_rightRows.map Grid.ofRows
private theorem box27034_5_gram113_right_eq : splitChild? row27034Orientation.signs box27034_5_gram113_run0 0 0 0 11 (63801106971717) true = box27034_5_gram113_right := by decide +kernel

private def box27034_5_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram113_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_5_gram114_run0 : Option (Grid 12) := box27034_5_gram114_run0Rows.map Grid.ofRows
private theorem box27034_5_gram114_run0_eq : (box27034_5_gram113_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_5_gram114_run0 := by decide +kernel

private theorem box27034_5_gram114_run : box27034_5_gram113_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_5_gram114_run0 :=
  box27034_5_gram114_run0_eq

private def box27034_5_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram114_run0 0 0 0 6 (65738790323292) false).map Grid.toRows)
private def box27034_5_gram114_left : Option (Grid 12) := box27034_5_gram114_leftRows.map Grid.ofRows
private theorem box27034_5_gram114_left_eq : splitChild? row27034Orientation.signs box27034_5_gram114_run0 0 0 0 6 (65738790323292) false = box27034_5_gram114_left := by decide +kernel

private def box27034_5_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram114_run0 0 0 0 6 (65738790323292) true).map Grid.toRows)
private def box27034_5_gram114_right : Option (Grid 12) := box27034_5_gram114_rightRows.map Grid.ofRows
private theorem box27034_5_gram114_right_eq : splitChild? row27034Orientation.signs box27034_5_gram114_run0 0 0 0 6 (65738790323292) true = box27034_5_gram114_right := by decide +kernel

private def box27034_5_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram114_left.bind (run row27034Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box27034_5_gram115_run0 : Option (Grid 12) := box27034_5_gram115_run0Rows.map Grid.ofRows
private theorem box27034_5_gram115_run0_eq : (box27034_5_gram114_left.bind (run row27034Orientation.signs 1 0x90b6)) = box27034_5_gram115_run0 := by decide +kernel

private theorem box27034_5_gram115_run : box27034_5_gram114_left.bind (run row27034Orientation.signs 1 0x90b6) = box27034_5_gram115_run0 :=
  box27034_5_gram115_run0_eq

private def box27034_5_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram115_run0 0 0 4 6 (-159249262494504) false).map Grid.toRows)
private def box27034_5_gram115_left : Option (Grid 12) := box27034_5_gram115_leftRows.map Grid.ofRows
private theorem box27034_5_gram115_left_eq : splitChild? row27034Orientation.signs box27034_5_gram115_run0 0 0 4 6 (-159249262494504) false = box27034_5_gram115_left := by decide +kernel

private def box27034_5_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram115_run0 0 0 4 6 (-159249262494504) true).map Grid.toRows)
private def box27034_5_gram115_right : Option (Grid 12) := box27034_5_gram115_rightRows.map Grid.ofRows
private theorem box27034_5_gram115_right_eq : splitChild? row27034Orientation.signs box27034_5_gram115_run0 0 0 4 6 (-159249262494504) true = box27034_5_gram115_right := by decide +kernel

private def box27034_5_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram115_left.bind (run row27034Orientation.signs 4 0xb496b940b496b460))).map Grid.toRows)
private def box27034_5_gram116_run0 : Option (Grid 12) := box27034_5_gram116_run0Rows.map Grid.ofRows
private theorem box27034_5_gram116_run0_eq : (box27034_5_gram115_left.bind (run row27034Orientation.signs 4 0xb496b940b496b460)) = box27034_5_gram116_run0 := by decide +kernel

private theorem box27034_5_gram116_run : box27034_5_gram115_left.bind (run row27034Orientation.signs 4 0xb496b940b496b460) = box27034_5_gram116_run0 :=
  box27034_5_gram116_run0_eq

def box27034_5_gram116 : Tree 12 := .close 4 0xb496b940b496b460
private theorem box27034_5_gram116_checked : box27034_5_gram116.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram115_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram116_run (by decide +kernel)

private def box27034_5_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram115_right.bind (run row27034Orientation.signs 6 0xb06464b9b496b96464b0b460))).map Grid.toRows)
private def box27034_5_gram117_run0 : Option (Grid 12) := box27034_5_gram117_run0Rows.map Grid.ofRows
private theorem box27034_5_gram117_run0_eq : (box27034_5_gram115_right.bind (run row27034Orientation.signs 6 0xb06464b9b496b96464b0b460)) = box27034_5_gram117_run0 := by decide +kernel

private theorem box27034_5_gram117_run : box27034_5_gram115_right.bind (run row27034Orientation.signs 6 0xb06464b9b496b96464b0b460) = box27034_5_gram117_run0 :=
  box27034_5_gram117_run0_eq

def box27034_5_gram117 : Tree 12 := .close 6 0xb06464b9b496b96464b0b460
private theorem box27034_5_gram117_checked : box27034_5_gram117.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram115_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram117_run (by decide +kernel)

def box27034_5_gram115 : Tree 12 := .split 1 0x90b6 4 6 (-159249262494504) box27034_5_gram116 box27034_5_gram117
private theorem box27034_5_gram115_checked : box27034_5_gram115.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram114_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram115_run box27034_5_gram115_left_eq box27034_5_gram115_right_eq box27034_5_gram116_checked box27034_5_gram117_checked

private theorem box27034_5_gram118_run : box27034_5_gram114_right.bind (run row27034Orientation.signs 0 0x0) = box27034_5_gram114_right :=
  run_from_zero row27034Orientation.signs 0 box27034_5_gram114_right

private def box27034_5_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram114_right 0 0 4 6 (-159249262494504) false).map Grid.toRows)
private def box27034_5_gram118_left : Option (Grid 12) := box27034_5_gram118_leftRows.map Grid.ofRows
private theorem box27034_5_gram118_left_eq : splitChild? row27034Orientation.signs box27034_5_gram114_right 0 0 4 6 (-159249262494504) false = box27034_5_gram118_left := by decide +kernel

private def box27034_5_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram114_right 0 0 4 6 (-159249262494504) true).map Grid.toRows)
private def box27034_5_gram118_right : Option (Grid 12) := box27034_5_gram118_rightRows.map Grid.ofRows
private theorem box27034_5_gram118_right_eq : splitChild? row27034Orientation.signs box27034_5_gram114_right 0 0 4 6 (-159249262494504) true = box27034_5_gram118_right := by decide +kernel

private def box27034_5_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram118_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_5_gram119_run0 : Option (Grid 12) := box27034_5_gram119_run0Rows.map Grid.ofRows
private theorem box27034_5_gram119_run0_eq : (box27034_5_gram118_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_5_gram119_run0 := by decide +kernel

private theorem box27034_5_gram119_run : box27034_5_gram118_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_5_gram119_run0 :=
  box27034_5_gram119_run0_eq

private def box27034_5_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram119_run0 0 0 0 11 (40100541703651) false).map Grid.toRows)
private def box27034_5_gram119_left : Option (Grid 12) := box27034_5_gram119_leftRows.map Grid.ofRows
private theorem box27034_5_gram119_left_eq : splitChild? row27034Orientation.signs box27034_5_gram119_run0 0 0 0 11 (40100541703651) false = box27034_5_gram119_left := by decide +kernel

private def box27034_5_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram119_run0 0 0 0 11 (40100541703651) true).map Grid.toRows)
private def box27034_5_gram119_right : Option (Grid 12) := box27034_5_gram119_rightRows.map Grid.ofRows
private theorem box27034_5_gram119_right_eq : splitChild? row27034Orientation.signs box27034_5_gram119_run0 0 0 0 11 (40100541703651) true = box27034_5_gram119_right := by decide +kernel

private theorem box27034_5_gram120_run : box27034_5_gram119_left.bind (run row27034Orientation.signs 0 0x0) = box27034_5_gram119_left :=
  run_from_zero row27034Orientation.signs 0 box27034_5_gram119_left

private def box27034_5_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram119_left 0 0 0 6 (89116408366095) false).map Grid.toRows)
private def box27034_5_gram120_left : Option (Grid 12) := box27034_5_gram120_leftRows.map Grid.ofRows
private theorem box27034_5_gram120_left_eq : splitChild? row27034Orientation.signs box27034_5_gram119_left 0 0 0 6 (89116408366095) false = box27034_5_gram120_left := by decide +kernel

private def box27034_5_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram119_left 0 0 0 6 (89116408366095) true).map Grid.toRows)
private def box27034_5_gram120_right : Option (Grid 12) := box27034_5_gram120_rightRows.map Grid.ofRows
private theorem box27034_5_gram120_right_eq : splitChild? row27034Orientation.signs box27034_5_gram119_left 0 0 0 6 (89116408366095) true = box27034_5_gram120_right := by decide +kernel

private def box27034_5_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram120_left.bind (run row27034Orientation.signs 20 0x409690b4b490b940906292b092b3904393646340631061b0b3403240b14090b6b96442b0b460b260))).map Grid.toRows)
private def box27034_5_gram121_run0 : Option (Grid 12) := box27034_5_gram121_run0Rows.map Grid.ofRows
private theorem box27034_5_gram121_run0_eq : (box27034_5_gram120_left.bind (run row27034Orientation.signs 20 0x409690b4b490b940906292b092b3904393646340631061b0b3403240b14090b6b96442b0b460b260)) = box27034_5_gram121_run0 := by decide +kernel

private theorem box27034_5_gram121_run : box27034_5_gram120_left.bind (run row27034Orientation.signs 20 0x409690b4b490b940906292b092b3904393646340631061b0b3403240b14090b6b96442b0b460b260) = box27034_5_gram121_run0 :=
  box27034_5_gram121_run0_eq

def box27034_5_gram121 : Tree 12 := .close 20 0x409690b4b490b940906292b092b3904393646340631061b0b3403240b14090b6b96442b0b460b260
private theorem box27034_5_gram121_checked : box27034_5_gram121.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram120_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram121_run (by decide +kernel)

private def box27034_5_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram120_right.bind (run row27034Orientation.signs 2 0x90b6b260))).map Grid.toRows)
private def box27034_5_gram122_run0 : Option (Grid 12) := box27034_5_gram122_run0Rows.map Grid.ofRows
private theorem box27034_5_gram122_run0_eq : (box27034_5_gram120_right.bind (run row27034Orientation.signs 2 0x90b6b260)) = box27034_5_gram122_run0 := by decide +kernel

private theorem box27034_5_gram122_run : box27034_5_gram120_right.bind (run row27034Orientation.signs 2 0x90b6b260) = box27034_5_gram122_run0 :=
  box27034_5_gram122_run0_eq

private def box27034_5_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram122_run0 0 0 4 6 (-182626880537307) false).map Grid.toRows)
private def box27034_5_gram122_left : Option (Grid 12) := box27034_5_gram122_leftRows.map Grid.ofRows
private theorem box27034_5_gram122_left_eq : splitChild? row27034Orientation.signs box27034_5_gram122_run0 0 0 4 6 (-182626880537307) false = box27034_5_gram122_left := by decide +kernel

private def box27034_5_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram122_run0 0 0 4 6 (-182626880537307) true).map Grid.toRows)
private def box27034_5_gram122_right : Option (Grid 12) := box27034_5_gram122_rightRows.map Grid.ofRows
private theorem box27034_5_gram122_right_eq : splitChild? row27034Orientation.signs box27034_5_gram122_run0 0 0 4 6 (-182626880537307) true = box27034_5_gram122_right := by decide +kernel

private def box27034_5_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram122_left.bind (run row27034Orientation.signs 7 0xb92092b690b4b9649062b496b460))).map Grid.toRows)
private def box27034_5_gram123_run0 : Option (Grid 12) := box27034_5_gram123_run0Rows.map Grid.ofRows
private theorem box27034_5_gram123_run0_eq : (box27034_5_gram122_left.bind (run row27034Orientation.signs 7 0xb92092b690b4b9649062b496b460)) = box27034_5_gram123_run0 := by decide +kernel

private theorem box27034_5_gram123_run : box27034_5_gram122_left.bind (run row27034Orientation.signs 7 0xb92092b690b4b9649062b496b460) = box27034_5_gram123_run0 :=
  box27034_5_gram123_run0_eq

def box27034_5_gram123 : Tree 12 := .close 7 0xb92092b690b4b9649062b496b460
private theorem box27034_5_gram123_checked : box27034_5_gram123.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram122_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram123_run (by decide +kernel)

private def box27034_5_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram122_right.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b460))).map Grid.toRows)
private def box27034_5_gram124_run0 : Option (Grid 12) := box27034_5_gram124_run0Rows.map Grid.ofRows
private theorem box27034_5_gram124_run0_eq : (box27034_5_gram122_right.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b460)) = box27034_5_gram124_run0 := by decide +kernel

private theorem box27034_5_gram124_run : box27034_5_gram122_right.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b460) = box27034_5_gram124_run0 :=
  box27034_5_gram124_run0_eq

def box27034_5_gram124 : Tree 12 := .close 6 0x209692b490b4b96442b0b460
private theorem box27034_5_gram124_checked : box27034_5_gram124.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram122_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram124_run (by decide +kernel)

def box27034_5_gram122 : Tree 12 := .split 2 0x90b6b260 4 6 (-182626880537307) box27034_5_gram123 box27034_5_gram124
private theorem box27034_5_gram122_checked : box27034_5_gram122.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram120_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram122_run box27034_5_gram122_left_eq box27034_5_gram122_right_eq box27034_5_gram123_checked box27034_5_gram124_checked

def box27034_5_gram120 : Tree 12 := .split 0 0x0 0 6 (89116408366095) box27034_5_gram121 box27034_5_gram122
private theorem box27034_5_gram120_checked : box27034_5_gram120.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram119_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram120_run box27034_5_gram120_left_eq box27034_5_gram120_right_eq box27034_5_gram121_checked box27034_5_gram122_checked

private def box27034_5_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram119_right.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_5_gram125_run0 : Option (Grid 12) := box27034_5_gram125_run0Rows.map Grid.ofRows
private theorem box27034_5_gram125_run0_eq : (box27034_5_gram119_right.bind (run row27034Orientation.signs 1 0xb410)) = box27034_5_gram125_run0 := by decide +kernel

private theorem box27034_5_gram125_run : box27034_5_gram119_right.bind (run row27034Orientation.signs 1 0xb410) = box27034_5_gram125_run0 :=
  box27034_5_gram125_run0_eq

private def box27034_5_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram125_run0 0 0 0 6 (89116408366095) false).map Grid.toRows)
private def box27034_5_gram125_left : Option (Grid 12) := box27034_5_gram125_leftRows.map Grid.ofRows
private theorem box27034_5_gram125_left_eq : splitChild? row27034Orientation.signs box27034_5_gram125_run0 0 0 0 6 (89116408366095) false = box27034_5_gram125_left := by decide +kernel

private def box27034_5_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram125_run0 0 0 0 6 (89116408366095) true).map Grid.toRows)
private def box27034_5_gram125_right : Option (Grid 12) := box27034_5_gram125_rightRows.map Grid.ofRows
private theorem box27034_5_gram125_right_eq : splitChild? row27034Orientation.signs box27034_5_gram125_run0 0 0 0 6 (89116408366095) true = box27034_5_gram125_right := by decide +kernel

private def box27034_5_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram125_left.bind (run row27034Orientation.signs 13 0x429692b3b940b340324090b6b964936464b042b0b460b2606340))).map Grid.toRows)
private def box27034_5_gram126_run0 : Option (Grid 12) := box27034_5_gram126_run0Rows.map Grid.ofRows
private theorem box27034_5_gram126_run0_eq : (box27034_5_gram125_left.bind (run row27034Orientation.signs 13 0x429692b3b940b340324090b6b964936464b042b0b460b2606340)) = box27034_5_gram126_run0 := by decide +kernel

private theorem box27034_5_gram126_run : box27034_5_gram125_left.bind (run row27034Orientation.signs 13 0x429692b3b940b340324090b6b964936464b042b0b460b2606340) = box27034_5_gram126_run0 :=
  box27034_5_gram126_run0_eq

def box27034_5_gram126 : Tree 12 := .close 13 0x429692b3b940b340324090b6b964936464b042b0b460b2606340
private theorem box27034_5_gram126_checked : box27034_5_gram126.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram125_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram126_run (by decide +kernel)

private def box27034_5_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram125_right.bind (run row27034Orientation.signs 2 0xb460b260))).map Grid.toRows)
private def box27034_5_gram127_run0 : Option (Grid 12) := box27034_5_gram127_run0Rows.map Grid.ofRows
private theorem box27034_5_gram127_run0_eq : (box27034_5_gram125_right.bind (run row27034Orientation.signs 2 0xb460b260)) = box27034_5_gram127_run0 := by decide +kernel

private theorem box27034_5_gram127_run : box27034_5_gram125_right.bind (run row27034Orientation.signs 2 0xb460b260) = box27034_5_gram127_run0 :=
  box27034_5_gram127_run0_eq

private def box27034_5_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram127_run0 0 0 4 6 (-182626880537307) false).map Grid.toRows)
private def box27034_5_gram127_left : Option (Grid 12) := box27034_5_gram127_leftRows.map Grid.ofRows
private theorem box27034_5_gram127_left_eq : splitChild? row27034Orientation.signs box27034_5_gram127_run0 0 0 4 6 (-182626880537307) false = box27034_5_gram127_left := by decide +kernel

private def box27034_5_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram127_run0 0 0 4 6 (-182626880537307) true).map Grid.toRows)
private def box27034_5_gram127_right : Option (Grid 12) := box27034_5_gram127_rightRows.map Grid.ofRows
private theorem box27034_5_gram127_right_eq : splitChild? row27034Orientation.signs box27034_5_gram127_run0 0 0 4 6 (-182626880537307) true = box27034_5_gram127_right := by decide +kernel

private def box27034_5_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram127_left.bind (run row27034Orientation.signs 7 0x209692b490b4b96442b090b6b496))).map Grid.toRows)
private def box27034_5_gram128_run0 : Option (Grid 12) := box27034_5_gram128_run0Rows.map Grid.ofRows
private theorem box27034_5_gram128_run0_eq : (box27034_5_gram127_left.bind (run row27034Orientation.signs 7 0x209692b490b4b96442b090b6b496)) = box27034_5_gram128_run0 := by decide +kernel

private theorem box27034_5_gram128_run : box27034_5_gram127_left.bind (run row27034Orientation.signs 7 0x209692b490b4b96442b090b6b496) = box27034_5_gram128_run0 :=
  box27034_5_gram128_run0_eq

def box27034_5_gram128 : Tree 12 := .close 7 0x209692b490b4b96442b090b6b496
private theorem box27034_5_gram128_checked : box27034_5_gram128.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram127_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram128_run (by decide +kernel)

private def box27034_5_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram127_right.bind (run row27034Orientation.signs 4 0xb294b96442b0b460))).map Grid.toRows)
private def box27034_5_gram129_run0 : Option (Grid 12) := box27034_5_gram129_run0Rows.map Grid.ofRows
private theorem box27034_5_gram129_run0_eq : (box27034_5_gram127_right.bind (run row27034Orientation.signs 4 0xb294b96442b0b460)) = box27034_5_gram129_run0 := by decide +kernel

private theorem box27034_5_gram129_run : box27034_5_gram127_right.bind (run row27034Orientation.signs 4 0xb294b96442b0b460) = box27034_5_gram129_run0 :=
  box27034_5_gram129_run0_eq

def box27034_5_gram129 : Tree 12 := .close 4 0xb294b96442b0b460
private theorem box27034_5_gram129_checked : box27034_5_gram129.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram127_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram129_run (by decide +kernel)

def box27034_5_gram127 : Tree 12 := .split 2 0xb460b260 4 6 (-182626880537307) box27034_5_gram128 box27034_5_gram129
private theorem box27034_5_gram127_checked : box27034_5_gram127.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram125_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram127_run box27034_5_gram127_left_eq box27034_5_gram127_right_eq box27034_5_gram128_checked box27034_5_gram129_checked

def box27034_5_gram125 : Tree 12 := .split 1 0xb410 0 6 (89116408366095) box27034_5_gram126 box27034_5_gram127
private theorem box27034_5_gram125_checked : box27034_5_gram125.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram119_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram125_run box27034_5_gram125_left_eq box27034_5_gram125_right_eq box27034_5_gram126_checked box27034_5_gram127_checked

def box27034_5_gram119 : Tree 12 := .split 2 0xb4966394 0 11 (40100541703651) box27034_5_gram120 box27034_5_gram125
private theorem box27034_5_gram119_checked : box27034_5_gram119.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram118_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram119_run box27034_5_gram119_left_eq box27034_5_gram119_right_eq box27034_5_gram120_checked box27034_5_gram125_checked

private theorem box27034_5_gram130_run : box27034_5_gram118_right.bind (run row27034Orientation.signs 0 0x0) = box27034_5_gram118_right :=
  run_from_zero row27034Orientation.signs 0 box27034_5_gram118_right

private def box27034_5_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram118_right 0 0 0 11 (40100541703651) false).map Grid.toRows)
private def box27034_5_gram130_left : Option (Grid 12) := box27034_5_gram130_leftRows.map Grid.ofRows
private theorem box27034_5_gram130_left_eq : splitChild? row27034Orientation.signs box27034_5_gram118_right 0 0 0 11 (40100541703651) false = box27034_5_gram130_left := by decide +kernel

private def box27034_5_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram118_right 0 0 0 11 (40100541703651) true).map Grid.toRows)
private def box27034_5_gram130_right : Option (Grid 12) := box27034_5_gram130_rightRows.map Grid.ofRows
private theorem box27034_5_gram130_right_eq : splitChild? row27034Orientation.signs box27034_5_gram118_right 0 0 0 11 (40100541703651) true = box27034_5_gram130_right := by decide +kernel

private def box27034_5_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram130_left.bind (run row27034Orientation.signs 13 0x429692b3b96393646340631032b061b0b340b14042b0b460b260))).map Grid.toRows)
private def box27034_5_gram131_run0 : Option (Grid 12) := box27034_5_gram131_run0Rows.map Grid.ofRows
private theorem box27034_5_gram131_run0_eq : (box27034_5_gram130_left.bind (run row27034Orientation.signs 13 0x429692b3b96393646340631032b061b0b340b14042b0b460b260)) = box27034_5_gram131_run0 := by decide +kernel

private theorem box27034_5_gram131_run : box27034_5_gram130_left.bind (run row27034Orientation.signs 13 0x429692b3b96393646340631032b061b0b340b14042b0b460b260) = box27034_5_gram131_run0 :=
  box27034_5_gram131_run0_eq

def box27034_5_gram131 : Tree 12 := .close 13 0x429692b3b96393646340631032b061b0b340b14042b0b460b260
private theorem box27034_5_gram131_checked : box27034_5_gram131.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram130_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram131_run (by decide +kernel)

private def box27034_5_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram130_right.bind (run row27034Orientation.signs 13 0x429692b3b96393646340631032b061b0b340b14042b0b460b260))).map Grid.toRows)
private def box27034_5_gram132_run0 : Option (Grid 12) := box27034_5_gram132_run0Rows.map Grid.ofRows
private theorem box27034_5_gram132_run0_eq : (box27034_5_gram130_right.bind (run row27034Orientation.signs 13 0x429692b3b96393646340631032b061b0b340b14042b0b460b260)) = box27034_5_gram132_run0 := by decide +kernel

private theorem box27034_5_gram132_run : box27034_5_gram130_right.bind (run row27034Orientation.signs 13 0x429692b3b96393646340631032b061b0b340b14042b0b460b260) = box27034_5_gram132_run0 :=
  box27034_5_gram132_run0_eq

def box27034_5_gram132 : Tree 12 := .close 13 0x429692b3b96393646340631032b061b0b340b14042b0b460b260
private theorem box27034_5_gram132_checked : box27034_5_gram132.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram130_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram132_run (by decide +kernel)

def box27034_5_gram130 : Tree 12 := .split 0 0x0 0 11 (40100541703651) box27034_5_gram131 box27034_5_gram132
private theorem box27034_5_gram130_checked : box27034_5_gram130.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram118_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram130_run box27034_5_gram130_left_eq box27034_5_gram130_right_eq box27034_5_gram131_checked box27034_5_gram132_checked

def box27034_5_gram118 : Tree 12 := .split 0 0x0 4 6 (-159249262494504) box27034_5_gram119 box27034_5_gram130
private theorem box27034_5_gram118_checked : box27034_5_gram118.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram114_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram118_run box27034_5_gram118_left_eq box27034_5_gram118_right_eq box27034_5_gram119_checked box27034_5_gram130_checked

def box27034_5_gram114 : Tree 12 := .split 1 0xb410 0 6 (65738790323292) box27034_5_gram115 box27034_5_gram118
private theorem box27034_5_gram114_checked : box27034_5_gram114.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram113_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram114_run box27034_5_gram114_left_eq box27034_5_gram114_right_eq box27034_5_gram115_checked box27034_5_gram118_checked

private theorem box27034_5_gram133_run : box27034_5_gram113_right.bind (run row27034Orientation.signs 0 0x0) = box27034_5_gram113_right :=
  run_from_zero row27034Orientation.signs 0 box27034_5_gram113_right

private def box27034_5_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram113_right 0 0 0 6 (65738790323292) false).map Grid.toRows)
private def box27034_5_gram133_left : Option (Grid 12) := box27034_5_gram133_leftRows.map Grid.ofRows
private theorem box27034_5_gram133_left_eq : splitChild? row27034Orientation.signs box27034_5_gram113_right 0 0 0 6 (65738790323292) false = box27034_5_gram133_left := by decide +kernel

private def box27034_5_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram113_right 0 0 0 6 (65738790323292) true).map Grid.toRows)
private def box27034_5_gram133_right : Option (Grid 12) := box27034_5_gram133_rightRows.map Grid.ofRows
private theorem box27034_5_gram133_right_eq : splitChild? row27034Orientation.signs box27034_5_gram113_right 0 0 0 6 (65738790323292) true = box27034_5_gram133_right := by decide +kernel

private theorem box27034_5_gram134_run : box27034_5_gram133_left.bind (run row27034Orientation.signs 0 0x0) = box27034_5_gram133_left :=
  run_from_zero row27034Orientation.signs 0 box27034_5_gram133_left

private def box27034_5_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram133_left 0 0 4 6 (-159249262494504) false).map Grid.toRows)
private def box27034_5_gram134_left : Option (Grid 12) := box27034_5_gram134_leftRows.map Grid.ofRows
private theorem box27034_5_gram134_left_eq : splitChild? row27034Orientation.signs box27034_5_gram133_left 0 0 4 6 (-159249262494504) false = box27034_5_gram134_left := by decide +kernel

private def box27034_5_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram133_left 0 0 4 6 (-159249262494504) true).map Grid.toRows)
private def box27034_5_gram134_right : Option (Grid 12) := box27034_5_gram134_rightRows.map Grid.ofRows
private theorem box27034_5_gram134_right_eq : splitChild? row27034Orientation.signs box27034_5_gram133_left 0 0 4 6 (-159249262494504) true = box27034_5_gram134_right := by decide +kernel

private def box27034_5_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram134_left.bind (run row27034Orientation.signs 1 0xb496))).map Grid.toRows)
private def box27034_5_gram135_run0 : Option (Grid 12) := box27034_5_gram135_run0Rows.map Grid.ofRows
private theorem box27034_5_gram135_run0_eq : (box27034_5_gram134_left.bind (run row27034Orientation.signs 1 0xb496)) = box27034_5_gram135_run0 := by decide +kernel

private theorem box27034_5_gram135_run : box27034_5_gram134_left.bind (run row27034Orientation.signs 1 0xb496) = box27034_5_gram135_run0 :=
  box27034_5_gram135_run0_eq

private def box27034_5_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram135_run0 0 0 0 11 (87501672239782) false).map Grid.toRows)
private def box27034_5_gram135_left : Option (Grid 12) := box27034_5_gram135_leftRows.map Grid.ofRows
private theorem box27034_5_gram135_left_eq : splitChild? row27034Orientation.signs box27034_5_gram135_run0 0 0 0 11 (87501672239782) false = box27034_5_gram135_left := by decide +kernel

private def box27034_5_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram135_run0 0 0 0 11 (87501672239782) true).map Grid.toRows)
private def box27034_5_gram135_right : Option (Grid 12) := box27034_5_gram135_rightRows.map Grid.ofRows
private theorem box27034_5_gram135_right_eq : splitChild? row27034Orientation.signs box27034_5_gram135_run0 0 0 0 11 (87501672239782) true = box27034_5_gram135_right := by decide +kernel

private def box27034_5_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram135_left.bind (run row27034Orientation.signs 2 0x90b6b410))).map Grid.toRows)
private def box27034_5_gram136_run0 : Option (Grid 12) := box27034_5_gram136_run0Rows.map Grid.ofRows
private theorem box27034_5_gram136_run0_eq : (box27034_5_gram135_left.bind (run row27034Orientation.signs 2 0x90b6b410)) = box27034_5_gram136_run0 := by decide +kernel

private theorem box27034_5_gram136_run : box27034_5_gram135_left.bind (run row27034Orientation.signs 2 0x90b6b410) = box27034_5_gram136_run0 :=
  box27034_5_gram136_run0_eq

private def box27034_5_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram136_run0 0 0 0 6 (42361172280489) false).map Grid.toRows)
private def box27034_5_gram136_left : Option (Grid 12) := box27034_5_gram136_leftRows.map Grid.ofRows
private theorem box27034_5_gram136_left_eq : splitChild? row27034Orientation.signs box27034_5_gram136_run0 0 0 0 6 (42361172280489) false = box27034_5_gram136_left := by decide +kernel

private def box27034_5_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram136_run0 0 0 0 6 (42361172280489) true).map Grid.toRows)
private def box27034_5_gram136_right : Option (Grid 12) := box27034_5_gram136_rightRows.map Grid.ofRows
private theorem box27034_5_gram136_right_eq : splitChild? row27034Orientation.signs box27034_5_gram136_run0 0 0 0 6 (42361172280489) true = box27034_5_gram136_right := by decide +kernel

private def box27034_5_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram136_left.bind (run row27034Orientation.signs 6 0x109690b4b964b06464b0b460))).map Grid.toRows)
private def box27034_5_gram137_run0 : Option (Grid 12) := box27034_5_gram137_run0Rows.map Grid.ofRows
private theorem box27034_5_gram137_run0_eq : (box27034_5_gram136_left.bind (run row27034Orientation.signs 6 0x109690b4b964b06464b0b460)) = box27034_5_gram137_run0 := by decide +kernel

private theorem box27034_5_gram137_run : box27034_5_gram136_left.bind (run row27034Orientation.signs 6 0x109690b4b964b06464b0b460) = box27034_5_gram137_run0 :=
  box27034_5_gram137_run0_eq

def box27034_5_gram137 : Tree 12 := .close 6 0x109690b4b964b06464b0b460
private theorem box27034_5_gram137_checked : box27034_5_gram137.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram136_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram137_run (by decide +kernel)

private def box27034_5_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram136_right.bind (run row27034Orientation.signs 5 0x109690b4b96464b0b460))).map Grid.toRows)
private def box27034_5_gram138_run0 : Option (Grid 12) := box27034_5_gram138_run0Rows.map Grid.ofRows
private theorem box27034_5_gram138_run0_eq : (box27034_5_gram136_right.bind (run row27034Orientation.signs 5 0x109690b4b96464b0b460)) = box27034_5_gram138_run0 := by decide +kernel

private theorem box27034_5_gram138_run : box27034_5_gram136_right.bind (run row27034Orientation.signs 5 0x109690b4b96464b0b460) = box27034_5_gram138_run0 :=
  box27034_5_gram138_run0_eq

def box27034_5_gram138 : Tree 12 := .close 5 0x109690b4b96464b0b460
private theorem box27034_5_gram138_checked : box27034_5_gram138.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram136_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram138_run (by decide +kernel)

def box27034_5_gram136 : Tree 12 := .split 2 0x90b6b410 0 6 (42361172280489) box27034_5_gram137 box27034_5_gram138
private theorem box27034_5_gram136_checked : box27034_5_gram136.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram135_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram136_run box27034_5_gram136_left_eq box27034_5_gram136_right_eq box27034_5_gram137_checked box27034_5_gram138_checked

private def box27034_5_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram135_right.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_5_gram139_run0 : Option (Grid 12) := box27034_5_gram139_run0Rows.map Grid.ofRows
private theorem box27034_5_gram139_run0_eq : (box27034_5_gram135_right.bind (run row27034Orientation.signs 1 0xb410)) = box27034_5_gram139_run0 := by decide +kernel

private theorem box27034_5_gram139_run : box27034_5_gram135_right.bind (run row27034Orientation.signs 1 0xb410) = box27034_5_gram139_run0 :=
  box27034_5_gram139_run0_eq

private def box27034_5_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram139_run0 0 0 0 6 (42361172280489) false).map Grid.toRows)
private def box27034_5_gram139_left : Option (Grid 12) := box27034_5_gram139_leftRows.map Grid.ofRows
private theorem box27034_5_gram139_left_eq : splitChild? row27034Orientation.signs box27034_5_gram139_run0 0 0 0 6 (42361172280489) false = box27034_5_gram139_left := by decide +kernel

private def box27034_5_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram139_run0 0 0 0 6 (42361172280489) true).map Grid.toRows)
private def box27034_5_gram139_right : Option (Grid 12) := box27034_5_gram139_rightRows.map Grid.ofRows
private theorem box27034_5_gram139_right_eq : splitChild? row27034Orientation.signs box27034_5_gram139_run0 0 0 0 6 (42361172280489) true = box27034_5_gram139_right := by decide +kernel

private theorem box27034_5_gram140_run : box27034_5_gram139_left.bind (run row27034Orientation.signs 0 0x0) = box27034_5_gram139_left :=
  run_from_zero row27034Orientation.signs 0 box27034_5_gram139_left

private def box27034_5_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram139_left 0 0 4 6 (-182626880537307) false).map Grid.toRows)
private def box27034_5_gram140_left : Option (Grid 12) := box27034_5_gram140_leftRows.map Grid.ofRows
private theorem box27034_5_gram140_left_eq : splitChild? row27034Orientation.signs box27034_5_gram139_left 0 0 4 6 (-182626880537307) false = box27034_5_gram140_left := by decide +kernel

private def box27034_5_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram139_left 0 0 4 6 (-182626880537307) true).map Grid.toRows)
private def box27034_5_gram140_right : Option (Grid 12) := box27034_5_gram140_rightRows.map Grid.ofRows
private theorem box27034_5_gram140_right_eq : splitChild? row27034Orientation.signs box27034_5_gram139_left 0 0 4 6 (-182626880537307) true = box27034_5_gram140_right := by decide +kernel

private def box27034_5_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram140_left.bind (run row27034Orientation.signs 3 0x64b0b460b496))).map Grid.toRows)
private def box27034_5_gram141_run0 : Option (Grid 12) := box27034_5_gram141_run0Rows.map Grid.ofRows
private theorem box27034_5_gram141_run0_eq : (box27034_5_gram140_left.bind (run row27034Orientation.signs 3 0x64b0b460b496)) = box27034_5_gram141_run0 := by decide +kernel

private theorem box27034_5_gram141_run : box27034_5_gram140_left.bind (run row27034Orientation.signs 3 0x64b0b460b496) = box27034_5_gram141_run0 :=
  box27034_5_gram141_run0_eq

def box27034_5_gram141 : Tree 12 := .close 3 0x64b0b460b496
private theorem box27034_5_gram141_checked : box27034_5_gram141.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram140_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram141_run (by decide +kernel)

private def box27034_5_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram140_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_5_gram142_run0 : Option (Grid 12) := box27034_5_gram142_run0Rows.map Grid.ofRows
private theorem box27034_5_gram142_run0_eq : (box27034_5_gram140_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_5_gram142_run0 := by decide +kernel

private theorem box27034_5_gram142_run : box27034_5_gram140_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_5_gram142_run0 :=
  box27034_5_gram142_run0_eq

def box27034_5_gram142 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_5_gram142_checked : box27034_5_gram142.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram140_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram142_run (by decide +kernel)

def box27034_5_gram140 : Tree 12 := .split 0 0x0 4 6 (-182626880537307) box27034_5_gram141 box27034_5_gram142
private theorem box27034_5_gram140_checked : box27034_5_gram140.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram139_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram140_run box27034_5_gram140_left_eq box27034_5_gram140_right_eq box27034_5_gram141_checked box27034_5_gram142_checked

private theorem box27034_5_gram143_run : box27034_5_gram139_right.bind (run row27034Orientation.signs 0 0x0) = box27034_5_gram139_right :=
  run_from_zero row27034Orientation.signs 0 box27034_5_gram139_right

private def box27034_5_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram139_right 0 0 4 6 (-182626880537307) false).map Grid.toRows)
private def box27034_5_gram143_left : Option (Grid 12) := box27034_5_gram143_leftRows.map Grid.ofRows
private theorem box27034_5_gram143_left_eq : splitChild? row27034Orientation.signs box27034_5_gram139_right 0 0 4 6 (-182626880537307) false = box27034_5_gram143_left := by decide +kernel

private def box27034_5_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram139_right 0 0 4 6 (-182626880537307) true).map Grid.toRows)
private def box27034_5_gram143_right : Option (Grid 12) := box27034_5_gram143_rightRows.map Grid.ofRows
private theorem box27034_5_gram143_right_eq : splitChild? row27034Orientation.signs box27034_5_gram139_right 0 0 4 6 (-182626880537307) true = box27034_5_gram143_right := by decide +kernel

private def box27034_5_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram143_left.bind (run row27034Orientation.signs 3 0x64b0b460b496))).map Grid.toRows)
private def box27034_5_gram144_run0 : Option (Grid 12) := box27034_5_gram144_run0Rows.map Grid.ofRows
private theorem box27034_5_gram144_run0_eq : (box27034_5_gram143_left.bind (run row27034Orientation.signs 3 0x64b0b460b496)) = box27034_5_gram144_run0 := by decide +kernel

private theorem box27034_5_gram144_run : box27034_5_gram143_left.bind (run row27034Orientation.signs 3 0x64b0b460b496) = box27034_5_gram144_run0 :=
  box27034_5_gram144_run0_eq

def box27034_5_gram144 : Tree 12 := .close 3 0x64b0b460b496
private theorem box27034_5_gram144_checked : box27034_5_gram144.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram143_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram144_run (by decide +kernel)

private def box27034_5_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram143_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_5_gram145_run0 : Option (Grid 12) := box27034_5_gram145_run0Rows.map Grid.ofRows
private theorem box27034_5_gram145_run0_eq : (box27034_5_gram143_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_5_gram145_run0 := by decide +kernel

private theorem box27034_5_gram145_run : box27034_5_gram143_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_5_gram145_run0 :=
  box27034_5_gram145_run0_eq

def box27034_5_gram145 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_5_gram145_checked : box27034_5_gram145.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram143_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram145_run (by decide +kernel)

def box27034_5_gram143 : Tree 12 := .split 0 0x0 4 6 (-182626880537307) box27034_5_gram144 box27034_5_gram145
private theorem box27034_5_gram143_checked : box27034_5_gram143.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram139_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram143_run box27034_5_gram143_left_eq box27034_5_gram143_right_eq box27034_5_gram144_checked box27034_5_gram145_checked

def box27034_5_gram139 : Tree 12 := .split 1 0xb410 0 6 (42361172280489) box27034_5_gram140 box27034_5_gram143
private theorem box27034_5_gram139_checked : box27034_5_gram139.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram135_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram139_run box27034_5_gram139_left_eq box27034_5_gram139_right_eq box27034_5_gram140_checked box27034_5_gram143_checked

def box27034_5_gram135 : Tree 12 := .split 1 0xb496 0 11 (87501672239782) box27034_5_gram136 box27034_5_gram139
private theorem box27034_5_gram135_checked : box27034_5_gram135.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram134_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram135_run box27034_5_gram135_left_eq box27034_5_gram135_right_eq box27034_5_gram136_checked box27034_5_gram139_checked

private theorem box27034_5_gram146_run : box27034_5_gram134_right.bind (run row27034Orientation.signs 0 0x0) = box27034_5_gram134_right :=
  run_from_zero row27034Orientation.signs 0 box27034_5_gram134_right

private def box27034_5_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram134_right 0 0 0 11 (87501672239782) false).map Grid.toRows)
private def box27034_5_gram146_left : Option (Grid 12) := box27034_5_gram146_leftRows.map Grid.ofRows
private theorem box27034_5_gram146_left_eq : splitChild? row27034Orientation.signs box27034_5_gram134_right 0 0 0 11 (87501672239782) false = box27034_5_gram146_left := by decide +kernel

private def box27034_5_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram134_right 0 0 0 11 (87501672239782) true).map Grid.toRows)
private def box27034_5_gram146_right : Option (Grid 12) := box27034_5_gram146_rightRows.map Grid.ofRows
private theorem box27034_5_gram146_right_eq : splitChild? row27034Orientation.signs box27034_5_gram134_right 0 0 0 11 (87501672239782) true = box27034_5_gram146_right := by decide +kernel

private def box27034_5_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram146_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_5_gram147_run0 : Option (Grid 12) := box27034_5_gram147_run0Rows.map Grid.ofRows
private theorem box27034_5_gram147_run0_eq : (box27034_5_gram146_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_5_gram147_run0 := by decide +kernel

private theorem box27034_5_gram147_run : box27034_5_gram146_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_5_gram147_run0 :=
  box27034_5_gram147_run0_eq

private def box27034_5_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram147_run0 0 0 0 6 (42361172280489) false).map Grid.toRows)
private def box27034_5_gram147_left : Option (Grid 12) := box27034_5_gram147_leftRows.map Grid.ofRows
private theorem box27034_5_gram147_left_eq : splitChild? row27034Orientation.signs box27034_5_gram147_run0 0 0 0 6 (42361172280489) false = box27034_5_gram147_left := by decide +kernel

private def box27034_5_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram147_run0 0 0 0 6 (42361172280489) true).map Grid.toRows)
private def box27034_5_gram147_right : Option (Grid 12) := box27034_5_gram147_rightRows.map Grid.ofRows
private theorem box27034_5_gram147_right_eq : splitChild? row27034Orientation.signs box27034_5_gram147_run0 0 0 0 6 (42361172280489) true = box27034_5_gram147_right := by decide +kernel

private def box27034_5_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram147_left.bind (run row27034Orientation.signs 3 0xb49664b0b460))).map Grid.toRows)
private def box27034_5_gram148_run0 : Option (Grid 12) := box27034_5_gram148_run0Rows.map Grid.ofRows
private theorem box27034_5_gram148_run0_eq : (box27034_5_gram147_left.bind (run row27034Orientation.signs 3 0xb49664b0b460)) = box27034_5_gram148_run0 := by decide +kernel

private theorem box27034_5_gram148_run : box27034_5_gram147_left.bind (run row27034Orientation.signs 3 0xb49664b0b460) = box27034_5_gram148_run0 :=
  box27034_5_gram148_run0_eq

def box27034_5_gram148 : Tree 12 := .close 3 0xb49664b0b460
private theorem box27034_5_gram148_checked : box27034_5_gram148.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram147_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram148_run (by decide +kernel)

private def box27034_5_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram147_right.bind (run row27034Orientation.signs 3 0xb49664b0b460))).map Grid.toRows)
private def box27034_5_gram149_run0 : Option (Grid 12) := box27034_5_gram149_run0Rows.map Grid.ofRows
private theorem box27034_5_gram149_run0_eq : (box27034_5_gram147_right.bind (run row27034Orientation.signs 3 0xb49664b0b460)) = box27034_5_gram149_run0 := by decide +kernel

private theorem box27034_5_gram149_run : box27034_5_gram147_right.bind (run row27034Orientation.signs 3 0xb49664b0b460) = box27034_5_gram149_run0 :=
  box27034_5_gram149_run0_eq

def box27034_5_gram149 : Tree 12 := .close 3 0xb49664b0b460
private theorem box27034_5_gram149_checked : box27034_5_gram149.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram147_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram149_run (by decide +kernel)

def box27034_5_gram147 : Tree 12 := .split 1 0xb410 0 6 (42361172280489) box27034_5_gram148 box27034_5_gram149
private theorem box27034_5_gram147_checked : box27034_5_gram147.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram146_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram147_run box27034_5_gram147_left_eq box27034_5_gram147_right_eq box27034_5_gram148_checked box27034_5_gram149_checked

private theorem box27034_5_gram150_run : box27034_5_gram146_right.bind (run row27034Orientation.signs 0 0x0) = box27034_5_gram146_right :=
  run_from_zero row27034Orientation.signs 0 box27034_5_gram146_right

private def box27034_5_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram146_right 0 0 0 6 (42361172280489) false).map Grid.toRows)
private def box27034_5_gram150_left : Option (Grid 12) := box27034_5_gram150_leftRows.map Grid.ofRows
private theorem box27034_5_gram150_left_eq : splitChild? row27034Orientation.signs box27034_5_gram146_right 0 0 0 6 (42361172280489) false = box27034_5_gram150_left := by decide +kernel

private def box27034_5_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram146_right 0 0 0 6 (42361172280489) true).map Grid.toRows)
private def box27034_5_gram150_right : Option (Grid 12) := box27034_5_gram150_rightRows.map Grid.ofRows
private theorem box27034_5_gram150_right_eq : splitChild? row27034Orientation.signs box27034_5_gram146_right 0 0 0 6 (42361172280489) true = box27034_5_gram150_right := by decide +kernel

private def box27034_5_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram150_left.bind (run row27034Orientation.signs 12 0xb460b450541050415460504365b054605043546050b665b0))).map Grid.toRows)
private def box27034_5_gram151_run0 : Option (Grid 12) := box27034_5_gram151_run0Rows.map Grid.ofRows
private theorem box27034_5_gram151_run0_eq : (box27034_5_gram150_left.bind (run row27034Orientation.signs 12 0xb460b450541050415460504365b054605043546050b665b0)) = box27034_5_gram151_run0 := by decide +kernel

private theorem box27034_5_gram151_run : box27034_5_gram150_left.bind (run row27034Orientation.signs 12 0xb460b450541050415460504365b054605043546050b665b0) = box27034_5_gram151_run0 :=
  box27034_5_gram151_run0_eq

def box27034_5_gram151 : Tree 12 := .close 12 0xb460b450541050415460504365b054605043546050b665b0
private theorem box27034_5_gram151_checked : box27034_5_gram151.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram150_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram151_run (by decide +kernel)

private theorem box27034_5_gram152_run : box27034_5_gram150_right.bind (run row27034Orientation.signs 0 0x0) = box27034_5_gram150_right :=
  run_from_zero row27034Orientation.signs 0 box27034_5_gram150_right

private def box27034_5_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram150_right 0 0 4 6 (-135871644451701) false).map Grid.toRows)
private def box27034_5_gram152_left : Option (Grid 12) := box27034_5_gram152_leftRows.map Grid.ofRows
private theorem box27034_5_gram152_left_eq : splitChild? row27034Orientation.signs box27034_5_gram150_right 0 0 4 6 (-135871644451701) false = box27034_5_gram152_left := by decide +kernel

private def box27034_5_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram150_right 0 0 4 6 (-135871644451701) true).map Grid.toRows)
private def box27034_5_gram152_right : Option (Grid 12) := box27034_5_gram152_rightRows.map Grid.ofRows
private theorem box27034_5_gram152_right_eq : splitChild? row27034Orientation.signs box27034_5_gram150_right 0 0 4 6 (-135871644451701) true = box27034_5_gram152_right := by decide +kernel

private def box27034_5_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram152_left.bind (run row27034Orientation.signs 3 0x64b0b460b496))).map Grid.toRows)
private def box27034_5_gram153_run0 : Option (Grid 12) := box27034_5_gram153_run0Rows.map Grid.ofRows
private theorem box27034_5_gram153_run0_eq : (box27034_5_gram152_left.bind (run row27034Orientation.signs 3 0x64b0b460b496)) = box27034_5_gram153_run0 := by decide +kernel

private theorem box27034_5_gram153_run : box27034_5_gram152_left.bind (run row27034Orientation.signs 3 0x64b0b460b496) = box27034_5_gram153_run0 :=
  box27034_5_gram153_run0_eq

def box27034_5_gram153 : Tree 12 := .close 3 0x64b0b460b496
private theorem box27034_5_gram153_checked : box27034_5_gram153.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram152_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram153_run (by decide +kernel)

private def box27034_5_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram152_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_5_gram154_run0 : Option (Grid 12) := box27034_5_gram154_run0Rows.map Grid.ofRows
private theorem box27034_5_gram154_run0_eq : (box27034_5_gram152_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_5_gram154_run0 := by decide +kernel

private theorem box27034_5_gram154_run : box27034_5_gram152_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_5_gram154_run0 :=
  box27034_5_gram154_run0_eq

def box27034_5_gram154 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_5_gram154_checked : box27034_5_gram154.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram152_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram154_run (by decide +kernel)

def box27034_5_gram152 : Tree 12 := .split 0 0x0 4 6 (-135871644451701) box27034_5_gram153 box27034_5_gram154
private theorem box27034_5_gram152_checked : box27034_5_gram152.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram150_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram152_run box27034_5_gram152_left_eq box27034_5_gram152_right_eq box27034_5_gram153_checked box27034_5_gram154_checked

def box27034_5_gram150 : Tree 12 := .split 0 0x0 0 6 (42361172280489) box27034_5_gram151 box27034_5_gram152
private theorem box27034_5_gram150_checked : box27034_5_gram150.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram146_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram150_run box27034_5_gram150_left_eq box27034_5_gram150_right_eq box27034_5_gram151_checked box27034_5_gram152_checked

def box27034_5_gram146 : Tree 12 := .split 0 0x0 0 11 (87501672239782) box27034_5_gram147 box27034_5_gram150
private theorem box27034_5_gram146_checked : box27034_5_gram146.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram134_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram146_run box27034_5_gram146_left_eq box27034_5_gram146_right_eq box27034_5_gram147_checked box27034_5_gram150_checked

def box27034_5_gram134 : Tree 12 := .split 0 0x0 4 6 (-159249262494504) box27034_5_gram135 box27034_5_gram146
private theorem box27034_5_gram134_checked : box27034_5_gram134.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram133_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram134_run box27034_5_gram134_left_eq box27034_5_gram134_right_eq box27034_5_gram135_checked box27034_5_gram146_checked

private theorem box27034_5_gram155_run : box27034_5_gram133_right.bind (run row27034Orientation.signs 0 0x0) = box27034_5_gram133_right :=
  run_from_zero row27034Orientation.signs 0 box27034_5_gram133_right

private def box27034_5_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram133_right 0 0 4 6 (-159249262494504) false).map Grid.toRows)
private def box27034_5_gram155_left : Option (Grid 12) := box27034_5_gram155_leftRows.map Grid.ofRows
private theorem box27034_5_gram155_left_eq : splitChild? row27034Orientation.signs box27034_5_gram133_right 0 0 4 6 (-159249262494504) false = box27034_5_gram155_left := by decide +kernel

private def box27034_5_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram133_right 0 0 4 6 (-159249262494504) true).map Grid.toRows)
private def box27034_5_gram155_right : Option (Grid 12) := box27034_5_gram155_rightRows.map Grid.ofRows
private theorem box27034_5_gram155_right_eq : splitChild? row27034Orientation.signs box27034_5_gram133_right 0 0 4 6 (-159249262494504) true = box27034_5_gram155_right := by decide +kernel

private def box27034_5_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram155_left.bind (run row27034Orientation.signs 3 0xb49642966394))).map Grid.toRows)
private def box27034_5_gram156_run0 : Option (Grid 12) := box27034_5_gram156_run0Rows.map Grid.ofRows
private theorem box27034_5_gram156_run0_eq : (box27034_5_gram155_left.bind (run row27034Orientation.signs 3 0xb49642966394)) = box27034_5_gram156_run0 := by decide +kernel

private theorem box27034_5_gram156_run : box27034_5_gram155_left.bind (run row27034Orientation.signs 3 0xb49642966394) = box27034_5_gram156_run0 :=
  box27034_5_gram156_run0_eq

private def box27034_5_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram156_run0 0 0 0 11 (87501672239782) false).map Grid.toRows)
private def box27034_5_gram156_left : Option (Grid 12) := box27034_5_gram156_leftRows.map Grid.ofRows
private theorem box27034_5_gram156_left_eq : splitChild? row27034Orientation.signs box27034_5_gram156_run0 0 0 0 11 (87501672239782) false = box27034_5_gram156_left := by decide +kernel

private def box27034_5_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram156_run0 0 0 0 11 (87501672239782) true).map Grid.toRows)
private def box27034_5_gram156_right : Option (Grid 12) := box27034_5_gram156_rightRows.map Grid.ofRows
private theorem box27034_5_gram156_right_eq : splitChild? row27034Orientation.signs box27034_5_gram156_run0 0 0 0 11 (87501672239782) true = box27034_5_gram156_right := by decide +kernel

private def box27034_5_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram156_left.bind (run row27034Orientation.signs 2 0xb140b410))).map Grid.toRows)
private def box27034_5_gram157_run0 : Option (Grid 12) := box27034_5_gram157_run0Rows.map Grid.ofRows
private theorem box27034_5_gram157_run0_eq : (box27034_5_gram156_left.bind (run row27034Orientation.signs 2 0xb140b410)) = box27034_5_gram157_run0 := by decide +kernel

private theorem box27034_5_gram157_run : box27034_5_gram156_left.bind (run row27034Orientation.signs 2 0xb140b410) = box27034_5_gram157_run0 :=
  box27034_5_gram157_run0_eq

private def box27034_5_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram157_run0 0 0 0 6 (89116408366095) false).map Grid.toRows)
private def box27034_5_gram157_left : Option (Grid 12) := box27034_5_gram157_leftRows.map Grid.ofRows
private theorem box27034_5_gram157_left_eq : splitChild? row27034Orientation.signs box27034_5_gram157_run0 0 0 0 6 (89116408366095) false = box27034_5_gram157_left := by decide +kernel

private def box27034_5_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram157_run0 0 0 0 6 (89116408366095) true).map Grid.toRows)
private def box27034_5_gram157_right : Option (Grid 12) := box27034_5_gram157_rightRows.map Grid.ofRows
private theorem box27034_5_gram157_right_eq : splitChild? row27034Orientation.signs box27034_5_gram157_run0 0 0 0 6 (89116408366095) true = box27034_5_gram157_right := by decide +kernel

private def box27034_5_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram157_left.bind (run row27034Orientation.signs 3 0x904393646340))).map Grid.toRows)
private def box27034_5_gram158_run0 : Option (Grid 12) := box27034_5_gram158_run0Rows.map Grid.ofRows
private theorem box27034_5_gram158_run0_eq : (box27034_5_gram157_left.bind (run row27034Orientation.signs 3 0x904393646340)) = box27034_5_gram158_run0 := by decide +kernel

private theorem box27034_5_gram158_run : box27034_5_gram157_left.bind (run row27034Orientation.signs 3 0x904393646340) = box27034_5_gram158_run0 :=
  box27034_5_gram158_run0_eq

private def box27034_5_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram158_run0 0 0 4 6 (-182626880537307) false).map Grid.toRows)
private def box27034_5_gram158_left : Option (Grid 12) := box27034_5_gram158_leftRows.map Grid.ofRows
private theorem box27034_5_gram158_left_eq : splitChild? row27034Orientation.signs box27034_5_gram158_run0 0 0 4 6 (-182626880537307) false = box27034_5_gram158_left := by decide +kernel

private def box27034_5_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram158_run0 0 0 4 6 (-182626880537307) true).map Grid.toRows)
private def box27034_5_gram158_right : Option (Grid 12) := box27034_5_gram158_rightRows.map Grid.ofRows
private theorem box27034_5_gram158_right_eq : splitChild? row27034Orientation.signs box27034_5_gram158_run0 0 0 4 6 (-182626880537307) true = box27034_5_gram158_right := by decide +kernel

private def box27034_5_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram158_left.bind (run row27034Orientation.signs 5 0xb94090b6b496b964b460))).map Grid.toRows)
private def box27034_5_gram159_run0 : Option (Grid 12) := box27034_5_gram159_run0Rows.map Grid.ofRows
private theorem box27034_5_gram159_run0_eq : (box27034_5_gram158_left.bind (run row27034Orientation.signs 5 0xb94090b6b496b964b460)) = box27034_5_gram159_run0 := by decide +kernel

private theorem box27034_5_gram159_run : box27034_5_gram158_left.bind (run row27034Orientation.signs 5 0xb94090b6b496b964b460) = box27034_5_gram159_run0 :=
  box27034_5_gram159_run0_eq

def box27034_5_gram159 : Tree 12 := .close 5 0xb94090b6b496b964b460
private theorem box27034_5_gram159_checked : box27034_5_gram159.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram158_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram159_run (by decide +kernel)

private def box27034_5_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram158_right.bind (run row27034Orientation.signs 2 0xb064b460))).map Grid.toRows)
private def box27034_5_gram160_run0 : Option (Grid 12) := box27034_5_gram160_run0Rows.map Grid.ofRows
private theorem box27034_5_gram160_run0_eq : (box27034_5_gram158_right.bind (run row27034Orientation.signs 2 0xb064b460)) = box27034_5_gram160_run0 := by decide +kernel

private theorem box27034_5_gram160_run : box27034_5_gram158_right.bind (run row27034Orientation.signs 2 0xb064b460) = box27034_5_gram160_run0 :=
  box27034_5_gram160_run0_eq

def box27034_5_gram160 : Tree 12 := .close 2 0xb064b460
private theorem box27034_5_gram160_checked : box27034_5_gram160.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram158_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram160_run (by decide +kernel)

def box27034_5_gram158 : Tree 12 := .split 3 0x904393646340 4 6 (-182626880537307) box27034_5_gram159 box27034_5_gram160
private theorem box27034_5_gram158_checked : box27034_5_gram158.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram157_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram158_run box27034_5_gram158_left_eq box27034_5_gram158_right_eq box27034_5_gram159_checked box27034_5_gram160_checked

private def box27034_5_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram157_right.bind (run row27034Orientation.signs 5 0x4231321090b621b0b260))).map Grid.toRows)
private def box27034_5_gram161_run0 : Option (Grid 12) := box27034_5_gram161_run0Rows.map Grid.ofRows
private theorem box27034_5_gram161_run0_eq : (box27034_5_gram157_right.bind (run row27034Orientation.signs 5 0x4231321090b621b0b260)) = box27034_5_gram161_run0 := by decide +kernel

private theorem box27034_5_gram161_run : box27034_5_gram157_right.bind (run row27034Orientation.signs 5 0x4231321090b621b0b260) = box27034_5_gram161_run0 :=
  box27034_5_gram161_run0_eq

private def box27034_5_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram161_run0 0 0 4 6 (-182626880537307) false).map Grid.toRows)
private def box27034_5_gram161_left : Option (Grid 12) := box27034_5_gram161_leftRows.map Grid.ofRows
private theorem box27034_5_gram161_left_eq : splitChild? row27034Orientation.signs box27034_5_gram161_run0 0 0 4 6 (-182626880537307) false = box27034_5_gram161_left := by decide +kernel

private def box27034_5_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram161_run0 0 0 4 6 (-182626880537307) true).map Grid.toRows)
private def box27034_5_gram161_right : Option (Grid 12) := box27034_5_gram161_rightRows.map Grid.ofRows
private theorem box27034_5_gram161_right_eq : splitChild? row27034Orientation.signs box27034_5_gram161_run0 0 0 4 6 (-182626880537307) true = box27034_5_gram161_right := by decide +kernel

private def box27034_5_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram161_left.bind (run row27034Orientation.signs 10 0x429692b3b963b31093646340b140b49663944260))).map Grid.toRows)
private def box27034_5_gram162_run0 : Option (Grid 12) := box27034_5_gram162_run0Rows.map Grid.ofRows
private theorem box27034_5_gram162_run0_eq : (box27034_5_gram161_left.bind (run row27034Orientation.signs 10 0x429692b3b963b31093646340b140b49663944260)) = box27034_5_gram162_run0 := by decide +kernel

private theorem box27034_5_gram162_run : box27034_5_gram161_left.bind (run row27034Orientation.signs 10 0x429692b3b963b31093646340b140b49663944260) = box27034_5_gram162_run0 :=
  box27034_5_gram162_run0_eq

def box27034_5_gram162 : Tree 12 := .close 10 0x429692b3b963b31093646340b140b49663944260
private theorem box27034_5_gram162_checked : box27034_5_gram162.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram161_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram162_run (by decide +kernel)

private def box27034_5_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram161_right.bind (run row27034Orientation.signs 3 0xb094b964b460))).map Grid.toRows)
private def box27034_5_gram163_run0 : Option (Grid 12) := box27034_5_gram163_run0Rows.map Grid.ofRows
private theorem box27034_5_gram163_run0_eq : (box27034_5_gram161_right.bind (run row27034Orientation.signs 3 0xb094b964b460)) = box27034_5_gram163_run0 := by decide +kernel

private theorem box27034_5_gram163_run : box27034_5_gram161_right.bind (run row27034Orientation.signs 3 0xb094b964b460) = box27034_5_gram163_run0 :=
  box27034_5_gram163_run0_eq

def box27034_5_gram163 : Tree 12 := .close 3 0xb094b964b460
private theorem box27034_5_gram163_checked : box27034_5_gram163.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram161_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram163_run (by decide +kernel)

def box27034_5_gram161 : Tree 12 := .split 5 0x4231321090b621b0b260 4 6 (-182626880537307) box27034_5_gram162 box27034_5_gram163
private theorem box27034_5_gram161_checked : box27034_5_gram161.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram157_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram161_run box27034_5_gram161_left_eq box27034_5_gram161_right_eq box27034_5_gram162_checked box27034_5_gram163_checked

def box27034_5_gram157 : Tree 12 := .split 2 0xb140b410 0 6 (89116408366095) box27034_5_gram158 box27034_5_gram161
private theorem box27034_5_gram157_checked : box27034_5_gram157.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram156_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram157_run box27034_5_gram157_left_eq box27034_5_gram157_right_eq box27034_5_gram158_checked box27034_5_gram161_checked

private def box27034_5_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram156_right.bind (run row27034Orientation.signs 2 0xb140b310))).map Grid.toRows)
private def box27034_5_gram164_run0 : Option (Grid 12) := box27034_5_gram164_run0Rows.map Grid.ofRows
private theorem box27034_5_gram164_run0_eq : (box27034_5_gram156_right.bind (run row27034Orientation.signs 2 0xb140b310)) = box27034_5_gram164_run0 := by decide +kernel

private theorem box27034_5_gram164_run : box27034_5_gram156_right.bind (run row27034Orientation.signs 2 0xb140b310) = box27034_5_gram164_run0 :=
  box27034_5_gram164_run0_eq

private def box27034_5_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram164_run0 0 0 0 6 (89116408366095) false).map Grid.toRows)
private def box27034_5_gram164_left : Option (Grid 12) := box27034_5_gram164_leftRows.map Grid.ofRows
private theorem box27034_5_gram164_left_eq : splitChild? row27034Orientation.signs box27034_5_gram164_run0 0 0 0 6 (89116408366095) false = box27034_5_gram164_left := by decide +kernel

private def box27034_5_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram164_run0 0 0 0 6 (89116408366095) true).map Grid.toRows)
private def box27034_5_gram164_right : Option (Grid 12) := box27034_5_gram164_rightRows.map Grid.ofRows
private theorem box27034_5_gram164_right_eq : splitChild? row27034Orientation.signs box27034_5_gram164_run0 0 0 0 6 (89116408366095) true = box27034_5_gram164_right := by decide +kernel

private theorem box27034_5_gram165_run : box27034_5_gram164_left.bind (run row27034Orientation.signs 0 0x0) = box27034_5_gram164_left :=
  run_from_zero row27034Orientation.signs 0 box27034_5_gram164_left

private def box27034_5_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram164_left 0 0 4 6 (-182626880537307) false).map Grid.toRows)
private def box27034_5_gram165_left : Option (Grid 12) := box27034_5_gram165_leftRows.map Grid.ofRows
private theorem box27034_5_gram165_left_eq : splitChild? row27034Orientation.signs box27034_5_gram164_left 0 0 4 6 (-182626880537307) false = box27034_5_gram165_left := by decide +kernel

private def box27034_5_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram164_left 0 0 4 6 (-182626880537307) true).map Grid.toRows)
private def box27034_5_gram165_right : Option (Grid 12) := box27034_5_gram165_rightRows.map Grid.ofRows
private theorem box27034_5_gram165_right_eq : splitChild? row27034Orientation.signs box27034_5_gram164_left 0 0 4 6 (-182626880537307) true = box27034_5_gram165_right := by decide +kernel

private def box27034_5_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram165_left.bind (run row27034Orientation.signs 9 0x9064904390b6b9649364b4636340b4966394))).map Grid.toRows)
private def box27034_5_gram166_run0 : Option (Grid 12) := box27034_5_gram166_run0Rows.map Grid.ofRows
private theorem box27034_5_gram166_run0_eq : (box27034_5_gram165_left.bind (run row27034Orientation.signs 9 0x9064904390b6b9649364b4636340b4966394)) = box27034_5_gram166_run0 := by decide +kernel

private theorem box27034_5_gram166_run : box27034_5_gram165_left.bind (run row27034Orientation.signs 9 0x9064904390b6b9649364b4636340b4966394) = box27034_5_gram166_run0 :=
  box27034_5_gram166_run0_eq

def box27034_5_gram166 : Tree 12 := .close 9 0x9064904390b6b9649364b4636340b4966394
private theorem box27034_5_gram166_checked : box27034_5_gram166.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram165_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram166_run (by decide +kernel)

private def box27034_5_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram165_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_5_gram167_run0 : Option (Grid 12) := box27034_5_gram167_run0Rows.map Grid.ofRows
private theorem box27034_5_gram167_run0_eq : (box27034_5_gram165_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_5_gram167_run0 := by decide +kernel

private theorem box27034_5_gram167_run : box27034_5_gram165_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_5_gram167_run0 :=
  box27034_5_gram167_run0_eq

def box27034_5_gram167 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_5_gram167_checked : box27034_5_gram167.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram165_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram167_run (by decide +kernel)

def box27034_5_gram165 : Tree 12 := .split 0 0x0 4 6 (-182626880537307) box27034_5_gram166 box27034_5_gram167
private theorem box27034_5_gram165_checked : box27034_5_gram165.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram164_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram165_run box27034_5_gram165_left_eq box27034_5_gram165_right_eq box27034_5_gram166_checked box27034_5_gram167_checked

private def box27034_5_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram164_right.bind (run row27034Orientation.signs 4 0x4231321021b0b260))).map Grid.toRows)
private def box27034_5_gram168_run0 : Option (Grid 12) := box27034_5_gram168_run0Rows.map Grid.ofRows
private theorem box27034_5_gram168_run0_eq : (box27034_5_gram164_right.bind (run row27034Orientation.signs 4 0x4231321021b0b260)) = box27034_5_gram168_run0 := by decide +kernel

private theorem box27034_5_gram168_run : box27034_5_gram164_right.bind (run row27034Orientation.signs 4 0x4231321021b0b260) = box27034_5_gram168_run0 :=
  box27034_5_gram168_run0_eq

private def box27034_5_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram168_run0 0 0 4 6 (-182626880537307) false).map Grid.toRows)
private def box27034_5_gram168_left : Option (Grid 12) := box27034_5_gram168_leftRows.map Grid.ofRows
private theorem box27034_5_gram168_left_eq : splitChild? row27034Orientation.signs box27034_5_gram168_run0 0 0 4 6 (-182626880537307) false = box27034_5_gram168_left := by decide +kernel

private def box27034_5_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram168_run0 0 0 4 6 (-182626880537307) true).map Grid.toRows)
private def box27034_5_gram168_right : Option (Grid 12) := box27034_5_gram168_rightRows.map Grid.ofRows
private theorem box27034_5_gram168_right_eq : splitChild? row27034Orientation.signs box27034_5_gram168_run0 0 0 4 6 (-182626880537307) true = box27034_5_gram168_right := by decide +kernel

private def box27034_5_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram168_left.bind (run row27034Orientation.signs 7 0x429692b3b9639364634063944260))).map Grid.toRows)
private def box27034_5_gram169_run0 : Option (Grid 12) := box27034_5_gram169_run0Rows.map Grid.ofRows
private theorem box27034_5_gram169_run0_eq : (box27034_5_gram168_left.bind (run row27034Orientation.signs 7 0x429692b3b9639364634063944260)) = box27034_5_gram169_run0 := by decide +kernel

private theorem box27034_5_gram169_run : box27034_5_gram168_left.bind (run row27034Orientation.signs 7 0x429692b3b9639364634063944260) = box27034_5_gram169_run0 :=
  box27034_5_gram169_run0_eq

def box27034_5_gram169 : Tree 12 := .close 7 0x429692b3b9639364634063944260
private theorem box27034_5_gram169_checked : box27034_5_gram169.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram168_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram169_run (by decide +kernel)

private def box27034_5_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram168_right.bind (run row27034Orientation.signs 21 0xb96393b2b942b2613241b32142b061b021b0b460b260b160b1406140b310b9649364b064b46361436340))).map Grid.toRows)
private def box27034_5_gram170_run0 : Option (Grid 12) := box27034_5_gram170_run0Rows.map Grid.ofRows
private theorem box27034_5_gram170_run0_eq : (box27034_5_gram168_right.bind (run row27034Orientation.signs 21 0xb96393b2b942b2613241b32142b061b021b0b460b260b160b1406140b310b9649364b064b46361436340)) = box27034_5_gram170_run0 := by decide +kernel

private theorem box27034_5_gram170_run : box27034_5_gram168_right.bind (run row27034Orientation.signs 21 0xb96393b2b942b2613241b32142b061b021b0b460b260b160b1406140b310b9649364b064b46361436340) = box27034_5_gram170_run0 :=
  box27034_5_gram170_run0_eq

def box27034_5_gram170 : Tree 12 := .close 21 0xb96393b2b942b2613241b32142b061b021b0b460b260b160b1406140b310b9649364b064b46361436340
private theorem box27034_5_gram170_checked : box27034_5_gram170.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram168_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram170_run (by decide +kernel)

def box27034_5_gram168 : Tree 12 := .split 4 0x4231321021b0b260 4 6 (-182626880537307) box27034_5_gram169 box27034_5_gram170
private theorem box27034_5_gram168_checked : box27034_5_gram168.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram164_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram168_run box27034_5_gram168_left_eq box27034_5_gram168_right_eq box27034_5_gram169_checked box27034_5_gram170_checked

def box27034_5_gram164 : Tree 12 := .split 2 0xb140b310 0 6 (89116408366095) box27034_5_gram165 box27034_5_gram168
private theorem box27034_5_gram164_checked : box27034_5_gram164.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram156_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram164_run box27034_5_gram164_left_eq box27034_5_gram164_right_eq box27034_5_gram165_checked box27034_5_gram168_checked

def box27034_5_gram156 : Tree 12 := .split 3 0xb49642966394 0 11 (87501672239782) box27034_5_gram157 box27034_5_gram164
private theorem box27034_5_gram156_checked : box27034_5_gram156.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram155_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram156_run box27034_5_gram156_left_eq box27034_5_gram156_right_eq box27034_5_gram157_checked box27034_5_gram164_checked

private theorem box27034_5_gram171_run : box27034_5_gram155_right.bind (run row27034Orientation.signs 0 0x0) = box27034_5_gram155_right :=
  run_from_zero row27034Orientation.signs 0 box27034_5_gram155_right

private def box27034_5_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram155_right 0 0 0 11 (87501672239782) false).map Grid.toRows)
private def box27034_5_gram171_left : Option (Grid 12) := box27034_5_gram171_leftRows.map Grid.ofRows
private theorem box27034_5_gram171_left_eq : splitChild? row27034Orientation.signs box27034_5_gram155_right 0 0 0 11 (87501672239782) false = box27034_5_gram171_left := by decide +kernel

private def box27034_5_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram155_right 0 0 0 11 (87501672239782) true).map Grid.toRows)
private def box27034_5_gram171_right : Option (Grid 12) := box27034_5_gram171_rightRows.map Grid.ofRows
private theorem box27034_5_gram171_right_eq : splitChild? row27034Orientation.signs box27034_5_gram155_right 0 0 0 11 (87501672239782) true = box27034_5_gram171_right := by decide +kernel

private def box27034_5_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram171_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_5_gram172_run0 : Option (Grid 12) := box27034_5_gram172_run0Rows.map Grid.ofRows
private theorem box27034_5_gram172_run0_eq : (box27034_5_gram171_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_5_gram172_run0 := by decide +kernel

private theorem box27034_5_gram172_run : box27034_5_gram171_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_5_gram172_run0 :=
  box27034_5_gram172_run0_eq

private def box27034_5_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram172_run0 0 0 0 6 (89116408366095) false).map Grid.toRows)
private def box27034_5_gram172_left : Option (Grid 12) := box27034_5_gram172_leftRows.map Grid.ofRows
private theorem box27034_5_gram172_left_eq : splitChild? row27034Orientation.signs box27034_5_gram172_run0 0 0 0 6 (89116408366095) false = box27034_5_gram172_left := by decide +kernel

private def box27034_5_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram172_run0 0 0 0 6 (89116408366095) true).map Grid.toRows)
private def box27034_5_gram172_right : Option (Grid 12) := box27034_5_gram172_rightRows.map Grid.ofRows
private theorem box27034_5_gram172_right_eq : splitChild? row27034Orientation.signs box27034_5_gram172_run0 0 0 0 6 (89116408366095) true = box27034_5_gram172_right := by decide +kernel

private def box27034_5_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram172_left.bind (run row27034Orientation.signs 5 0xb64064b9b49664b0b460))).map Grid.toRows)
private def box27034_5_gram173_run0 : Option (Grid 12) := box27034_5_gram173_run0Rows.map Grid.ofRows
private theorem box27034_5_gram173_run0_eq : (box27034_5_gram172_left.bind (run row27034Orientation.signs 5 0xb64064b9b49664b0b460)) = box27034_5_gram173_run0 := by decide +kernel

private theorem box27034_5_gram173_run : box27034_5_gram172_left.bind (run row27034Orientation.signs 5 0xb64064b9b49664b0b460) = box27034_5_gram173_run0 :=
  box27034_5_gram173_run0_eq

def box27034_5_gram173 : Tree 12 := .close 5 0xb64064b9b49664b0b460
private theorem box27034_5_gram173_checked : box27034_5_gram173.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram172_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram173_run (by decide +kernel)

private def box27034_5_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram172_right.bind (run row27034Orientation.signs 14 0x309493649064906264b0634064b992b6b49663b4b96464b0b460b260))).map Grid.toRows)
private def box27034_5_gram174_run0 : Option (Grid 12) := box27034_5_gram174_run0Rows.map Grid.ofRows
private theorem box27034_5_gram174_run0_eq : (box27034_5_gram172_right.bind (run row27034Orientation.signs 14 0x309493649064906264b0634064b992b6b49663b4b96464b0b460b260)) = box27034_5_gram174_run0 := by decide +kernel

private theorem box27034_5_gram174_run : box27034_5_gram172_right.bind (run row27034Orientation.signs 14 0x309493649064906264b0634064b992b6b49663b4b96464b0b460b260) = box27034_5_gram174_run0 :=
  box27034_5_gram174_run0_eq

def box27034_5_gram174 : Tree 12 := .close 14 0x309493649064906264b0634064b992b6b49663b4b96464b0b460b260
private theorem box27034_5_gram174_checked : box27034_5_gram174.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram172_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram174_run (by decide +kernel)

def box27034_5_gram172 : Tree 12 := .split 1 0xb410 0 6 (89116408366095) box27034_5_gram173 box27034_5_gram174
private theorem box27034_5_gram172_checked : box27034_5_gram172.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram171_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram172_run box27034_5_gram172_left_eq box27034_5_gram172_right_eq box27034_5_gram173_checked box27034_5_gram174_checked

private def box27034_5_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram171_right.bind (run row27034Orientation.signs 2 0xb140b310))).map Grid.toRows)
private def box27034_5_gram175_run0 : Option (Grid 12) := box27034_5_gram175_run0Rows.map Grid.ofRows
private theorem box27034_5_gram175_run0_eq : (box27034_5_gram171_right.bind (run row27034Orientation.signs 2 0xb140b310)) = box27034_5_gram175_run0 := by decide +kernel

private theorem box27034_5_gram175_run : box27034_5_gram171_right.bind (run row27034Orientation.signs 2 0xb140b310) = box27034_5_gram175_run0 :=
  box27034_5_gram175_run0_eq

private def box27034_5_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram175_run0 0 0 0 6 (89116408366095) false).map Grid.toRows)
private def box27034_5_gram175_left : Option (Grid 12) := box27034_5_gram175_leftRows.map Grid.ofRows
private theorem box27034_5_gram175_left_eq : splitChild? row27034Orientation.signs box27034_5_gram175_run0 0 0 0 6 (89116408366095) false = box27034_5_gram175_left := by decide +kernel

private def box27034_5_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram175_run0 0 0 0 6 (89116408366095) true).map Grid.toRows)
private def box27034_5_gram175_right : Option (Grid 12) := box27034_5_gram175_rightRows.map Grid.ofRows
private theorem box27034_5_gram175_right_eq : splitChild? row27034Orientation.signs box27034_5_gram175_run0 0 0 0 6 (89116408366095) true = box27034_5_gram175_right := by decide +kernel

private def box27034_5_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram175_left.bind (run row27034Orientation.signs 5 0x42b0423121b0b2604260))).map Grid.toRows)
private def box27034_5_gram176_run0 : Option (Grid 12) := box27034_5_gram176_run0Rows.map Grid.ofRows
private theorem box27034_5_gram176_run0_eq : (box27034_5_gram175_left.bind (run row27034Orientation.signs 5 0x42b0423121b0b2604260)) = box27034_5_gram176_run0 := by decide +kernel

private theorem box27034_5_gram176_run : box27034_5_gram175_left.bind (run row27034Orientation.signs 5 0x42b0423121b0b2604260) = box27034_5_gram176_run0 :=
  box27034_5_gram176_run0_eq

private def box27034_5_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram176_run0 0 0 4 6 (-135871644451701) false).map Grid.toRows)
private def box27034_5_gram176_left : Option (Grid 12) := box27034_5_gram176_leftRows.map Grid.ofRows
private theorem box27034_5_gram176_left_eq : splitChild? row27034Orientation.signs box27034_5_gram176_run0 0 0 4 6 (-135871644451701) false = box27034_5_gram176_left := by decide +kernel

private def box27034_5_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram176_run0 0 0 4 6 (-135871644451701) true).map Grid.toRows)
private def box27034_5_gram176_right : Option (Grid 12) := box27034_5_gram176_rightRows.map Grid.ofRows
private theorem box27034_5_gram176_right_eq : splitChild? row27034Orientation.signs box27034_5_gram176_run0 0 0 4 6 (-135871644451701) true = box27034_5_gram176_right := by decide +kernel

private def box27034_5_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram176_left.bind (run row27034Orientation.signs 4 0x642042b6b4964260))).map Grid.toRows)
private def box27034_5_gram177_run0 : Option (Grid 12) := box27034_5_gram177_run0Rows.map Grid.ofRows
private theorem box27034_5_gram177_run0_eq : (box27034_5_gram176_left.bind (run row27034Orientation.signs 4 0x642042b6b4964260)) = box27034_5_gram177_run0 := by decide +kernel

private theorem box27034_5_gram177_run : box27034_5_gram176_left.bind (run row27034Orientation.signs 4 0x642042b6b4964260) = box27034_5_gram177_run0 :=
  box27034_5_gram177_run0_eq

def box27034_5_gram177 : Tree 12 := .close 4 0x642042b6b4964260
private theorem box27034_5_gram177_checked : box27034_5_gram177.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram176_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram177_run (by decide +kernel)

private def box27034_5_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram176_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_5_gram178_run0 : Option (Grid 12) := box27034_5_gram178_run0Rows.map Grid.ofRows
private theorem box27034_5_gram178_run0_eq : (box27034_5_gram176_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_5_gram178_run0 := by decide +kernel

private theorem box27034_5_gram178_run : box27034_5_gram176_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_5_gram178_run0 :=
  box27034_5_gram178_run0_eq

def box27034_5_gram178 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_5_gram178_checked : box27034_5_gram178.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram176_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram178_run (by decide +kernel)

def box27034_5_gram176 : Tree 12 := .split 5 0x42b0423121b0b2604260 4 6 (-135871644451701) box27034_5_gram177 box27034_5_gram178
private theorem box27034_5_gram176_checked : box27034_5_gram176.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram175_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram176_run box27034_5_gram176_left_eq box27034_5_gram176_right_eq box27034_5_gram177_checked box27034_5_gram178_checked

private def box27034_5_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram175_right.bind (run row27034Orientation.signs 3 0x631061406120))).map Grid.toRows)
private def box27034_5_gram179_run0 : Option (Grid 12) := box27034_5_gram179_run0Rows.map Grid.ofRows
private theorem box27034_5_gram179_run0_eq : (box27034_5_gram175_right.bind (run row27034Orientation.signs 3 0x631061406120)) = box27034_5_gram179_run0 := by decide +kernel

private theorem box27034_5_gram179_run : box27034_5_gram175_right.bind (run row27034Orientation.signs 3 0x631061406120) = box27034_5_gram179_run0 :=
  box27034_5_gram179_run0_eq

private def box27034_5_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram179_run0 0 0 4 6 (-135871644451701) false).map Grid.toRows)
private def box27034_5_gram179_left : Option (Grid 12) := box27034_5_gram179_leftRows.map Grid.ofRows
private theorem box27034_5_gram179_left_eq : splitChild? row27034Orientation.signs box27034_5_gram179_run0 0 0 4 6 (-135871644451701) false = box27034_5_gram179_left := by decide +kernel

private def box27034_5_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram179_run0 0 0 4 6 (-135871644451701) true).map Grid.toRows)
private def box27034_5_gram179_right : Option (Grid 12) := box27034_5_gram179_rightRows.map Grid.ofRows
private theorem box27034_5_gram179_right_eq : splitChild? row27034Orientation.signs box27034_5_gram179_run0 0 0 4 6 (-135871644451701) true = box27034_5_gram179_right := by decide +kernel

private def box27034_5_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram179_left.bind (run row27034Orientation.signs 5 0xb064b4636340b4966394))).map Grid.toRows)
private def box27034_5_gram180_run0 : Option (Grid 12) := box27034_5_gram180_run0Rows.map Grid.ofRows
private theorem box27034_5_gram180_run0_eq : (box27034_5_gram179_left.bind (run row27034Orientation.signs 5 0xb064b4636340b4966394)) = box27034_5_gram180_run0 := by decide +kernel

private theorem box27034_5_gram180_run : box27034_5_gram179_left.bind (run row27034Orientation.signs 5 0xb064b4636340b4966394) = box27034_5_gram180_run0 :=
  box27034_5_gram180_run0_eq

def box27034_5_gram180 : Tree 12 := .close 5 0xb064b4636340b4966394
private theorem box27034_5_gram180_checked : box27034_5_gram180.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram179_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram180_run (by decide +kernel)

private def box27034_5_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram179_right.bind (run row27034Orientation.signs 3 0xb064b4636340))).map Grid.toRows)
private def box27034_5_gram181_run0 : Option (Grid 12) := box27034_5_gram181_run0Rows.map Grid.ofRows
private theorem box27034_5_gram181_run0_eq : (box27034_5_gram179_right.bind (run row27034Orientation.signs 3 0xb064b4636340)) = box27034_5_gram181_run0 := by decide +kernel

private theorem box27034_5_gram181_run : box27034_5_gram179_right.bind (run row27034Orientation.signs 3 0xb064b4636340) = box27034_5_gram181_run0 :=
  box27034_5_gram181_run0_eq

def box27034_5_gram181 : Tree 12 := .close 3 0xb064b4636340
private theorem box27034_5_gram181_checked : box27034_5_gram181.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram179_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram181_run (by decide +kernel)

def box27034_5_gram179 : Tree 12 := .split 3 0x631061406120 4 6 (-135871644451701) box27034_5_gram180 box27034_5_gram181
private theorem box27034_5_gram179_checked : box27034_5_gram179.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram175_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram179_run box27034_5_gram179_left_eq box27034_5_gram179_right_eq box27034_5_gram180_checked box27034_5_gram181_checked

def box27034_5_gram175 : Tree 12 := .split 2 0xb140b310 0 6 (89116408366095) box27034_5_gram176 box27034_5_gram179
private theorem box27034_5_gram175_checked : box27034_5_gram175.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram171_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram175_run box27034_5_gram175_left_eq box27034_5_gram175_right_eq box27034_5_gram176_checked box27034_5_gram179_checked

def box27034_5_gram171 : Tree 12 := .split 0 0x0 0 11 (87501672239782) box27034_5_gram172 box27034_5_gram175
private theorem box27034_5_gram171_checked : box27034_5_gram171.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram155_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram171_run box27034_5_gram171_left_eq box27034_5_gram171_right_eq box27034_5_gram172_checked box27034_5_gram175_checked

def box27034_5_gram155 : Tree 12 := .split 0 0x0 4 6 (-159249262494504) box27034_5_gram156 box27034_5_gram171
private theorem box27034_5_gram155_checked : box27034_5_gram155.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram133_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram155_run box27034_5_gram155_left_eq box27034_5_gram155_right_eq box27034_5_gram156_checked box27034_5_gram171_checked

def box27034_5_gram133 : Tree 12 := .split 0 0x0 0 6 (65738790323292) box27034_5_gram134 box27034_5_gram155
private theorem box27034_5_gram133_checked : box27034_5_gram133.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram113_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram133_run box27034_5_gram133_left_eq box27034_5_gram133_right_eq box27034_5_gram134_checked box27034_5_gram155_checked

def box27034_5_gram113 : Tree 12 := .split 1 0xb496 0 11 (63801106971717) box27034_5_gram114 box27034_5_gram133
private theorem box27034_5_gram113_checked : box27034_5_gram113.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram112_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram113_run box27034_5_gram113_left_eq box27034_5_gram113_right_eq box27034_5_gram114_checked box27034_5_gram133_checked

private theorem box27034_5_gram182_run : box27034_5_gram112_right.bind (run row27034Orientation.signs 0 0x0) = box27034_5_gram112_right :=
  run_from_zero row27034Orientation.signs 0 box27034_5_gram112_right

private def box27034_5_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram112_right 0 0 0 11 (63801106971717) false).map Grid.toRows)
private def box27034_5_gram182_left : Option (Grid 12) := box27034_5_gram182_leftRows.map Grid.ofRows
private theorem box27034_5_gram182_left_eq : splitChild? row27034Orientation.signs box27034_5_gram112_right 0 0 0 11 (63801106971717) false = box27034_5_gram182_left := by decide +kernel

private def box27034_5_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram112_right 0 0 0 11 (63801106971717) true).map Grid.toRows)
private def box27034_5_gram182_right : Option (Grid 12) := box27034_5_gram182_rightRows.map Grid.ofRows
private theorem box27034_5_gram182_right_eq : splitChild? row27034Orientation.signs box27034_5_gram112_right 0 0 0 11 (63801106971717) true = box27034_5_gram182_right := by decide +kernel

private def box27034_5_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram182_left.bind (run row27034Orientation.signs 1 0xb430))).map Grid.toRows)
private def box27034_5_gram183_run0 : Option (Grid 12) := box27034_5_gram183_run0Rows.map Grid.ofRows
private theorem box27034_5_gram183_run0_eq : (box27034_5_gram182_left.bind (run row27034Orientation.signs 1 0xb430)) = box27034_5_gram183_run0 := by decide +kernel

private theorem box27034_5_gram183_run : box27034_5_gram182_left.bind (run row27034Orientation.signs 1 0xb430) = box27034_5_gram183_run0 :=
  box27034_5_gram183_run0_eq

private def box27034_5_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram183_run0 0 0 0 6 (65738790323292) false).map Grid.toRows)
private def box27034_5_gram183_left : Option (Grid 12) := box27034_5_gram183_leftRows.map Grid.ofRows
private theorem box27034_5_gram183_left_eq : splitChild? row27034Orientation.signs box27034_5_gram183_run0 0 0 0 6 (65738790323292) false = box27034_5_gram183_left := by decide +kernel

private def box27034_5_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram183_run0 0 0 0 6 (65738790323292) true).map Grid.toRows)
private def box27034_5_gram183_right : Option (Grid 12) := box27034_5_gram183_rightRows.map Grid.ofRows
private theorem box27034_5_gram183_right_eq : splitChild? row27034Orientation.signs box27034_5_gram183_run0 0 0 0 6 (65738790323292) true = box27034_5_gram183_right := by decide +kernel

private def box27034_5_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram183_left.bind (run row27034Orientation.signs 15 0xb054504154b0b460b41050b1b16061406143634063106143634061406320))).map Grid.toRows)
private def box27034_5_gram184_run0 : Option (Grid 12) := box27034_5_gram184_run0Rows.map Grid.ofRows
private theorem box27034_5_gram184_run0_eq : (box27034_5_gram183_left.bind (run row27034Orientation.signs 15 0xb054504154b0b460b41050b1b16061406143634063106143634061406320)) = box27034_5_gram184_run0 := by decide +kernel

private theorem box27034_5_gram184_run : box27034_5_gram183_left.bind (run row27034Orientation.signs 15 0xb054504154b0b460b41050b1b16061406143634063106143634061406320) = box27034_5_gram184_run0 :=
  box27034_5_gram184_run0_eq

def box27034_5_gram184 : Tree 12 := .close 15 0xb054504154b0b460b41050b1b16061406143634063106143634061406320
private theorem box27034_5_gram184_checked : box27034_5_gram184.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram183_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram184_run (by decide +kernel)

private def box27034_5_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram183_right.bind (run row27034Orientation.signs 1 0x6320))).map Grid.toRows)
private def box27034_5_gram185_run0 : Option (Grid 12) := box27034_5_gram185_run0Rows.map Grid.ofRows
private theorem box27034_5_gram185_run0_eq : (box27034_5_gram183_right.bind (run row27034Orientation.signs 1 0x6320)) = box27034_5_gram185_run0 := by decide +kernel

private theorem box27034_5_gram185_run : box27034_5_gram183_right.bind (run row27034Orientation.signs 1 0x6320) = box27034_5_gram185_run0 :=
  box27034_5_gram185_run0_eq

private def box27034_5_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram185_run0 0 0 4 6 (-65738790323292) false).map Grid.toRows)
private def box27034_5_gram185_left : Option (Grid 12) := box27034_5_gram185_leftRows.map Grid.ofRows
private theorem box27034_5_gram185_left_eq : splitChild? row27034Orientation.signs box27034_5_gram185_run0 0 0 4 6 (-65738790323292) false = box27034_5_gram185_left := by decide +kernel

private def box27034_5_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram185_run0 0 0 4 6 (-65738790323292) true).map Grid.toRows)
private def box27034_5_gram185_right : Option (Grid 12) := box27034_5_gram185_rightRows.map Grid.ofRows
private theorem box27034_5_gram185_right_eq : splitChild? row27034Orientation.signs box27034_5_gram185_run0 0 0 4 6 (-65738790323292) true = box27034_5_gram185_right := by decide +kernel

private def box27034_5_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram185_left.bind (run row27034Orientation.signs 2 0x93646340))).map Grid.toRows)
private def box27034_5_gram186_run0 : Option (Grid 12) := box27034_5_gram186_run0Rows.map Grid.ofRows
private theorem box27034_5_gram186_run0_eq : (box27034_5_gram185_left.bind (run row27034Orientation.signs 2 0x93646340)) = box27034_5_gram186_run0 := by decide +kernel

private theorem box27034_5_gram186_run : box27034_5_gram185_left.bind (run row27034Orientation.signs 2 0x93646340) = box27034_5_gram186_run0 :=
  box27034_5_gram186_run0_eq

private def box27034_5_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram186_run0 0 0 0 11 (40100541703651) false).map Grid.toRows)
private def box27034_5_gram186_left : Option (Grid 12) := box27034_5_gram186_leftRows.map Grid.ofRows
private theorem box27034_5_gram186_left_eq : splitChild? row27034Orientation.signs box27034_5_gram186_run0 0 0 0 11 (40100541703651) false = box27034_5_gram186_left := by decide +kernel

private def box27034_5_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram186_run0 0 0 0 11 (40100541703651) true).map Grid.toRows)
private def box27034_5_gram186_right : Option (Grid 12) := box27034_5_gram186_rightRows.map Grid.ofRows
private theorem box27034_5_gram186_right_eq : splitChild? row27034Orientation.signs box27034_5_gram186_run0 0 0 0 11 (40100541703651) true = box27034_5_gram186_right := by decide +kernel

private def box27034_5_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram186_left.bind (run row27034Orientation.signs 10 0x6420429692b332b0b340b96442b0b460b260b410))).map Grid.toRows)
private def box27034_5_gram187_run0 : Option (Grid 12) := box27034_5_gram187_run0Rows.map Grid.ofRows
private theorem box27034_5_gram187_run0_eq : (box27034_5_gram186_left.bind (run row27034Orientation.signs 10 0x6420429692b332b0b340b96442b0b460b260b410)) = box27034_5_gram187_run0 := by decide +kernel

private theorem box27034_5_gram187_run : box27034_5_gram186_left.bind (run row27034Orientation.signs 10 0x6420429692b332b0b340b96442b0b460b260b410) = box27034_5_gram187_run0 :=
  box27034_5_gram187_run0_eq

def box27034_5_gram187 : Tree 12 := .close 10 0x6420429692b332b0b340b96442b0b460b260b410
private theorem box27034_5_gram187_checked : box27034_5_gram187.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram186_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram187_run (by decide +kernel)

private def box27034_5_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram186_right.bind (run row27034Orientation.signs 10 0x6420429692b332b0b340b96442b0b460b260b410))).map Grid.toRows)
private def box27034_5_gram188_run0 : Option (Grid 12) := box27034_5_gram188_run0Rows.map Grid.ofRows
private theorem box27034_5_gram188_run0_eq : (box27034_5_gram186_right.bind (run row27034Orientation.signs 10 0x6420429692b332b0b340b96442b0b460b260b410)) = box27034_5_gram188_run0 := by decide +kernel

private theorem box27034_5_gram188_run : box27034_5_gram186_right.bind (run row27034Orientation.signs 10 0x6420429692b332b0b340b96442b0b460b260b410) = box27034_5_gram188_run0 :=
  box27034_5_gram188_run0_eq

def box27034_5_gram188 : Tree 12 := .close 10 0x6420429692b332b0b340b96442b0b460b260b410
private theorem box27034_5_gram188_checked : box27034_5_gram188.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram186_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram188_run (by decide +kernel)

def box27034_5_gram186 : Tree 12 := .split 2 0x93646340 0 11 (40100541703651) box27034_5_gram187 box27034_5_gram188
private theorem box27034_5_gram186_checked : box27034_5_gram186.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram185_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram186_run box27034_5_gram186_left_eq box27034_5_gram186_right_eq box27034_5_gram187_checked box27034_5_gram188_checked

private def box27034_5_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram185_right.bind (run row27034Orientation.signs 10 0xb054504154b0b460b4105061b160614061436340))).map Grid.toRows)
private def box27034_5_gram189_run0 : Option (Grid 12) := box27034_5_gram189_run0Rows.map Grid.ofRows
private theorem box27034_5_gram189_run0_eq : (box27034_5_gram185_right.bind (run row27034Orientation.signs 10 0xb054504154b0b460b4105061b160614061436340)) = box27034_5_gram189_run0 := by decide +kernel

private theorem box27034_5_gram189_run : box27034_5_gram185_right.bind (run row27034Orientation.signs 10 0xb054504154b0b460b4105061b160614061436340) = box27034_5_gram189_run0 :=
  box27034_5_gram189_run0_eq

def box27034_5_gram189 : Tree 12 := .close 10 0xb054504154b0b460b4105061b160614061436340
private theorem box27034_5_gram189_checked : box27034_5_gram189.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram185_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram189_run (by decide +kernel)

def box27034_5_gram185 : Tree 12 := .split 1 0x6320 4 6 (-65738790323292) box27034_5_gram186 box27034_5_gram189
private theorem box27034_5_gram185_checked : box27034_5_gram185.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram183_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram185_run box27034_5_gram185_left_eq box27034_5_gram185_right_eq box27034_5_gram186_checked box27034_5_gram189_checked

def box27034_5_gram183 : Tree 12 := .split 1 0xb430 0 6 (65738790323292) box27034_5_gram184 box27034_5_gram185
private theorem box27034_5_gram183_checked : box27034_5_gram183.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram182_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram183_run box27034_5_gram183_left_eq box27034_5_gram183_right_eq box27034_5_gram184_checked box27034_5_gram185_checked

private def box27034_5_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram182_right.bind (run row27034Orientation.signs 1 0xb430))).map Grid.toRows)
private def box27034_5_gram190_run0 : Option (Grid 12) := box27034_5_gram190_run0Rows.map Grid.ofRows
private theorem box27034_5_gram190_run0_eq : (box27034_5_gram182_right.bind (run row27034Orientation.signs 1 0xb430)) = box27034_5_gram190_run0 := by decide +kernel

private theorem box27034_5_gram190_run : box27034_5_gram182_right.bind (run row27034Orientation.signs 1 0xb430) = box27034_5_gram190_run0 :=
  box27034_5_gram190_run0_eq

private def box27034_5_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram190_run0 0 0 0 6 (65738790323292) false).map Grid.toRows)
private def box27034_5_gram190_left : Option (Grid 12) := box27034_5_gram190_leftRows.map Grid.ofRows
private theorem box27034_5_gram190_left_eq : splitChild? row27034Orientation.signs box27034_5_gram190_run0 0 0 0 6 (65738790323292) false = box27034_5_gram190_left := by decide +kernel

private def box27034_5_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram190_run0 0 0 0 6 (65738790323292) true).map Grid.toRows)
private def box27034_5_gram190_right : Option (Grid 12) := box27034_5_gram190_rightRows.map Grid.ofRows
private theorem box27034_5_gram190_right_eq : splitChild? row27034Orientation.signs box27034_5_gram190_run0 0 0 0 6 (65738790323292) true = box27034_5_gram190_right := by decide +kernel

private def box27034_5_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram190_left.bind (run row27034Orientation.signs 14 0xb064b04364b0b460b410b1606140614363406310614361b063406320))).map Grid.toRows)
private def box27034_5_gram191_run0 : Option (Grid 12) := box27034_5_gram191_run0Rows.map Grid.ofRows
private theorem box27034_5_gram191_run0_eq : (box27034_5_gram190_left.bind (run row27034Orientation.signs 14 0xb064b04364b0b460b410b1606140614363406310614361b063406320)) = box27034_5_gram191_run0 := by decide +kernel

private theorem box27034_5_gram191_run : box27034_5_gram190_left.bind (run row27034Orientation.signs 14 0xb064b04364b0b460b410b1606140614363406310614361b063406320) = box27034_5_gram191_run0 :=
  box27034_5_gram191_run0_eq

def box27034_5_gram191 : Tree 12 := .close 14 0xb064b04364b0b460b410b1606140614363406310614361b063406320
private theorem box27034_5_gram191_checked : box27034_5_gram191.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram190_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram191_run (by decide +kernel)

private def box27034_5_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram190_right.bind (run row27034Orientation.signs 1 0x6320))).map Grid.toRows)
private def box27034_5_gram192_run0 : Option (Grid 12) := box27034_5_gram192_run0Rows.map Grid.ofRows
private theorem box27034_5_gram192_run0_eq : (box27034_5_gram190_right.bind (run row27034Orientation.signs 1 0x6320)) = box27034_5_gram192_run0 := by decide +kernel

private theorem box27034_5_gram192_run : box27034_5_gram190_right.bind (run row27034Orientation.signs 1 0x6320) = box27034_5_gram192_run0 :=
  box27034_5_gram192_run0_eq

private def box27034_5_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram192_run0 0 0 4 6 (-65738790323292) false).map Grid.toRows)
private def box27034_5_gram192_left : Option (Grid 12) := box27034_5_gram192_leftRows.map Grid.ofRows
private theorem box27034_5_gram192_left_eq : splitChild? row27034Orientation.signs box27034_5_gram192_run0 0 0 4 6 (-65738790323292) false = box27034_5_gram192_left := by decide +kernel

private def box27034_5_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram192_run0 0 0 4 6 (-65738790323292) true).map Grid.toRows)
private def box27034_5_gram192_right : Option (Grid 12) := box27034_5_gram192_rightRows.map Grid.ofRows
private theorem box27034_5_gram192_right_eq : splitChild? row27034Orientation.signs box27034_5_gram192_run0 0 0 4 6 (-65738790323292) true = box27034_5_gram192_right := by decide +kernel

private def box27034_5_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram192_left.bind (run row27034Orientation.signs 1 0x6340))).map Grid.toRows)
private def box27034_5_gram193_run0 : Option (Grid 12) := box27034_5_gram193_run0Rows.map Grid.ofRows
private theorem box27034_5_gram193_run0_eq : (box27034_5_gram192_left.bind (run row27034Orientation.signs 1 0x6340)) = box27034_5_gram193_run0 := by decide +kernel

private theorem box27034_5_gram193_run : box27034_5_gram192_left.bind (run row27034Orientation.signs 1 0x6340) = box27034_5_gram193_run0 :=
  box27034_5_gram193_run0_eq

private def box27034_5_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram193_run0 0 0 0 11 (87501672239782) false).map Grid.toRows)
private def box27034_5_gram193_left : Option (Grid 12) := box27034_5_gram193_leftRows.map Grid.ofRows
private theorem box27034_5_gram193_left_eq : splitChild? row27034Orientation.signs box27034_5_gram193_run0 0 0 0 11 (87501672239782) false = box27034_5_gram193_left := by decide +kernel

private def box27034_5_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram193_run0 0 0 0 11 (87501672239782) true).map Grid.toRows)
private def box27034_5_gram193_right : Option (Grid 12) := box27034_5_gram193_rightRows.map Grid.ofRows
private theorem box27034_5_gram193_right_eq : splitChild? row27034Orientation.signs box27034_5_gram193_run0 0 0 0 11 (87501672239782) true = box27034_5_gram193_right := by decide +kernel

private def box27034_5_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram193_left.bind (run row27034Orientation.signs 9 0x61436320321061b021b0b260b430b130b310))).map Grid.toRows)
private def box27034_5_gram194_run0 : Option (Grid 12) := box27034_5_gram194_run0Rows.map Grid.ofRows
private theorem box27034_5_gram194_run0_eq : (box27034_5_gram193_left.bind (run row27034Orientation.signs 9 0x61436320321061b021b0b260b430b130b310)) = box27034_5_gram194_run0 := by decide +kernel

private theorem box27034_5_gram194_run : box27034_5_gram193_left.bind (run row27034Orientation.signs 9 0x61436320321061b021b0b260b430b130b310) = box27034_5_gram194_run0 :=
  box27034_5_gram194_run0_eq

private def box27034_5_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram194_run0 0 0 0 6 (89116408366095) false).map Grid.toRows)
private def box27034_5_gram194_left : Option (Grid 12) := box27034_5_gram194_leftRows.map Grid.ofRows
private theorem box27034_5_gram194_left_eq : splitChild? row27034Orientation.signs box27034_5_gram194_run0 0 0 0 6 (89116408366095) false = box27034_5_gram194_left := by decide +kernel

private def box27034_5_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram194_run0 0 0 0 6 (89116408366095) true).map Grid.toRows)
private def box27034_5_gram194_right : Option (Grid 12) := box27034_5_gram194_rightRows.map Grid.ofRows
private theorem box27034_5_gram194_right_eq : splitChild? row27034Orientation.signs box27034_5_gram194_run0 0 0 0 6 (89116408366095) true = box27034_5_gram194_right := by decide +kernel

private def box27034_5_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram194_left.bind (run row27034Orientation.signs 7 0x64b0b460b430b064b46363406310))).map Grid.toRows)
private def box27034_5_gram195_run0 : Option (Grid 12) := box27034_5_gram195_run0Rows.map Grid.ofRows
private theorem box27034_5_gram195_run0_eq : (box27034_5_gram194_left.bind (run row27034Orientation.signs 7 0x64b0b460b430b064b46363406310)) = box27034_5_gram195_run0 := by decide +kernel

private theorem box27034_5_gram195_run : box27034_5_gram194_left.bind (run row27034Orientation.signs 7 0x64b0b460b430b064b46363406310) = box27034_5_gram195_run0 :=
  box27034_5_gram195_run0_eq

def box27034_5_gram195 : Tree 12 := .close 7 0x64b0b460b430b064b46363406310
private theorem box27034_5_gram195_checked : box27034_5_gram195.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram194_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram195_run (by decide +kernel)

private def box27034_5_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram194_right.bind (run row27034Orientation.signs 11 0x50b4506154b0b4606140b46361436340631065b06120))).map Grid.toRows)
private def box27034_5_gram196_run0 : Option (Grid 12) := box27034_5_gram196_run0Rows.map Grid.ofRows
private theorem box27034_5_gram196_run0_eq : (box27034_5_gram194_right.bind (run row27034Orientation.signs 11 0x50b4506154b0b4606140b46361436340631065b06120)) = box27034_5_gram196_run0 := by decide +kernel

private theorem box27034_5_gram196_run : box27034_5_gram194_right.bind (run row27034Orientation.signs 11 0x50b4506154b0b4606140b46361436340631065b06120) = box27034_5_gram196_run0 :=
  box27034_5_gram196_run0_eq

def box27034_5_gram196 : Tree 12 := .close 11 0x50b4506154b0b4606140b46361436340631065b06120
private theorem box27034_5_gram196_checked : box27034_5_gram196.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram194_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram196_run (by decide +kernel)

def box27034_5_gram194 : Tree 12 := .split 9 0x61436320321061b021b0b260b430b130b310 0 6 (89116408366095) box27034_5_gram195 box27034_5_gram196
private theorem box27034_5_gram194_checked : box27034_5_gram194.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram193_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram194_run box27034_5_gram194_left_eq box27034_5_gram194_right_eq box27034_5_gram195_checked box27034_5_gram196_checked

private def box27034_5_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram193_right.bind (run row27034Orientation.signs 8 0x61436320321061b021b0b260b430b410))).map Grid.toRows)
private def box27034_5_gram197_run0 : Option (Grid 12) := box27034_5_gram197_run0Rows.map Grid.ofRows
private theorem box27034_5_gram197_run0_eq : (box27034_5_gram193_right.bind (run row27034Orientation.signs 8 0x61436320321061b021b0b260b430b410)) = box27034_5_gram197_run0 := by decide +kernel

private theorem box27034_5_gram197_run : box27034_5_gram193_right.bind (run row27034Orientation.signs 8 0x61436320321061b021b0b260b430b410) = box27034_5_gram197_run0 :=
  box27034_5_gram197_run0_eq

private def box27034_5_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram197_run0 0 0 0 6 (89116408366095) false).map Grid.toRows)
private def box27034_5_gram197_left : Option (Grid 12) := box27034_5_gram197_leftRows.map Grid.ofRows
private theorem box27034_5_gram197_left_eq : splitChild? row27034Orientation.signs box27034_5_gram197_run0 0 0 0 6 (89116408366095) false = box27034_5_gram197_left := by decide +kernel

private def box27034_5_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram197_run0 0 0 0 6 (89116408366095) true).map Grid.toRows)
private def box27034_5_gram197_right : Option (Grid 12) := box27034_5_gram197_rightRows.map Grid.ofRows
private theorem box27034_5_gram197_right_eq : splitChild? row27034Orientation.signs box27034_5_gram197_run0 0 0 0 6 (89116408366095) true = box27034_5_gram197_right := by decide +kernel

private def box27034_5_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram197_left.bind (run row27034Orientation.signs 7 0x654365b064b054b0b46063406310))).map Grid.toRows)
private def box27034_5_gram198_run0 : Option (Grid 12) := box27034_5_gram198_run0Rows.map Grid.ofRows
private theorem box27034_5_gram198_run0_eq : (box27034_5_gram197_left.bind (run row27034Orientation.signs 7 0x654365b064b054b0b46063406310)) = box27034_5_gram198_run0 := by decide +kernel

private theorem box27034_5_gram198_run : box27034_5_gram197_left.bind (run row27034Orientation.signs 7 0x654365b064b054b0b46063406310) = box27034_5_gram198_run0 :=
  box27034_5_gram198_run0_eq

def box27034_5_gram198 : Tree 12 := .close 7 0x654365b064b054b0b46063406310
private theorem box27034_5_gram198_checked : box27034_5_gram198.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram197_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram198_run (by decide +kernel)

private def box27034_5_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram197_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_5_gram199_run0 : Option (Grid 12) := box27034_5_gram199_run0Rows.map Grid.ofRows
private theorem box27034_5_gram199_run0_eq : (box27034_5_gram197_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_5_gram199_run0 := by decide +kernel

private theorem box27034_5_gram199_run : box27034_5_gram197_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_5_gram199_run0 :=
  box27034_5_gram199_run0_eq

def box27034_5_gram199 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_5_gram199_checked : box27034_5_gram199.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram197_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram199_run (by decide +kernel)

def box27034_5_gram197 : Tree 12 := .split 8 0x61436320321061b021b0b260b430b410 0 6 (89116408366095) box27034_5_gram198 box27034_5_gram199
private theorem box27034_5_gram197_checked : box27034_5_gram197.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram193_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram197_run box27034_5_gram197_left_eq box27034_5_gram197_right_eq box27034_5_gram198_checked box27034_5_gram199_checked

def box27034_5_gram193 : Tree 12 := .split 1 0x6340 0 11 (87501672239782) box27034_5_gram194 box27034_5_gram197
private theorem box27034_5_gram193_checked : box27034_5_gram193.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram192_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram193_run box27034_5_gram193_left_eq box27034_5_gram193_right_eq box27034_5_gram194_checked box27034_5_gram197_checked

private def box27034_5_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram192_right.bind (run row27034Orientation.signs 6 0xb160b14061406143b4606340))).map Grid.toRows)
private def box27034_5_gram200_run0 : Option (Grid 12) := box27034_5_gram200_run0Rows.map Grid.ofRows
private theorem box27034_5_gram200_run0_eq : (box27034_5_gram192_right.bind (run row27034Orientation.signs 6 0xb160b14061406143b4606340)) = box27034_5_gram200_run0 := by decide +kernel

private theorem box27034_5_gram200_run : box27034_5_gram192_right.bind (run row27034Orientation.signs 6 0xb160b14061406143b4606340) = box27034_5_gram200_run0 :=
  box27034_5_gram200_run0_eq

def box27034_5_gram200 : Tree 12 := .close 6 0xb160b14061406143b4606340
private theorem box27034_5_gram200_checked : box27034_5_gram200.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram192_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram200_run (by decide +kernel)

def box27034_5_gram192 : Tree 12 := .split 1 0x6320 4 6 (-65738790323292) box27034_5_gram193 box27034_5_gram200
private theorem box27034_5_gram192_checked : box27034_5_gram192.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram190_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram192_run box27034_5_gram192_left_eq box27034_5_gram192_right_eq box27034_5_gram193_checked box27034_5_gram200_checked

def box27034_5_gram190 : Tree 12 := .split 1 0xb430 0 6 (65738790323292) box27034_5_gram191 box27034_5_gram192
private theorem box27034_5_gram190_checked : box27034_5_gram190.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram182_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram190_run box27034_5_gram190_left_eq box27034_5_gram190_right_eq box27034_5_gram191_checked box27034_5_gram192_checked

def box27034_5_gram182 : Tree 12 := .split 0 0x0 0 11 (63801106971717) box27034_5_gram183 box27034_5_gram190
private theorem box27034_5_gram182_checked : box27034_5_gram182.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram112_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram182_run box27034_5_gram182_left_eq box27034_5_gram182_right_eq box27034_5_gram183_checked box27034_5_gram190_checked

def box27034_5_gram112 : Tree 12 := .split 0 0x0 4 6 (-112494026408898) box27034_5_gram113 box27034_5_gram182
theorem box27034_5_gram112_checked : box27034_5_gram112.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram111_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram112_run box27034_5_gram112_left_eq box27034_5_gram112_right_eq box27034_5_gram113_checked box27034_5_gram182_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
