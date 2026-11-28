module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box06.Bounds

/-! # Gram checks for row 27034 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27034_6_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram115_left.bind (run row27034Orientation.signs 1 0x6320))).map Grid.toRows)
private def box27034_6_gram116_run0 : Option (Grid 12) := box27034_6_gram116_run0Rows.map Grid.ofRows
private theorem box27034_6_gram116_run0_eq : (box27034_6_gram115_left.bind (run row27034Orientation.signs 1 0x6320)) = box27034_6_gram116_run0 := by decide +kernel

private theorem box27034_6_gram116_run : box27034_6_gram115_left.bind (run row27034Orientation.signs 1 0x6320) = box27034_6_gram116_run0 :=
  box27034_6_gram116_run0_eq

private def box27034_6_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram116_run0 0 0 4 6 (-113219021286511) false).map Grid.toRows)
private def box27034_6_gram116_left : Option (Grid 12) := box27034_6_gram116_leftRows.map Grid.ofRows
private theorem box27034_6_gram116_left_eq : splitChild? row27034Orientation.signs box27034_6_gram116_run0 0 0 4 6 (-113219021286511) false = box27034_6_gram116_left := by decide +kernel

private def box27034_6_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram116_run0 0 0 4 6 (-113219021286511) true).map Grid.toRows)
private def box27034_6_gram116_right : Option (Grid 12) := box27034_6_gram116_rightRows.map Grid.ofRows
private theorem box27034_6_gram116_right_eq : splitChild? row27034Orientation.signs box27034_6_gram116_run0 0 0 4 6 (-113219021286511) true = box27034_6_gram116_right := by decide +kernel

private def box27034_6_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram116_left.bind (run row27034Orientation.signs 1 0xb496))).map Grid.toRows)
private def box27034_6_gram117_run0 : Option (Grid 12) := box27034_6_gram117_run0Rows.map Grid.ofRows
private theorem box27034_6_gram117_run0_eq : (box27034_6_gram116_left.bind (run row27034Orientation.signs 1 0xb496)) = box27034_6_gram117_run0 := by decide +kernel

private theorem box27034_6_gram117_run : box27034_6_gram116_left.bind (run row27034Orientation.signs 1 0xb496) = box27034_6_gram117_run0 :=
  box27034_6_gram117_run0_eq

private def box27034_6_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram117_run0 0 0 0 11 (64470224410968) false).map Grid.toRows)
private def box27034_6_gram117_left : Option (Grid 12) := box27034_6_gram117_leftRows.map Grid.ofRows
private theorem box27034_6_gram117_left_eq : splitChild? row27034Orientation.signs box27034_6_gram117_run0 0 0 0 11 (64470224410968) false = box27034_6_gram117_left := by decide +kernel

private def box27034_6_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram117_run0 0 0 0 11 (64470224410968) true).map Grid.toRows)
private def box27034_6_gram117_right : Option (Grid 12) := box27034_6_gram117_rightRows.map Grid.ofRows
private theorem box27034_6_gram117_right_eq : splitChild? row27034Orientation.signs box27034_6_gram117_run0 0 0 0 11 (64470224410968) true = box27034_6_gram117_right := by decide +kernel

private def box27034_6_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram117_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_6_gram118_run0 : Option (Grid 12) := box27034_6_gram118_run0Rows.map Grid.ofRows
private theorem box27034_6_gram118_run0_eq : (box27034_6_gram117_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_6_gram118_run0 := by decide +kernel

private theorem box27034_6_gram118_run : box27034_6_gram117_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_6_gram118_run0 :=
  box27034_6_gram118_run0_eq

private def box27034_6_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram118_run0 0 0 0 6 (66641564686244) false).map Grid.toRows)
private def box27034_6_gram118_left : Option (Grid 12) := box27034_6_gram118_leftRows.map Grid.ofRows
private theorem box27034_6_gram118_left_eq : splitChild? row27034Orientation.signs box27034_6_gram118_run0 0 0 0 6 (66641564686244) false = box27034_6_gram118_left := by decide +kernel

private def box27034_6_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram118_run0 0 0 0 6 (66641564686244) true).map Grid.toRows)
private def box27034_6_gram118_right : Option (Grid 12) := box27034_6_gram118_rightRows.map Grid.ofRows
private theorem box27034_6_gram118_right_eq : splitChild? row27034Orientation.signs box27034_6_gram118_run0 0 0 0 6 (66641564686244) true = box27034_6_gram118_right := by decide +kernel

private def box27034_6_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram118_left.bind (run row27034Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box27034_6_gram119_run0 : Option (Grid 12) := box27034_6_gram119_run0Rows.map Grid.ofRows
private theorem box27034_6_gram119_run0_eq : (box27034_6_gram118_left.bind (run row27034Orientation.signs 1 0x90b6)) = box27034_6_gram119_run0 := by decide +kernel

private theorem box27034_6_gram119_run : box27034_6_gram118_left.bind (run row27034Orientation.signs 1 0x90b6) = box27034_6_gram119_run0 :=
  box27034_6_gram119_run0_eq

private def box27034_6_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram119_run0 0 0 4 6 (-159796477886777) false).map Grid.toRows)
private def box27034_6_gram119_left : Option (Grid 12) := box27034_6_gram119_leftRows.map Grid.ofRows
private theorem box27034_6_gram119_left_eq : splitChild? row27034Orientation.signs box27034_6_gram119_run0 0 0 4 6 (-159796477886777) false = box27034_6_gram119_left := by decide +kernel

private def box27034_6_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram119_run0 0 0 4 6 (-159796477886777) true).map Grid.toRows)
private def box27034_6_gram119_right : Option (Grid 12) := box27034_6_gram119_rightRows.map Grid.ofRows
private theorem box27034_6_gram119_right_eq : splitChild? row27034Orientation.signs box27034_6_gram119_run0 0 0 4 6 (-159796477886777) true = box27034_6_gram119_right := by decide +kernel

private def box27034_6_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram119_left.bind (run row27034Orientation.signs 4 0xb496b940b496b460))).map Grid.toRows)
private def box27034_6_gram120_run0 : Option (Grid 12) := box27034_6_gram120_run0Rows.map Grid.ofRows
private theorem box27034_6_gram120_run0_eq : (box27034_6_gram119_left.bind (run row27034Orientation.signs 4 0xb496b940b496b460)) = box27034_6_gram120_run0 := by decide +kernel

private theorem box27034_6_gram120_run : box27034_6_gram119_left.bind (run row27034Orientation.signs 4 0xb496b940b496b460) = box27034_6_gram120_run0 :=
  box27034_6_gram120_run0_eq

def box27034_6_gram120 : Tree 12 := .close 4 0xb496b940b496b460
private theorem box27034_6_gram120_checked : box27034_6_gram120.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram119_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram120_run (by decide +kernel)

private def box27034_6_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram119_right.bind (run row27034Orientation.signs 6 0xb06464b9b496b96464b0b460))).map Grid.toRows)
private def box27034_6_gram121_run0 : Option (Grid 12) := box27034_6_gram121_run0Rows.map Grid.ofRows
private theorem box27034_6_gram121_run0_eq : (box27034_6_gram119_right.bind (run row27034Orientation.signs 6 0xb06464b9b496b96464b0b460)) = box27034_6_gram121_run0 := by decide +kernel

private theorem box27034_6_gram121_run : box27034_6_gram119_right.bind (run row27034Orientation.signs 6 0xb06464b9b496b96464b0b460) = box27034_6_gram121_run0 :=
  box27034_6_gram121_run0_eq

def box27034_6_gram121 : Tree 12 := .close 6 0xb06464b9b496b96464b0b460
private theorem box27034_6_gram121_checked : box27034_6_gram121.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram119_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram121_run (by decide +kernel)

def box27034_6_gram119 : Tree 12 := .split 1 0x90b6 4 6 (-159796477886777) box27034_6_gram120 box27034_6_gram121
private theorem box27034_6_gram119_checked : box27034_6_gram119.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram118_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram119_run box27034_6_gram119_left_eq box27034_6_gram119_right_eq box27034_6_gram120_checked box27034_6_gram121_checked

private def box27034_6_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram118_right.bind (run row27034Orientation.signs 1 0x6140))).map Grid.toRows)
private def box27034_6_gram122_run0 : Option (Grid 12) := box27034_6_gram122_run0Rows.map Grid.ofRows
private theorem box27034_6_gram122_run0_eq : (box27034_6_gram118_right.bind (run row27034Orientation.signs 1 0x6140)) = box27034_6_gram122_run0 := by decide +kernel

private theorem box27034_6_gram122_run : box27034_6_gram118_right.bind (run row27034Orientation.signs 1 0x6140) = box27034_6_gram122_run0 :=
  box27034_6_gram122_run0_eq

private def box27034_6_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram122_run0 0 0 4 6 (-159796477886777) false).map Grid.toRows)
private def box27034_6_gram122_left : Option (Grid 12) := box27034_6_gram122_leftRows.map Grid.ofRows
private theorem box27034_6_gram122_left_eq : splitChild? row27034Orientation.signs box27034_6_gram122_run0 0 0 4 6 (-159796477886777) false = box27034_6_gram122_left := by decide +kernel

private def box27034_6_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram122_run0 0 0 4 6 (-159796477886777) true).map Grid.toRows)
private def box27034_6_gram122_right : Option (Grid 12) := box27034_6_gram122_rightRows.map Grid.ofRows
private theorem box27034_6_gram122_right_eq : splitChild? row27034Orientation.signs box27034_6_gram122_run0 0 0 4 6 (-159796477886777) true = box27034_6_gram122_right := by decide +kernel

private def box27034_6_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram122_left.bind (run row27034Orientation.signs 1 0xb496))).map Grid.toRows)
private def box27034_6_gram123_run0 : Option (Grid 12) := box27034_6_gram123_run0Rows.map Grid.ofRows
private theorem box27034_6_gram123_run0_eq : (box27034_6_gram122_left.bind (run row27034Orientation.signs 1 0xb496)) = box27034_6_gram123_run0 := by decide +kernel

private theorem box27034_6_gram123_run : box27034_6_gram122_left.bind (run row27034Orientation.signs 1 0xb496) = box27034_6_gram123_run0 :=
  box27034_6_gram123_run0_eq

private def box27034_6_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram123_run0 0 0 0 11 (40819606064955) false).map Grid.toRows)
private def box27034_6_gram123_left : Option (Grid 12) := box27034_6_gram123_leftRows.map Grid.ofRows
private theorem box27034_6_gram123_left_eq : splitChild? row27034Orientation.signs box27034_6_gram123_run0 0 0 0 11 (40819606064955) false = box27034_6_gram123_left := by decide +kernel

private def box27034_6_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram123_run0 0 0 0 11 (40819606064955) true).map Grid.toRows)
private def box27034_6_gram123_right : Option (Grid 12) := box27034_6_gram123_rightRows.map Grid.ofRows
private theorem box27034_6_gram123_right_eq : splitChild? row27034Orientation.signs box27034_6_gram123_run0 0 0 0 11 (40819606064955) true = box27034_6_gram123_right := by decide +kernel

private theorem box27034_6_gram124_run : box27034_6_gram123_left.bind (run row27034Orientation.signs 0 0x0) = box27034_6_gram123_left :=
  run_from_zero row27034Orientation.signs 0 box27034_6_gram123_left

private def box27034_6_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram123_left 0 0 0 6 (89930292986377) false).map Grid.toRows)
private def box27034_6_gram124_left : Option (Grid 12) := box27034_6_gram124_leftRows.map Grid.ofRows
private theorem box27034_6_gram124_left_eq : splitChild? row27034Orientation.signs box27034_6_gram123_left 0 0 0 6 (89930292986377) false = box27034_6_gram124_left := by decide +kernel

private def box27034_6_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram123_left 0 0 0 6 (89930292986377) true).map Grid.toRows)
private def box27034_6_gram124_right : Option (Grid 12) := box27034_6_gram124_rightRows.map Grid.ofRows
private theorem box27034_6_gram124_right_eq : splitChild? row27034Orientation.signs box27034_6_gram123_left 0 0 0 6 (89930292986377) true = box27034_6_gram124_right := by decide +kernel

private def box27034_6_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram124_left.bind (run row27034Orientation.signs 15 0xb496b940906292b393646340631061b0b3403240b140b96442b0b460b260))).map Grid.toRows)
private def box27034_6_gram125_run0 : Option (Grid 12) := box27034_6_gram125_run0Rows.map Grid.ofRows
private theorem box27034_6_gram125_run0_eq : (box27034_6_gram124_left.bind (run row27034Orientation.signs 15 0xb496b940906292b393646340631061b0b3403240b140b96442b0b460b260)) = box27034_6_gram125_run0 := by decide +kernel

private theorem box27034_6_gram125_run : box27034_6_gram124_left.bind (run row27034Orientation.signs 15 0xb496b940906292b393646340631061b0b3403240b140b96442b0b460b260) = box27034_6_gram125_run0 :=
  box27034_6_gram125_run0_eq

def box27034_6_gram125 : Tree 12 := .close 15 0xb496b940906292b393646340631061b0b3403240b140b96442b0b460b260
private theorem box27034_6_gram125_checked : box27034_6_gram125.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram124_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram125_run (by decide +kernel)

private def box27034_6_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram124_right.bind (run row27034Orientation.signs 2 0x90b6b260))).map Grid.toRows)
private def box27034_6_gram126_run0 : Option (Grid 12) := box27034_6_gram126_run0Rows.map Grid.ofRows
private theorem box27034_6_gram126_run0_eq : (box27034_6_gram124_right.bind (run row27034Orientation.signs 2 0x90b6b260)) = box27034_6_gram126_run0 := by decide +kernel

private theorem box27034_6_gram126_run : box27034_6_gram124_right.bind (run row27034Orientation.signs 2 0x90b6b260) = box27034_6_gram126_run0 :=
  box27034_6_gram126_run0_eq

private def box27034_6_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram126_run0 0 0 4 6 (-183085206186910) false).map Grid.toRows)
private def box27034_6_gram126_left : Option (Grid 12) := box27034_6_gram126_leftRows.map Grid.ofRows
private theorem box27034_6_gram126_left_eq : splitChild? row27034Orientation.signs box27034_6_gram126_run0 0 0 4 6 (-183085206186910) false = box27034_6_gram126_left := by decide +kernel

private def box27034_6_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram126_run0 0 0 4 6 (-183085206186910) true).map Grid.toRows)
private def box27034_6_gram126_right : Option (Grid 12) := box27034_6_gram126_rightRows.map Grid.ofRows
private theorem box27034_6_gram126_right_eq : splitChild? row27034Orientation.signs box27034_6_gram126_run0 0 0 4 6 (-183085206186910) true = box27034_6_gram126_right := by decide +kernel

private def box27034_6_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram126_left.bind (run row27034Orientation.signs 9 0xb92092b690b4b964906292b6b496b964b460))).map Grid.toRows)
private def box27034_6_gram127_run0 : Option (Grid 12) := box27034_6_gram127_run0Rows.map Grid.ofRows
private theorem box27034_6_gram127_run0_eq : (box27034_6_gram126_left.bind (run row27034Orientation.signs 9 0xb92092b690b4b964906292b6b496b964b460)) = box27034_6_gram127_run0 := by decide +kernel

private theorem box27034_6_gram127_run : box27034_6_gram126_left.bind (run row27034Orientation.signs 9 0xb92092b690b4b964906292b6b496b964b460) = box27034_6_gram127_run0 :=
  box27034_6_gram127_run0_eq

def box27034_6_gram127 : Tree 12 := .close 9 0xb92092b690b4b964906292b6b496b964b460
private theorem box27034_6_gram127_checked : box27034_6_gram127.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram126_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram127_run (by decide +kernel)

private def box27034_6_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram126_right.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b460))).map Grid.toRows)
private def box27034_6_gram128_run0 : Option (Grid 12) := box27034_6_gram128_run0Rows.map Grid.ofRows
private theorem box27034_6_gram128_run0_eq : (box27034_6_gram126_right.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b460)) = box27034_6_gram128_run0 := by decide +kernel

private theorem box27034_6_gram128_run : box27034_6_gram126_right.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b460) = box27034_6_gram128_run0 :=
  box27034_6_gram128_run0_eq

def box27034_6_gram128 : Tree 12 := .close 6 0x209692b490b4b96442b0b460
private theorem box27034_6_gram128_checked : box27034_6_gram128.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram126_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram128_run (by decide +kernel)

def box27034_6_gram126 : Tree 12 := .split 2 0x90b6b260 4 6 (-183085206186910) box27034_6_gram127 box27034_6_gram128
private theorem box27034_6_gram126_checked : box27034_6_gram126.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram124_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram126_run box27034_6_gram126_left_eq box27034_6_gram126_right_eq box27034_6_gram127_checked box27034_6_gram128_checked

def box27034_6_gram124 : Tree 12 := .split 0 0x0 0 6 (89930292986377) box27034_6_gram125 box27034_6_gram126
private theorem box27034_6_gram124_checked : box27034_6_gram124.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram123_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram124_run box27034_6_gram124_left_eq box27034_6_gram124_right_eq box27034_6_gram125_checked box27034_6_gram126_checked

private def box27034_6_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram123_right.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_6_gram129_run0 : Option (Grid 12) := box27034_6_gram129_run0Rows.map Grid.ofRows
private theorem box27034_6_gram129_run0_eq : (box27034_6_gram123_right.bind (run row27034Orientation.signs 1 0xb410)) = box27034_6_gram129_run0 := by decide +kernel

private theorem box27034_6_gram129_run : box27034_6_gram123_right.bind (run row27034Orientation.signs 1 0xb410) = box27034_6_gram129_run0 :=
  box27034_6_gram129_run0_eq

private def box27034_6_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram129_run0 0 0 0 6 (89930292986377) false).map Grid.toRows)
private def box27034_6_gram129_left : Option (Grid 12) := box27034_6_gram129_leftRows.map Grid.ofRows
private theorem box27034_6_gram129_left_eq : splitChild? row27034Orientation.signs box27034_6_gram129_run0 0 0 0 6 (89930292986377) false = box27034_6_gram129_left := by decide +kernel

private def box27034_6_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram129_run0 0 0 0 6 (89930292986377) true).map Grid.toRows)
private def box27034_6_gram129_right : Option (Grid 12) := box27034_6_gram129_rightRows.map Grid.ofRows
private theorem box27034_6_gram129_right_eq : splitChild? row27034Orientation.signs box27034_6_gram129_run0 0 0 0 6 (89930292986377) true = box27034_6_gram129_right := by decide +kernel

private def box27034_6_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram129_left.bind (run row27034Orientation.signs 4 0xb496b94090b6b460))).map Grid.toRows)
private def box27034_6_gram130_run0 : Option (Grid 12) := box27034_6_gram130_run0Rows.map Grid.ofRows
private theorem box27034_6_gram130_run0_eq : (box27034_6_gram129_left.bind (run row27034Orientation.signs 4 0xb496b94090b6b460)) = box27034_6_gram130_run0 := by decide +kernel

private theorem box27034_6_gram130_run : box27034_6_gram129_left.bind (run row27034Orientation.signs 4 0xb496b94090b6b460) = box27034_6_gram130_run0 :=
  box27034_6_gram130_run0_eq

def box27034_6_gram130 : Tree 12 := .close 4 0xb496b94090b6b460
private theorem box27034_6_gram130_checked : box27034_6_gram130.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram129_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram130_run (by decide +kernel)

private def box27034_6_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram129_right.bind (run row27034Orientation.signs 3 0x90b6b460b260))).map Grid.toRows)
private def box27034_6_gram131_run0 : Option (Grid 12) := box27034_6_gram131_run0Rows.map Grid.ofRows
private theorem box27034_6_gram131_run0_eq : (box27034_6_gram129_right.bind (run row27034Orientation.signs 3 0x90b6b460b260)) = box27034_6_gram131_run0 := by decide +kernel

private theorem box27034_6_gram131_run : box27034_6_gram129_right.bind (run row27034Orientation.signs 3 0x90b6b460b260) = box27034_6_gram131_run0 :=
  box27034_6_gram131_run0_eq

private def box27034_6_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram131_run0 0 0 4 6 (-183085206186910) false).map Grid.toRows)
private def box27034_6_gram131_left : Option (Grid 12) := box27034_6_gram131_leftRows.map Grid.ofRows
private theorem box27034_6_gram131_left_eq : splitChild? row27034Orientation.signs box27034_6_gram131_run0 0 0 4 6 (-183085206186910) false = box27034_6_gram131_left := by decide +kernel

private def box27034_6_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram131_run0 0 0 4 6 (-183085206186910) true).map Grid.toRows)
private def box27034_6_gram131_right : Option (Grid 12) := box27034_6_gram131_rightRows.map Grid.ofRows
private theorem box27034_6_gram131_right_eq : splitChild? row27034Orientation.signs box27034_6_gram131_run0 0 0 4 6 (-183085206186910) true = box27034_6_gram131_right := by decide +kernel

private def box27034_6_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram131_left.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b496))).map Grid.toRows)
private def box27034_6_gram132_run0 : Option (Grid 12) := box27034_6_gram132_run0Rows.map Grid.ofRows
private theorem box27034_6_gram132_run0_eq : (box27034_6_gram131_left.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b496)) = box27034_6_gram132_run0 := by decide +kernel

private theorem box27034_6_gram132_run : box27034_6_gram131_left.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b496) = box27034_6_gram132_run0 :=
  box27034_6_gram132_run0_eq

def box27034_6_gram132 : Tree 12 := .close 6 0x209692b490b4b96442b0b496
private theorem box27034_6_gram132_checked : box27034_6_gram132.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram131_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram132_run (by decide +kernel)

private def box27034_6_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram131_right.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b460))).map Grid.toRows)
private def box27034_6_gram133_run0 : Option (Grid 12) := box27034_6_gram133_run0Rows.map Grid.ofRows
private theorem box27034_6_gram133_run0_eq : (box27034_6_gram131_right.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b460)) = box27034_6_gram133_run0 := by decide +kernel

private theorem box27034_6_gram133_run : box27034_6_gram131_right.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b460) = box27034_6_gram133_run0 :=
  box27034_6_gram133_run0_eq

def box27034_6_gram133 : Tree 12 := .close 6 0x209692b490b4b96442b0b460
private theorem box27034_6_gram133_checked : box27034_6_gram133.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram131_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram133_run (by decide +kernel)

def box27034_6_gram131 : Tree 12 := .split 3 0x90b6b460b260 4 6 (-183085206186910) box27034_6_gram132 box27034_6_gram133
private theorem box27034_6_gram131_checked : box27034_6_gram131.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram129_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram131_run box27034_6_gram131_left_eq box27034_6_gram131_right_eq box27034_6_gram132_checked box27034_6_gram133_checked

def box27034_6_gram129 : Tree 12 := .split 1 0xb410 0 6 (89930292986377) box27034_6_gram130 box27034_6_gram131
private theorem box27034_6_gram129_checked : box27034_6_gram129.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram123_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram129_run box27034_6_gram129_left_eq box27034_6_gram129_right_eq box27034_6_gram130_checked box27034_6_gram131_checked

def box27034_6_gram123 : Tree 12 := .split 1 0xb496 0 11 (40819606064955) box27034_6_gram124 box27034_6_gram129
private theorem box27034_6_gram123_checked : box27034_6_gram123.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram122_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram123_run box27034_6_gram123_left_eq box27034_6_gram123_right_eq box27034_6_gram124_checked box27034_6_gram129_checked

private theorem box27034_6_gram134_run : box27034_6_gram122_right.bind (run row27034Orientation.signs 0 0x0) = box27034_6_gram122_right :=
  run_from_zero row27034Orientation.signs 0 box27034_6_gram122_right

private def box27034_6_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram122_right 0 0 0 11 (40819606064955) false).map Grid.toRows)
private def box27034_6_gram134_left : Option (Grid 12) := box27034_6_gram134_leftRows.map Grid.ofRows
private theorem box27034_6_gram134_left_eq : splitChild? row27034Orientation.signs box27034_6_gram122_right 0 0 0 11 (40819606064955) false = box27034_6_gram134_left := by decide +kernel

private def box27034_6_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram122_right 0 0 0 11 (40819606064955) true).map Grid.toRows)
private def box27034_6_gram134_right : Option (Grid 12) := box27034_6_gram134_rightRows.map Grid.ofRows
private theorem box27034_6_gram134_right_eq : splitChild? row27034Orientation.signs box27034_6_gram122_right 0 0 0 11 (40819606064955) true = box27034_6_gram134_right := by decide +kernel

private def box27034_6_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram134_left.bind (run row27034Orientation.signs 14 0x6420429692b393646340631032b061b0b340b140b96442b0b460b260))).map Grid.toRows)
private def box27034_6_gram135_run0 : Option (Grid 12) := box27034_6_gram135_run0Rows.map Grid.ofRows
private theorem box27034_6_gram135_run0_eq : (box27034_6_gram134_left.bind (run row27034Orientation.signs 14 0x6420429692b393646340631032b061b0b340b140b96442b0b460b260)) = box27034_6_gram135_run0 := by decide +kernel

private theorem box27034_6_gram135_run : box27034_6_gram134_left.bind (run row27034Orientation.signs 14 0x6420429692b393646340631032b061b0b340b140b96442b0b460b260) = box27034_6_gram135_run0 :=
  box27034_6_gram135_run0_eq

def box27034_6_gram135 : Tree 12 := .close 14 0x6420429692b393646340631032b061b0b340b140b96442b0b460b260
private theorem box27034_6_gram135_checked : box27034_6_gram135.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram134_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram135_run (by decide +kernel)

private def box27034_6_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram134_right.bind (run row27034Orientation.signs 13 0x429692b3b96393646340631061b0b3403240b14042b0b460b260))).map Grid.toRows)
private def box27034_6_gram136_run0 : Option (Grid 12) := box27034_6_gram136_run0Rows.map Grid.ofRows
private theorem box27034_6_gram136_run0_eq : (box27034_6_gram134_right.bind (run row27034Orientation.signs 13 0x429692b3b96393646340631061b0b3403240b14042b0b460b260)) = box27034_6_gram136_run0 := by decide +kernel

private theorem box27034_6_gram136_run : box27034_6_gram134_right.bind (run row27034Orientation.signs 13 0x429692b3b96393646340631061b0b3403240b14042b0b460b260) = box27034_6_gram136_run0 :=
  box27034_6_gram136_run0_eq

def box27034_6_gram136 : Tree 12 := .close 13 0x429692b3b96393646340631061b0b3403240b14042b0b460b260
private theorem box27034_6_gram136_checked : box27034_6_gram136.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram134_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram136_run (by decide +kernel)

def box27034_6_gram134 : Tree 12 := .split 0 0x0 0 11 (40819606064955) box27034_6_gram135 box27034_6_gram136
private theorem box27034_6_gram134_checked : box27034_6_gram134.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram122_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram134_run box27034_6_gram134_left_eq box27034_6_gram134_right_eq box27034_6_gram135_checked box27034_6_gram136_checked

def box27034_6_gram122 : Tree 12 := .split 1 0x6140 4 6 (-159796477886777) box27034_6_gram123 box27034_6_gram134
private theorem box27034_6_gram122_checked : box27034_6_gram122.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram118_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram122_run box27034_6_gram122_left_eq box27034_6_gram122_right_eq box27034_6_gram123_checked box27034_6_gram134_checked

def box27034_6_gram118 : Tree 12 := .split 1 0xb410 0 6 (66641564686244) box27034_6_gram119 box27034_6_gram122
private theorem box27034_6_gram118_checked : box27034_6_gram118.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram117_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram118_run box27034_6_gram118_left_eq box27034_6_gram118_right_eq box27034_6_gram119_checked box27034_6_gram122_checked

private theorem box27034_6_gram137_run : box27034_6_gram117_right.bind (run row27034Orientation.signs 0 0x0) = box27034_6_gram117_right :=
  run_from_zero row27034Orientation.signs 0 box27034_6_gram117_right

private def box27034_6_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram117_right 0 0 0 6 (66641564686244) false).map Grid.toRows)
private def box27034_6_gram137_left : Option (Grid 12) := box27034_6_gram137_leftRows.map Grid.ofRows
private theorem box27034_6_gram137_left_eq : splitChild? row27034Orientation.signs box27034_6_gram117_right 0 0 0 6 (66641564686244) false = box27034_6_gram137_left := by decide +kernel

private def box27034_6_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram117_right 0 0 0 6 (66641564686244) true).map Grid.toRows)
private def box27034_6_gram137_right : Option (Grid 12) := box27034_6_gram137_rightRows.map Grid.ofRows
private theorem box27034_6_gram137_right_eq : splitChild? row27034Orientation.signs box27034_6_gram117_right 0 0 0 6 (66641564686244) true = box27034_6_gram137_right := by decide +kernel

private theorem box27034_6_gram138_run : box27034_6_gram137_left.bind (run row27034Orientation.signs 0 0x0) = box27034_6_gram137_left :=
  run_from_zero row27034Orientation.signs 0 box27034_6_gram137_left

private def box27034_6_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram137_left 0 0 4 6 (-159796477886777) false).map Grid.toRows)
private def box27034_6_gram138_left : Option (Grid 12) := box27034_6_gram138_leftRows.map Grid.ofRows
private theorem box27034_6_gram138_left_eq : splitChild? row27034Orientation.signs box27034_6_gram137_left 0 0 4 6 (-159796477886777) false = box27034_6_gram138_left := by decide +kernel

private def box27034_6_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram137_left 0 0 4 6 (-159796477886777) true).map Grid.toRows)
private def box27034_6_gram138_right : Option (Grid 12) := box27034_6_gram138_rightRows.map Grid.ofRows
private theorem box27034_6_gram138_right_eq : splitChild? row27034Orientation.signs box27034_6_gram137_left 0 0 4 6 (-159796477886777) true = box27034_6_gram138_right := by decide +kernel

private def box27034_6_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram138_left.bind (run row27034Orientation.signs 1 0xb496))).map Grid.toRows)
private def box27034_6_gram139_run0 : Option (Grid 12) := box27034_6_gram139_run0Rows.map Grid.ofRows
private theorem box27034_6_gram139_run0_eq : (box27034_6_gram138_left.bind (run row27034Orientation.signs 1 0xb496)) = box27034_6_gram139_run0 := by decide +kernel

private theorem box27034_6_gram139_run : box27034_6_gram138_left.bind (run row27034Orientation.signs 1 0xb496) = box27034_6_gram139_run0 :=
  box27034_6_gram139_run0_eq

private def box27034_6_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram139_run0 0 0 0 11 (88120842756980) false).map Grid.toRows)
private def box27034_6_gram139_left : Option (Grid 12) := box27034_6_gram139_leftRows.map Grid.ofRows
private theorem box27034_6_gram139_left_eq : splitChild? row27034Orientation.signs box27034_6_gram139_run0 0 0 0 11 (88120842756980) false = box27034_6_gram139_left := by decide +kernel

private def box27034_6_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram139_run0 0 0 0 11 (88120842756980) true).map Grid.toRows)
private def box27034_6_gram139_right : Option (Grid 12) := box27034_6_gram139_rightRows.map Grid.ofRows
private theorem box27034_6_gram139_right_eq : splitChild? row27034Orientation.signs box27034_6_gram139_run0 0 0 0 11 (88120842756980) true = box27034_6_gram139_right := by decide +kernel

private def box27034_6_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram139_left.bind (run row27034Orientation.signs 2 0x90b6b410))).map Grid.toRows)
private def box27034_6_gram140_run0 : Option (Grid 12) := box27034_6_gram140_run0Rows.map Grid.ofRows
private theorem box27034_6_gram140_run0_eq : (box27034_6_gram139_left.bind (run row27034Orientation.signs 2 0x90b6b410)) = box27034_6_gram140_run0 := by decide +kernel

private theorem box27034_6_gram140_run : box27034_6_gram139_left.bind (run row27034Orientation.signs 2 0x90b6b410) = box27034_6_gram140_run0 :=
  box27034_6_gram140_run0_eq

private def box27034_6_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram140_run0 0 0 0 6 (43352836386111) false).map Grid.toRows)
private def box27034_6_gram140_left : Option (Grid 12) := box27034_6_gram140_leftRows.map Grid.ofRows
private theorem box27034_6_gram140_left_eq : splitChild? row27034Orientation.signs box27034_6_gram140_run0 0 0 0 6 (43352836386111) false = box27034_6_gram140_left := by decide +kernel

private def box27034_6_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram140_run0 0 0 0 6 (43352836386111) true).map Grid.toRows)
private def box27034_6_gram140_right : Option (Grid 12) := box27034_6_gram140_rightRows.map Grid.ofRows
private theorem box27034_6_gram140_right_eq : splitChild? row27034Orientation.signs box27034_6_gram140_run0 0 0 0 6 (43352836386111) true = box27034_6_gram140_right := by decide +kernel

private def box27034_6_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram140_left.bind (run row27034Orientation.signs 6 0x109690b4b964b06464b0b460))).map Grid.toRows)
private def box27034_6_gram141_run0 : Option (Grid 12) := box27034_6_gram141_run0Rows.map Grid.ofRows
private theorem box27034_6_gram141_run0_eq : (box27034_6_gram140_left.bind (run row27034Orientation.signs 6 0x109690b4b964b06464b0b460)) = box27034_6_gram141_run0 := by decide +kernel

private theorem box27034_6_gram141_run : box27034_6_gram140_left.bind (run row27034Orientation.signs 6 0x109690b4b964b06464b0b460) = box27034_6_gram141_run0 :=
  box27034_6_gram141_run0_eq

def box27034_6_gram141 : Tree 12 := .close 6 0x109690b4b964b06464b0b460
private theorem box27034_6_gram141_checked : box27034_6_gram141.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram140_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram141_run (by decide +kernel)

private def box27034_6_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram140_right.bind (run row27034Orientation.signs 5 0x109690b4b96464b0b460))).map Grid.toRows)
private def box27034_6_gram142_run0 : Option (Grid 12) := box27034_6_gram142_run0Rows.map Grid.ofRows
private theorem box27034_6_gram142_run0_eq : (box27034_6_gram140_right.bind (run row27034Orientation.signs 5 0x109690b4b96464b0b460)) = box27034_6_gram142_run0 := by decide +kernel

private theorem box27034_6_gram142_run : box27034_6_gram140_right.bind (run row27034Orientation.signs 5 0x109690b4b96464b0b460) = box27034_6_gram142_run0 :=
  box27034_6_gram142_run0_eq

def box27034_6_gram142 : Tree 12 := .close 5 0x109690b4b96464b0b460
private theorem box27034_6_gram142_checked : box27034_6_gram142.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram140_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram142_run (by decide +kernel)

def box27034_6_gram140 : Tree 12 := .split 2 0x90b6b410 0 6 (43352836386111) box27034_6_gram141 box27034_6_gram142
private theorem box27034_6_gram140_checked : box27034_6_gram140.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram139_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram140_run box27034_6_gram140_left_eq box27034_6_gram140_right_eq box27034_6_gram141_checked box27034_6_gram142_checked

private def box27034_6_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram139_right.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_6_gram143_run0 : Option (Grid 12) := box27034_6_gram143_run0Rows.map Grid.ofRows
private theorem box27034_6_gram143_run0_eq : (box27034_6_gram139_right.bind (run row27034Orientation.signs 1 0xb410)) = box27034_6_gram143_run0 := by decide +kernel

private theorem box27034_6_gram143_run : box27034_6_gram139_right.bind (run row27034Orientation.signs 1 0xb410) = box27034_6_gram143_run0 :=
  box27034_6_gram143_run0_eq

private def box27034_6_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram143_run0 0 0 0 6 (43352836386111) false).map Grid.toRows)
private def box27034_6_gram143_left : Option (Grid 12) := box27034_6_gram143_leftRows.map Grid.ofRows
private theorem box27034_6_gram143_left_eq : splitChild? row27034Orientation.signs box27034_6_gram143_run0 0 0 0 6 (43352836386111) false = box27034_6_gram143_left := by decide +kernel

private def box27034_6_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram143_run0 0 0 0 6 (43352836386111) true).map Grid.toRows)
private def box27034_6_gram143_right : Option (Grid 12) := box27034_6_gram143_rightRows.map Grid.ofRows
private theorem box27034_6_gram143_right_eq : splitChild? row27034Orientation.signs box27034_6_gram143_run0 0 0 0 6 (43352836386111) true = box27034_6_gram143_right := by decide +kernel

private theorem box27034_6_gram144_run : box27034_6_gram143_left.bind (run row27034Orientation.signs 0 0x0) = box27034_6_gram143_left :=
  run_from_zero row27034Orientation.signs 0 box27034_6_gram143_left

private def box27034_6_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram143_left 0 0 4 6 (-183085206186910) false).map Grid.toRows)
private def box27034_6_gram144_left : Option (Grid 12) := box27034_6_gram144_leftRows.map Grid.ofRows
private theorem box27034_6_gram144_left_eq : splitChild? row27034Orientation.signs box27034_6_gram143_left 0 0 4 6 (-183085206186910) false = box27034_6_gram144_left := by decide +kernel

private def box27034_6_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram143_left 0 0 4 6 (-183085206186910) true).map Grid.toRows)
private def box27034_6_gram144_right : Option (Grid 12) := box27034_6_gram144_rightRows.map Grid.ofRows
private theorem box27034_6_gram144_right_eq : splitChild? row27034Orientation.signs box27034_6_gram143_left 0 0 4 6 (-183085206186910) true = box27034_6_gram144_right := by decide +kernel

private def box27034_6_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram144_left.bind (run row27034Orientation.signs 3 0x64b0b460b496))).map Grid.toRows)
private def box27034_6_gram145_run0 : Option (Grid 12) := box27034_6_gram145_run0Rows.map Grid.ofRows
private theorem box27034_6_gram145_run0_eq : (box27034_6_gram144_left.bind (run row27034Orientation.signs 3 0x64b0b460b496)) = box27034_6_gram145_run0 := by decide +kernel

private theorem box27034_6_gram145_run : box27034_6_gram144_left.bind (run row27034Orientation.signs 3 0x64b0b460b496) = box27034_6_gram145_run0 :=
  box27034_6_gram145_run0_eq

def box27034_6_gram145 : Tree 12 := .close 3 0x64b0b460b496
private theorem box27034_6_gram145_checked : box27034_6_gram145.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram144_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram145_run (by decide +kernel)

private def box27034_6_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram144_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_6_gram146_run0 : Option (Grid 12) := box27034_6_gram146_run0Rows.map Grid.ofRows
private theorem box27034_6_gram146_run0_eq : (box27034_6_gram144_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_6_gram146_run0 := by decide +kernel

private theorem box27034_6_gram146_run : box27034_6_gram144_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_6_gram146_run0 :=
  box27034_6_gram146_run0_eq

def box27034_6_gram146 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_6_gram146_checked : box27034_6_gram146.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram144_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram146_run (by decide +kernel)

def box27034_6_gram144 : Tree 12 := .split 0 0x0 4 6 (-183085206186910) box27034_6_gram145 box27034_6_gram146
private theorem box27034_6_gram144_checked : box27034_6_gram144.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram143_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram144_run box27034_6_gram144_left_eq box27034_6_gram144_right_eq box27034_6_gram145_checked box27034_6_gram146_checked

private theorem box27034_6_gram147_run : box27034_6_gram143_right.bind (run row27034Orientation.signs 0 0x0) = box27034_6_gram143_right :=
  run_from_zero row27034Orientation.signs 0 box27034_6_gram143_right

private def box27034_6_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram143_right 0 0 4 6 (-183085206186910) false).map Grid.toRows)
private def box27034_6_gram147_left : Option (Grid 12) := box27034_6_gram147_leftRows.map Grid.ofRows
private theorem box27034_6_gram147_left_eq : splitChild? row27034Orientation.signs box27034_6_gram143_right 0 0 4 6 (-183085206186910) false = box27034_6_gram147_left := by decide +kernel

private def box27034_6_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram143_right 0 0 4 6 (-183085206186910) true).map Grid.toRows)
private def box27034_6_gram147_right : Option (Grid 12) := box27034_6_gram147_rightRows.map Grid.ofRows
private theorem box27034_6_gram147_right_eq : splitChild? row27034Orientation.signs box27034_6_gram143_right 0 0 4 6 (-183085206186910) true = box27034_6_gram147_right := by decide +kernel

private def box27034_6_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram147_left.bind (run row27034Orientation.signs 3 0x64b0b460b496))).map Grid.toRows)
private def box27034_6_gram148_run0 : Option (Grid 12) := box27034_6_gram148_run0Rows.map Grid.ofRows
private theorem box27034_6_gram148_run0_eq : (box27034_6_gram147_left.bind (run row27034Orientation.signs 3 0x64b0b460b496)) = box27034_6_gram148_run0 := by decide +kernel

private theorem box27034_6_gram148_run : box27034_6_gram147_left.bind (run row27034Orientation.signs 3 0x64b0b460b496) = box27034_6_gram148_run0 :=
  box27034_6_gram148_run0_eq

def box27034_6_gram148 : Tree 12 := .close 3 0x64b0b460b496
private theorem box27034_6_gram148_checked : box27034_6_gram148.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram147_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram148_run (by decide +kernel)

private def box27034_6_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram147_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_6_gram149_run0 : Option (Grid 12) := box27034_6_gram149_run0Rows.map Grid.ofRows
private theorem box27034_6_gram149_run0_eq : (box27034_6_gram147_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_6_gram149_run0 := by decide +kernel

private theorem box27034_6_gram149_run : box27034_6_gram147_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_6_gram149_run0 :=
  box27034_6_gram149_run0_eq

def box27034_6_gram149 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_6_gram149_checked : box27034_6_gram149.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram147_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram149_run (by decide +kernel)

def box27034_6_gram147 : Tree 12 := .split 0 0x0 4 6 (-183085206186910) box27034_6_gram148 box27034_6_gram149
private theorem box27034_6_gram147_checked : box27034_6_gram147.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram143_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram147_run box27034_6_gram147_left_eq box27034_6_gram147_right_eq box27034_6_gram148_checked box27034_6_gram149_checked

def box27034_6_gram143 : Tree 12 := .split 1 0xb410 0 6 (43352836386111) box27034_6_gram144 box27034_6_gram147
private theorem box27034_6_gram143_checked : box27034_6_gram143.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram139_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram143_run box27034_6_gram143_left_eq box27034_6_gram143_right_eq box27034_6_gram144_checked box27034_6_gram147_checked

def box27034_6_gram139 : Tree 12 := .split 1 0xb496 0 11 (88120842756980) box27034_6_gram140 box27034_6_gram143
private theorem box27034_6_gram139_checked : box27034_6_gram139.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram138_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram139_run box27034_6_gram139_left_eq box27034_6_gram139_right_eq box27034_6_gram140_checked box27034_6_gram143_checked

private theorem box27034_6_gram150_run : box27034_6_gram138_right.bind (run row27034Orientation.signs 0 0x0) = box27034_6_gram138_right :=
  run_from_zero row27034Orientation.signs 0 box27034_6_gram138_right

private def box27034_6_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram138_right 0 0 0 11 (88120842756980) false).map Grid.toRows)
private def box27034_6_gram150_left : Option (Grid 12) := box27034_6_gram150_leftRows.map Grid.ofRows
private theorem box27034_6_gram150_left_eq : splitChild? row27034Orientation.signs box27034_6_gram138_right 0 0 0 11 (88120842756980) false = box27034_6_gram150_left := by decide +kernel

private def box27034_6_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram138_right 0 0 0 11 (88120842756980) true).map Grid.toRows)
private def box27034_6_gram150_right : Option (Grid 12) := box27034_6_gram150_rightRows.map Grid.ofRows
private theorem box27034_6_gram150_right_eq : splitChild? row27034Orientation.signs box27034_6_gram138_right 0 0 0 11 (88120842756980) true = box27034_6_gram150_right := by decide +kernel

private def box27034_6_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram150_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_6_gram151_run0 : Option (Grid 12) := box27034_6_gram151_run0Rows.map Grid.ofRows
private theorem box27034_6_gram151_run0_eq : (box27034_6_gram150_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_6_gram151_run0 := by decide +kernel

private theorem box27034_6_gram151_run : box27034_6_gram150_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_6_gram151_run0 :=
  box27034_6_gram151_run0_eq

private def box27034_6_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram151_run0 0 0 0 6 (43352836386111) false).map Grid.toRows)
private def box27034_6_gram151_left : Option (Grid 12) := box27034_6_gram151_leftRows.map Grid.ofRows
private theorem box27034_6_gram151_left_eq : splitChild? row27034Orientation.signs box27034_6_gram151_run0 0 0 0 6 (43352836386111) false = box27034_6_gram151_left := by decide +kernel

private def box27034_6_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram151_run0 0 0 0 6 (43352836386111) true).map Grid.toRows)
private def box27034_6_gram151_right : Option (Grid 12) := box27034_6_gram151_rightRows.map Grid.ofRows
private theorem box27034_6_gram151_right_eq : splitChild? row27034Orientation.signs box27034_6_gram151_run0 0 0 0 6 (43352836386111) true = box27034_6_gram151_right := by decide +kernel

private def box27034_6_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram151_left.bind (run row27034Orientation.signs 3 0xb49664b0b460))).map Grid.toRows)
private def box27034_6_gram152_run0 : Option (Grid 12) := box27034_6_gram152_run0Rows.map Grid.ofRows
private theorem box27034_6_gram152_run0_eq : (box27034_6_gram151_left.bind (run row27034Orientation.signs 3 0xb49664b0b460)) = box27034_6_gram152_run0 := by decide +kernel

private theorem box27034_6_gram152_run : box27034_6_gram151_left.bind (run row27034Orientation.signs 3 0xb49664b0b460) = box27034_6_gram152_run0 :=
  box27034_6_gram152_run0_eq

def box27034_6_gram152 : Tree 12 := .close 3 0xb49664b0b460
private theorem box27034_6_gram152_checked : box27034_6_gram152.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram151_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram152_run (by decide +kernel)

private def box27034_6_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram151_right.bind (run row27034Orientation.signs 3 0xb49664b0b460))).map Grid.toRows)
private def box27034_6_gram153_run0 : Option (Grid 12) := box27034_6_gram153_run0Rows.map Grid.ofRows
private theorem box27034_6_gram153_run0_eq : (box27034_6_gram151_right.bind (run row27034Orientation.signs 3 0xb49664b0b460)) = box27034_6_gram153_run0 := by decide +kernel

private theorem box27034_6_gram153_run : box27034_6_gram151_right.bind (run row27034Orientation.signs 3 0xb49664b0b460) = box27034_6_gram153_run0 :=
  box27034_6_gram153_run0_eq

def box27034_6_gram153 : Tree 12 := .close 3 0xb49664b0b460
private theorem box27034_6_gram153_checked : box27034_6_gram153.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram151_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram153_run (by decide +kernel)

def box27034_6_gram151 : Tree 12 := .split 1 0xb410 0 6 (43352836386111) box27034_6_gram152 box27034_6_gram153
private theorem box27034_6_gram151_checked : box27034_6_gram151.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram150_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram151_run box27034_6_gram151_left_eq box27034_6_gram151_right_eq box27034_6_gram152_checked box27034_6_gram153_checked

private theorem box27034_6_gram154_run : box27034_6_gram150_right.bind (run row27034Orientation.signs 0 0x0) = box27034_6_gram150_right :=
  run_from_zero row27034Orientation.signs 0 box27034_6_gram150_right

private def box27034_6_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram150_right 0 0 0 6 (43352836386111) false).map Grid.toRows)
private def box27034_6_gram154_left : Option (Grid 12) := box27034_6_gram154_leftRows.map Grid.ofRows
private theorem box27034_6_gram154_left_eq : splitChild? row27034Orientation.signs box27034_6_gram150_right 0 0 0 6 (43352836386111) false = box27034_6_gram154_left := by decide +kernel

private def box27034_6_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram150_right 0 0 0 6 (43352836386111) true).map Grid.toRows)
private def box27034_6_gram154_right : Option (Grid 12) := box27034_6_gram154_rightRows.map Grid.ofRows
private theorem box27034_6_gram154_right_eq : splitChild? row27034Orientation.signs box27034_6_gram150_right 0 0 0 6 (43352836386111) true = box27034_6_gram154_right := by decide +kernel

private def box27034_6_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram154_left.bind (run row27034Orientation.signs 15 0xb460b450541050b6504165b05460504365b05460504365b0546050b665b0))).map Grid.toRows)
private def box27034_6_gram155_run0 : Option (Grid 12) := box27034_6_gram155_run0Rows.map Grid.ofRows
private theorem box27034_6_gram155_run0_eq : (box27034_6_gram154_left.bind (run row27034Orientation.signs 15 0xb460b450541050b6504165b05460504365b05460504365b0546050b665b0)) = box27034_6_gram155_run0 := by decide +kernel

private theorem box27034_6_gram155_run : box27034_6_gram154_left.bind (run row27034Orientation.signs 15 0xb460b450541050b6504165b05460504365b05460504365b0546050b665b0) = box27034_6_gram155_run0 :=
  box27034_6_gram155_run0_eq

def box27034_6_gram155 : Tree 12 := .close 15 0xb460b450541050b6504165b05460504365b05460504365b0546050b665b0
private theorem box27034_6_gram155_checked : box27034_6_gram155.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram154_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram155_run (by decide +kernel)

private theorem box27034_6_gram156_run : box27034_6_gram154_right.bind (run row27034Orientation.signs 0 0x0) = box27034_6_gram154_right :=
  run_from_zero row27034Orientation.signs 0 box27034_6_gram154_right

private def box27034_6_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram154_right 0 0 4 6 (-136507749586644) false).map Grid.toRows)
private def box27034_6_gram156_left : Option (Grid 12) := box27034_6_gram156_leftRows.map Grid.ofRows
private theorem box27034_6_gram156_left_eq : splitChild? row27034Orientation.signs box27034_6_gram154_right 0 0 4 6 (-136507749586644) false = box27034_6_gram156_left := by decide +kernel

private def box27034_6_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram154_right 0 0 4 6 (-136507749586644) true).map Grid.toRows)
private def box27034_6_gram156_right : Option (Grid 12) := box27034_6_gram156_rightRows.map Grid.ofRows
private theorem box27034_6_gram156_right_eq : splitChild? row27034Orientation.signs box27034_6_gram154_right 0 0 4 6 (-136507749586644) true = box27034_6_gram156_right := by decide +kernel

private def box27034_6_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram156_left.bind (run row27034Orientation.signs 3 0x64b0b460b496))).map Grid.toRows)
private def box27034_6_gram157_run0 : Option (Grid 12) := box27034_6_gram157_run0Rows.map Grid.ofRows
private theorem box27034_6_gram157_run0_eq : (box27034_6_gram156_left.bind (run row27034Orientation.signs 3 0x64b0b460b496)) = box27034_6_gram157_run0 := by decide +kernel

private theorem box27034_6_gram157_run : box27034_6_gram156_left.bind (run row27034Orientation.signs 3 0x64b0b460b496) = box27034_6_gram157_run0 :=
  box27034_6_gram157_run0_eq

def box27034_6_gram157 : Tree 12 := .close 3 0x64b0b460b496
private theorem box27034_6_gram157_checked : box27034_6_gram157.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram156_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram157_run (by decide +kernel)

private def box27034_6_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram156_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_6_gram158_run0 : Option (Grid 12) := box27034_6_gram158_run0Rows.map Grid.ofRows
private theorem box27034_6_gram158_run0_eq : (box27034_6_gram156_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_6_gram158_run0 := by decide +kernel

private theorem box27034_6_gram158_run : box27034_6_gram156_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_6_gram158_run0 :=
  box27034_6_gram158_run0_eq

def box27034_6_gram158 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_6_gram158_checked : box27034_6_gram158.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram156_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram158_run (by decide +kernel)

def box27034_6_gram156 : Tree 12 := .split 0 0x0 4 6 (-136507749586644) box27034_6_gram157 box27034_6_gram158
private theorem box27034_6_gram156_checked : box27034_6_gram156.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram154_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram156_run box27034_6_gram156_left_eq box27034_6_gram156_right_eq box27034_6_gram157_checked box27034_6_gram158_checked

def box27034_6_gram154 : Tree 12 := .split 0 0x0 0 6 (43352836386111) box27034_6_gram155 box27034_6_gram156
private theorem box27034_6_gram154_checked : box27034_6_gram154.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram150_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram154_run box27034_6_gram154_left_eq box27034_6_gram154_right_eq box27034_6_gram155_checked box27034_6_gram156_checked

def box27034_6_gram150 : Tree 12 := .split 0 0x0 0 11 (88120842756980) box27034_6_gram151 box27034_6_gram154
private theorem box27034_6_gram150_checked : box27034_6_gram150.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram138_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram150_run box27034_6_gram150_left_eq box27034_6_gram150_right_eq box27034_6_gram151_checked box27034_6_gram154_checked

def box27034_6_gram138 : Tree 12 := .split 0 0x0 4 6 (-159796477886777) box27034_6_gram139 box27034_6_gram150
private theorem box27034_6_gram138_checked : box27034_6_gram138.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram137_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram138_run box27034_6_gram138_left_eq box27034_6_gram138_right_eq box27034_6_gram139_checked box27034_6_gram150_checked

private theorem box27034_6_gram159_run : box27034_6_gram137_right.bind (run row27034Orientation.signs 0 0x0) = box27034_6_gram137_right :=
  run_from_zero row27034Orientation.signs 0 box27034_6_gram137_right

private def box27034_6_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram137_right 0 0 4 6 (-159796477886777) false).map Grid.toRows)
private def box27034_6_gram159_left : Option (Grid 12) := box27034_6_gram159_leftRows.map Grid.ofRows
private theorem box27034_6_gram159_left_eq : splitChild? row27034Orientation.signs box27034_6_gram137_right 0 0 4 6 (-159796477886777) false = box27034_6_gram159_left := by decide +kernel

private def box27034_6_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram137_right 0 0 4 6 (-159796477886777) true).map Grid.toRows)
private def box27034_6_gram159_right : Option (Grid 12) := box27034_6_gram159_rightRows.map Grid.ofRows
private theorem box27034_6_gram159_right_eq : splitChild? row27034Orientation.signs box27034_6_gram137_right 0 0 4 6 (-159796477886777) true = box27034_6_gram159_right := by decide +kernel

private def box27034_6_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram159_left.bind (run row27034Orientation.signs 3 0xb49642966394))).map Grid.toRows)
private def box27034_6_gram160_run0 : Option (Grid 12) := box27034_6_gram160_run0Rows.map Grid.ofRows
private theorem box27034_6_gram160_run0_eq : (box27034_6_gram159_left.bind (run row27034Orientation.signs 3 0xb49642966394)) = box27034_6_gram160_run0 := by decide +kernel

private theorem box27034_6_gram160_run : box27034_6_gram159_left.bind (run row27034Orientation.signs 3 0xb49642966394) = box27034_6_gram160_run0 :=
  box27034_6_gram160_run0_eq

private def box27034_6_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram160_run0 0 0 0 11 (88120842756980) false).map Grid.toRows)
private def box27034_6_gram160_left : Option (Grid 12) := box27034_6_gram160_leftRows.map Grid.ofRows
private theorem box27034_6_gram160_left_eq : splitChild? row27034Orientation.signs box27034_6_gram160_run0 0 0 0 11 (88120842756980) false = box27034_6_gram160_left := by decide +kernel

private def box27034_6_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram160_run0 0 0 0 11 (88120842756980) true).map Grid.toRows)
private def box27034_6_gram160_right : Option (Grid 12) := box27034_6_gram160_rightRows.map Grid.ofRows
private theorem box27034_6_gram160_right_eq : splitChild? row27034Orientation.signs box27034_6_gram160_run0 0 0 0 11 (88120842756980) true = box27034_6_gram160_right := by decide +kernel

private def box27034_6_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram160_left.bind (run row27034Orientation.signs 2 0xb140b410))).map Grid.toRows)
private def box27034_6_gram161_run0 : Option (Grid 12) := box27034_6_gram161_run0Rows.map Grid.ofRows
private theorem box27034_6_gram161_run0_eq : (box27034_6_gram160_left.bind (run row27034Orientation.signs 2 0xb140b410)) = box27034_6_gram161_run0 := by decide +kernel

private theorem box27034_6_gram161_run : box27034_6_gram160_left.bind (run row27034Orientation.signs 2 0xb140b410) = box27034_6_gram161_run0 :=
  box27034_6_gram161_run0_eq

private def box27034_6_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram161_run0 0 0 0 6 (89930292986377) false).map Grid.toRows)
private def box27034_6_gram161_left : Option (Grid 12) := box27034_6_gram161_leftRows.map Grid.ofRows
private theorem box27034_6_gram161_left_eq : splitChild? row27034Orientation.signs box27034_6_gram161_run0 0 0 0 6 (89930292986377) false = box27034_6_gram161_left := by decide +kernel

private def box27034_6_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram161_run0 0 0 0 6 (89930292986377) true).map Grid.toRows)
private def box27034_6_gram161_right : Option (Grid 12) := box27034_6_gram161_rightRows.map Grid.ofRows
private theorem box27034_6_gram161_right_eq : splitChild? row27034Orientation.signs box27034_6_gram161_run0 0 0 0 6 (89930292986377) true = box27034_6_gram161_right := by decide +kernel

private def box27034_6_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram161_left.bind (run row27034Orientation.signs 3 0x904393646340))).map Grid.toRows)
private def box27034_6_gram162_run0 : Option (Grid 12) := box27034_6_gram162_run0Rows.map Grid.ofRows
private theorem box27034_6_gram162_run0_eq : (box27034_6_gram161_left.bind (run row27034Orientation.signs 3 0x904393646340)) = box27034_6_gram162_run0 := by decide +kernel

private theorem box27034_6_gram162_run : box27034_6_gram161_left.bind (run row27034Orientation.signs 3 0x904393646340) = box27034_6_gram162_run0 :=
  box27034_6_gram162_run0_eq

private def box27034_6_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram162_run0 0 0 4 6 (-183085206186910) false).map Grid.toRows)
private def box27034_6_gram162_left : Option (Grid 12) := box27034_6_gram162_leftRows.map Grid.ofRows
private theorem box27034_6_gram162_left_eq : splitChild? row27034Orientation.signs box27034_6_gram162_run0 0 0 4 6 (-183085206186910) false = box27034_6_gram162_left := by decide +kernel

private def box27034_6_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram162_run0 0 0 4 6 (-183085206186910) true).map Grid.toRows)
private def box27034_6_gram162_right : Option (Grid 12) := box27034_6_gram162_rightRows.map Grid.ofRows
private theorem box27034_6_gram162_right_eq : splitChild? row27034Orientation.signs box27034_6_gram162_run0 0 0 4 6 (-183085206186910) true = box27034_6_gram162_right := by decide +kernel

private def box27034_6_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram162_left.bind (run row27034Orientation.signs 5 0xb94090b6b496b964b460))).map Grid.toRows)
private def box27034_6_gram163_run0 : Option (Grid 12) := box27034_6_gram163_run0Rows.map Grid.ofRows
private theorem box27034_6_gram163_run0_eq : (box27034_6_gram162_left.bind (run row27034Orientation.signs 5 0xb94090b6b496b964b460)) = box27034_6_gram163_run0 := by decide +kernel

private theorem box27034_6_gram163_run : box27034_6_gram162_left.bind (run row27034Orientation.signs 5 0xb94090b6b496b964b460) = box27034_6_gram163_run0 :=
  box27034_6_gram163_run0_eq

def box27034_6_gram163 : Tree 12 := .close 5 0xb94090b6b496b964b460
private theorem box27034_6_gram163_checked : box27034_6_gram163.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram162_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram163_run (by decide +kernel)

private def box27034_6_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram162_right.bind (run row27034Orientation.signs 2 0xb064b460))).map Grid.toRows)
private def box27034_6_gram164_run0 : Option (Grid 12) := box27034_6_gram164_run0Rows.map Grid.ofRows
private theorem box27034_6_gram164_run0_eq : (box27034_6_gram162_right.bind (run row27034Orientation.signs 2 0xb064b460)) = box27034_6_gram164_run0 := by decide +kernel

private theorem box27034_6_gram164_run : box27034_6_gram162_right.bind (run row27034Orientation.signs 2 0xb064b460) = box27034_6_gram164_run0 :=
  box27034_6_gram164_run0_eq

def box27034_6_gram164 : Tree 12 := .close 2 0xb064b460
private theorem box27034_6_gram164_checked : box27034_6_gram164.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram162_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram164_run (by decide +kernel)

def box27034_6_gram162 : Tree 12 := .split 3 0x904393646340 4 6 (-183085206186910) box27034_6_gram163 box27034_6_gram164
private theorem box27034_6_gram162_checked : box27034_6_gram162.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram161_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram162_run box27034_6_gram162_left_eq box27034_6_gram162_right_eq box27034_6_gram163_checked box27034_6_gram164_checked

private def box27034_6_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram161_right.bind (run row27034Orientation.signs 5 0x4231321090b621b0b260))).map Grid.toRows)
private def box27034_6_gram165_run0 : Option (Grid 12) := box27034_6_gram165_run0Rows.map Grid.ofRows
private theorem box27034_6_gram165_run0_eq : (box27034_6_gram161_right.bind (run row27034Orientation.signs 5 0x4231321090b621b0b260)) = box27034_6_gram165_run0 := by decide +kernel

private theorem box27034_6_gram165_run : box27034_6_gram161_right.bind (run row27034Orientation.signs 5 0x4231321090b621b0b260) = box27034_6_gram165_run0 :=
  box27034_6_gram165_run0_eq

private def box27034_6_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram165_run0 0 0 4 6 (-183085206186910) false).map Grid.toRows)
private def box27034_6_gram165_left : Option (Grid 12) := box27034_6_gram165_leftRows.map Grid.ofRows
private theorem box27034_6_gram165_left_eq : splitChild? row27034Orientation.signs box27034_6_gram165_run0 0 0 4 6 (-183085206186910) false = box27034_6_gram165_left := by decide +kernel

private def box27034_6_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram165_run0 0 0 4 6 (-183085206186910) true).map Grid.toRows)
private def box27034_6_gram165_right : Option (Grid 12) := box27034_6_gram165_rightRows.map Grid.ofRows
private theorem box27034_6_gram165_right_eq : splitChild? row27034Orientation.signs box27034_6_gram165_run0 0 0 4 6 (-183085206186910) true = box27034_6_gram165_right := by decide +kernel

private def box27034_6_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram165_left.bind (run row27034Orientation.signs 12 0x429692b3b963b3103210936421b06340b140b49663944260))).map Grid.toRows)
private def box27034_6_gram166_run0 : Option (Grid 12) := box27034_6_gram166_run0Rows.map Grid.ofRows
private theorem box27034_6_gram166_run0_eq : (box27034_6_gram165_left.bind (run row27034Orientation.signs 12 0x429692b3b963b3103210936421b06340b140b49663944260)) = box27034_6_gram166_run0 := by decide +kernel

private theorem box27034_6_gram166_run : box27034_6_gram165_left.bind (run row27034Orientation.signs 12 0x429692b3b963b3103210936421b06340b140b49663944260) = box27034_6_gram166_run0 :=
  box27034_6_gram166_run0_eq

def box27034_6_gram166 : Tree 12 := .close 12 0x429692b3b963b3103210936421b06340b140b49663944260
private theorem box27034_6_gram166_checked : box27034_6_gram166.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram165_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram166_run (by decide +kernel)

private def box27034_6_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram165_right.bind (run row27034Orientation.signs 3 0xb094b964b460))).map Grid.toRows)
private def box27034_6_gram167_run0 : Option (Grid 12) := box27034_6_gram167_run0Rows.map Grid.ofRows
private theorem box27034_6_gram167_run0_eq : (box27034_6_gram165_right.bind (run row27034Orientation.signs 3 0xb094b964b460)) = box27034_6_gram167_run0 := by decide +kernel

private theorem box27034_6_gram167_run : box27034_6_gram165_right.bind (run row27034Orientation.signs 3 0xb094b964b460) = box27034_6_gram167_run0 :=
  box27034_6_gram167_run0_eq

def box27034_6_gram167 : Tree 12 := .close 3 0xb094b964b460
private theorem box27034_6_gram167_checked : box27034_6_gram167.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram165_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram167_run (by decide +kernel)

def box27034_6_gram165 : Tree 12 := .split 5 0x4231321090b621b0b260 4 6 (-183085206186910) box27034_6_gram166 box27034_6_gram167
private theorem box27034_6_gram165_checked : box27034_6_gram165.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram161_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram165_run box27034_6_gram165_left_eq box27034_6_gram165_right_eq box27034_6_gram166_checked box27034_6_gram167_checked

def box27034_6_gram161 : Tree 12 := .split 2 0xb140b410 0 6 (89930292986377) box27034_6_gram162 box27034_6_gram165
private theorem box27034_6_gram161_checked : box27034_6_gram161.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram160_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram161_run box27034_6_gram161_left_eq box27034_6_gram161_right_eq box27034_6_gram162_checked box27034_6_gram165_checked

private def box27034_6_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram160_right.bind (run row27034Orientation.signs 3 0xb140b410b310))).map Grid.toRows)
private def box27034_6_gram168_run0 : Option (Grid 12) := box27034_6_gram168_run0Rows.map Grid.ofRows
private theorem box27034_6_gram168_run0_eq : (box27034_6_gram160_right.bind (run row27034Orientation.signs 3 0xb140b410b310)) = box27034_6_gram168_run0 := by decide +kernel

private theorem box27034_6_gram168_run : box27034_6_gram160_right.bind (run row27034Orientation.signs 3 0xb140b410b310) = box27034_6_gram168_run0 :=
  box27034_6_gram168_run0_eq

private def box27034_6_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram168_run0 0 0 0 6 (89930292986377) false).map Grid.toRows)
private def box27034_6_gram168_left : Option (Grid 12) := box27034_6_gram168_leftRows.map Grid.ofRows
private theorem box27034_6_gram168_left_eq : splitChild? row27034Orientation.signs box27034_6_gram168_run0 0 0 0 6 (89930292986377) false = box27034_6_gram168_left := by decide +kernel

private def box27034_6_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram168_run0 0 0 0 6 (89930292986377) true).map Grid.toRows)
private def box27034_6_gram168_right : Option (Grid 12) := box27034_6_gram168_rightRows.map Grid.ofRows
private theorem box27034_6_gram168_right_eq : splitChild? row27034Orientation.signs box27034_6_gram168_run0 0 0 0 6 (89930292986377) true = box27034_6_gram168_right := by decide +kernel

private theorem box27034_6_gram169_run : box27034_6_gram168_left.bind (run row27034Orientation.signs 0 0x0) = box27034_6_gram168_left :=
  run_from_zero row27034Orientation.signs 0 box27034_6_gram168_left

private def box27034_6_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram168_left 0 0 4 6 (-183085206186910) false).map Grid.toRows)
private def box27034_6_gram169_left : Option (Grid 12) := box27034_6_gram169_leftRows.map Grid.ofRows
private theorem box27034_6_gram169_left_eq : splitChild? row27034Orientation.signs box27034_6_gram168_left 0 0 4 6 (-183085206186910) false = box27034_6_gram169_left := by decide +kernel

private def box27034_6_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram168_left 0 0 4 6 (-183085206186910) true).map Grid.toRows)
private def box27034_6_gram169_right : Option (Grid 12) := box27034_6_gram169_rightRows.map Grid.ofRows
private theorem box27034_6_gram169_right_eq : splitChild? row27034Orientation.signs box27034_6_gram168_left 0 0 4 6 (-183085206186910) true = box27034_6_gram169_right := by decide +kernel

private def box27034_6_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram169_left.bind (run row27034Orientation.signs 9 0x9064904390b6b9649364b4636340b4966394))).map Grid.toRows)
private def box27034_6_gram170_run0 : Option (Grid 12) := box27034_6_gram170_run0Rows.map Grid.ofRows
private theorem box27034_6_gram170_run0_eq : (box27034_6_gram169_left.bind (run row27034Orientation.signs 9 0x9064904390b6b9649364b4636340b4966394)) = box27034_6_gram170_run0 := by decide +kernel

private theorem box27034_6_gram170_run : box27034_6_gram169_left.bind (run row27034Orientation.signs 9 0x9064904390b6b9649364b4636340b4966394) = box27034_6_gram170_run0 :=
  box27034_6_gram170_run0_eq

def box27034_6_gram170 : Tree 12 := .close 9 0x9064904390b6b9649364b4636340b4966394
private theorem box27034_6_gram170_checked : box27034_6_gram170.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram169_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram170_run (by decide +kernel)

private def box27034_6_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram169_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_6_gram171_run0 : Option (Grid 12) := box27034_6_gram171_run0Rows.map Grid.ofRows
private theorem box27034_6_gram171_run0_eq : (box27034_6_gram169_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_6_gram171_run0 := by decide +kernel

private theorem box27034_6_gram171_run : box27034_6_gram169_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_6_gram171_run0 :=
  box27034_6_gram171_run0_eq

def box27034_6_gram171 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_6_gram171_checked : box27034_6_gram171.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram169_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram171_run (by decide +kernel)

def box27034_6_gram169 : Tree 12 := .split 0 0x0 4 6 (-183085206186910) box27034_6_gram170 box27034_6_gram171
private theorem box27034_6_gram169_checked : box27034_6_gram169.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram168_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram169_run box27034_6_gram169_left_eq box27034_6_gram169_right_eq box27034_6_gram170_checked box27034_6_gram171_checked

private def box27034_6_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram168_right.bind (run row27034Orientation.signs 4 0x4231321021b0b260))).map Grid.toRows)
private def box27034_6_gram172_run0 : Option (Grid 12) := box27034_6_gram172_run0Rows.map Grid.ofRows
private theorem box27034_6_gram172_run0_eq : (box27034_6_gram168_right.bind (run row27034Orientation.signs 4 0x4231321021b0b260)) = box27034_6_gram172_run0 := by decide +kernel

private theorem box27034_6_gram172_run : box27034_6_gram168_right.bind (run row27034Orientation.signs 4 0x4231321021b0b260) = box27034_6_gram172_run0 :=
  box27034_6_gram172_run0_eq

private def box27034_6_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram172_run0 0 0 4 6 (-183085206186910) false).map Grid.toRows)
private def box27034_6_gram172_left : Option (Grid 12) := box27034_6_gram172_leftRows.map Grid.ofRows
private theorem box27034_6_gram172_left_eq : splitChild? row27034Orientation.signs box27034_6_gram172_run0 0 0 4 6 (-183085206186910) false = box27034_6_gram172_left := by decide +kernel

private def box27034_6_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram172_run0 0 0 4 6 (-183085206186910) true).map Grid.toRows)
private def box27034_6_gram172_right : Option (Grid 12) := box27034_6_gram172_rightRows.map Grid.ofRows
private theorem box27034_6_gram172_right_eq : splitChild? row27034Orientation.signs box27034_6_gram172_run0 0 0 4 6 (-183085206186910) true = box27034_6_gram172_right := by decide +kernel

private def box27034_6_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram172_left.bind (run row27034Orientation.signs 10 0x429692b3b963b31093646340b140b49663944260))).map Grid.toRows)
private def box27034_6_gram173_run0 : Option (Grid 12) := box27034_6_gram173_run0Rows.map Grid.ofRows
private theorem box27034_6_gram173_run0_eq : (box27034_6_gram172_left.bind (run row27034Orientation.signs 10 0x429692b3b963b31093646340b140b49663944260)) = box27034_6_gram173_run0 := by decide +kernel

private theorem box27034_6_gram173_run : box27034_6_gram172_left.bind (run row27034Orientation.signs 10 0x429692b3b963b31093646340b140b49663944260) = box27034_6_gram173_run0 :=
  box27034_6_gram173_run0_eq

def box27034_6_gram173 : Tree 12 := .close 10 0x429692b3b963b31093646340b140b49663944260
private theorem box27034_6_gram173_checked : box27034_6_gram173.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram172_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram173_run (by decide +kernel)

private def box27034_6_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram172_right.bind (run row27034Orientation.signs 9 0x9064904364b0b46090b6b9649364b4636340))).map Grid.toRows)
private def box27034_6_gram174_run0 : Option (Grid 12) := box27034_6_gram174_run0Rows.map Grid.ofRows
private theorem box27034_6_gram174_run0_eq : (box27034_6_gram172_right.bind (run row27034Orientation.signs 9 0x9064904364b0b46090b6b9649364b4636340)) = box27034_6_gram174_run0 := by decide +kernel

private theorem box27034_6_gram174_run : box27034_6_gram172_right.bind (run row27034Orientation.signs 9 0x9064904364b0b46090b6b9649364b4636340) = box27034_6_gram174_run0 :=
  box27034_6_gram174_run0_eq

def box27034_6_gram174 : Tree 12 := .close 9 0x9064904364b0b46090b6b9649364b4636340
private theorem box27034_6_gram174_checked : box27034_6_gram174.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram172_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram174_run (by decide +kernel)

def box27034_6_gram172 : Tree 12 := .split 4 0x4231321021b0b260 4 6 (-183085206186910) box27034_6_gram173 box27034_6_gram174
private theorem box27034_6_gram172_checked : box27034_6_gram172.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram168_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram172_run box27034_6_gram172_left_eq box27034_6_gram172_right_eq box27034_6_gram173_checked box27034_6_gram174_checked

def box27034_6_gram168 : Tree 12 := .split 3 0xb140b410b310 0 6 (89930292986377) box27034_6_gram169 box27034_6_gram172
private theorem box27034_6_gram168_checked : box27034_6_gram168.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram160_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram168_run box27034_6_gram168_left_eq box27034_6_gram168_right_eq box27034_6_gram169_checked box27034_6_gram172_checked

def box27034_6_gram160 : Tree 12 := .split 3 0xb49642966394 0 11 (88120842756980) box27034_6_gram161 box27034_6_gram168
private theorem box27034_6_gram160_checked : box27034_6_gram160.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram159_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram160_run box27034_6_gram160_left_eq box27034_6_gram160_right_eq box27034_6_gram161_checked box27034_6_gram168_checked

private theorem box27034_6_gram175_run : box27034_6_gram159_right.bind (run row27034Orientation.signs 0 0x0) = box27034_6_gram159_right :=
  run_from_zero row27034Orientation.signs 0 box27034_6_gram159_right

private def box27034_6_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram159_right 0 0 0 11 (88120842756980) false).map Grid.toRows)
private def box27034_6_gram175_left : Option (Grid 12) := box27034_6_gram175_leftRows.map Grid.ofRows
private theorem box27034_6_gram175_left_eq : splitChild? row27034Orientation.signs box27034_6_gram159_right 0 0 0 11 (88120842756980) false = box27034_6_gram175_left := by decide +kernel

private def box27034_6_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram159_right 0 0 0 11 (88120842756980) true).map Grid.toRows)
private def box27034_6_gram175_right : Option (Grid 12) := box27034_6_gram175_rightRows.map Grid.ofRows
private theorem box27034_6_gram175_right_eq : splitChild? row27034Orientation.signs box27034_6_gram159_right 0 0 0 11 (88120842756980) true = box27034_6_gram175_right := by decide +kernel

private def box27034_6_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram175_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_6_gram176_run0 : Option (Grid 12) := box27034_6_gram176_run0Rows.map Grid.ofRows
private theorem box27034_6_gram176_run0_eq : (box27034_6_gram175_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_6_gram176_run0 := by decide +kernel

private theorem box27034_6_gram176_run : box27034_6_gram175_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_6_gram176_run0 :=
  box27034_6_gram176_run0_eq

private def box27034_6_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram176_run0 0 0 0 6 (89930292986377) false).map Grid.toRows)
private def box27034_6_gram176_left : Option (Grid 12) := box27034_6_gram176_leftRows.map Grid.ofRows
private theorem box27034_6_gram176_left_eq : splitChild? row27034Orientation.signs box27034_6_gram176_run0 0 0 0 6 (89930292986377) false = box27034_6_gram176_left := by decide +kernel

private def box27034_6_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram176_run0 0 0 0 6 (89930292986377) true).map Grid.toRows)
private def box27034_6_gram176_right : Option (Grid 12) := box27034_6_gram176_rightRows.map Grid.ofRows
private theorem box27034_6_gram176_right_eq : splitChild? row27034Orientation.signs box27034_6_gram176_run0 0 0 0 6 (89930292986377) true = box27034_6_gram176_right := by decide +kernel

private def box27034_6_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram176_left.bind (run row27034Orientation.signs 6 0xb64064b9b496b96464b0b460))).map Grid.toRows)
private def box27034_6_gram177_run0 : Option (Grid 12) := box27034_6_gram177_run0Rows.map Grid.ofRows
private theorem box27034_6_gram177_run0_eq : (box27034_6_gram176_left.bind (run row27034Orientation.signs 6 0xb64064b9b496b96464b0b460)) = box27034_6_gram177_run0 := by decide +kernel

private theorem box27034_6_gram177_run : box27034_6_gram176_left.bind (run row27034Orientation.signs 6 0xb64064b9b496b96464b0b460) = box27034_6_gram177_run0 :=
  box27034_6_gram177_run0_eq

def box27034_6_gram177 : Tree 12 := .close 6 0xb64064b9b496b96464b0b460
private theorem box27034_6_gram177_checked : box27034_6_gram177.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram176_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram177_run (by decide +kernel)

private def box27034_6_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram176_right.bind (run row27034Orientation.signs 16 0xb294b964926492b342b032b0b460b34064b9b496b964936464b0b460b2606340))).map Grid.toRows)
private def box27034_6_gram178_run0 : Option (Grid 12) := box27034_6_gram178_run0Rows.map Grid.ofRows
private theorem box27034_6_gram178_run0_eq : (box27034_6_gram176_right.bind (run row27034Orientation.signs 16 0xb294b964926492b342b032b0b460b34064b9b496b964936464b0b460b2606340)) = box27034_6_gram178_run0 := by decide +kernel

private theorem box27034_6_gram178_run : box27034_6_gram176_right.bind (run row27034Orientation.signs 16 0xb294b964926492b342b032b0b460b34064b9b496b964936464b0b460b2606340) = box27034_6_gram178_run0 :=
  box27034_6_gram178_run0_eq

def box27034_6_gram178 : Tree 12 := .close 16 0xb294b964926492b342b032b0b460b34064b9b496b964936464b0b460b2606340
private theorem box27034_6_gram178_checked : box27034_6_gram178.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram176_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram178_run (by decide +kernel)

def box27034_6_gram176 : Tree 12 := .split 1 0xb410 0 6 (89930292986377) box27034_6_gram177 box27034_6_gram178
private theorem box27034_6_gram176_checked : box27034_6_gram176.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram175_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram176_run box27034_6_gram176_left_eq box27034_6_gram176_right_eq box27034_6_gram177_checked box27034_6_gram178_checked

private def box27034_6_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram175_right.bind (run row27034Orientation.signs 3 0xb130b410b310))).map Grid.toRows)
private def box27034_6_gram179_run0 : Option (Grid 12) := box27034_6_gram179_run0Rows.map Grid.ofRows
private theorem box27034_6_gram179_run0_eq : (box27034_6_gram175_right.bind (run row27034Orientation.signs 3 0xb130b410b310)) = box27034_6_gram179_run0 := by decide +kernel

private theorem box27034_6_gram179_run : box27034_6_gram175_right.bind (run row27034Orientation.signs 3 0xb130b410b310) = box27034_6_gram179_run0 :=
  box27034_6_gram179_run0_eq

private def box27034_6_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram179_run0 0 0 0 6 (89930292986377) false).map Grid.toRows)
private def box27034_6_gram179_left : Option (Grid 12) := box27034_6_gram179_leftRows.map Grid.ofRows
private theorem box27034_6_gram179_left_eq : splitChild? row27034Orientation.signs box27034_6_gram179_run0 0 0 0 6 (89930292986377) false = box27034_6_gram179_left := by decide +kernel

private def box27034_6_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram179_run0 0 0 0 6 (89930292986377) true).map Grid.toRows)
private def box27034_6_gram179_right : Option (Grid 12) := box27034_6_gram179_rightRows.map Grid.ofRows
private theorem box27034_6_gram179_right_eq : splitChild? row27034Orientation.signs box27034_6_gram179_run0 0 0 0 6 (89930292986377) true = box27034_6_gram179_right := by decide +kernel

private def box27034_6_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram179_left.bind (run row27034Orientation.signs 5 0x42b0423121b0b2604260))).map Grid.toRows)
private def box27034_6_gram180_run0 : Option (Grid 12) := box27034_6_gram180_run0Rows.map Grid.ofRows
private theorem box27034_6_gram180_run0_eq : (box27034_6_gram179_left.bind (run row27034Orientation.signs 5 0x42b0423121b0b2604260)) = box27034_6_gram180_run0 := by decide +kernel

private theorem box27034_6_gram180_run : box27034_6_gram179_left.bind (run row27034Orientation.signs 5 0x42b0423121b0b2604260) = box27034_6_gram180_run0 :=
  box27034_6_gram180_run0_eq

private def box27034_6_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram180_run0 0 0 4 6 (-136507749586644) false).map Grid.toRows)
private def box27034_6_gram180_left : Option (Grid 12) := box27034_6_gram180_leftRows.map Grid.ofRows
private theorem box27034_6_gram180_left_eq : splitChild? row27034Orientation.signs box27034_6_gram180_run0 0 0 4 6 (-136507749586644) false = box27034_6_gram180_left := by decide +kernel

private def box27034_6_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram180_run0 0 0 4 6 (-136507749586644) true).map Grid.toRows)
private def box27034_6_gram180_right : Option (Grid 12) := box27034_6_gram180_rightRows.map Grid.ofRows
private theorem box27034_6_gram180_right_eq : splitChild? row27034Orientation.signs box27034_6_gram180_run0 0 0 4 6 (-136507749586644) true = box27034_6_gram180_right := by decide +kernel

private def box27034_6_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram180_left.bind (run row27034Orientation.signs 5 0xb460642042b6b4964260))).map Grid.toRows)
private def box27034_6_gram181_run0 : Option (Grid 12) := box27034_6_gram181_run0Rows.map Grid.ofRows
private theorem box27034_6_gram181_run0_eq : (box27034_6_gram180_left.bind (run row27034Orientation.signs 5 0xb460642042b6b4964260)) = box27034_6_gram181_run0 := by decide +kernel

private theorem box27034_6_gram181_run : box27034_6_gram180_left.bind (run row27034Orientation.signs 5 0xb460642042b6b4964260) = box27034_6_gram181_run0 :=
  box27034_6_gram181_run0_eq

def box27034_6_gram181 : Tree 12 := .close 5 0xb460642042b6b4964260
private theorem box27034_6_gram181_checked : box27034_6_gram181.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram180_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram181_run (by decide +kernel)

private def box27034_6_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram180_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_6_gram182_run0 : Option (Grid 12) := box27034_6_gram182_run0Rows.map Grid.ofRows
private theorem box27034_6_gram182_run0_eq : (box27034_6_gram180_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_6_gram182_run0 := by decide +kernel

private theorem box27034_6_gram182_run : box27034_6_gram180_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_6_gram182_run0 :=
  box27034_6_gram182_run0_eq

def box27034_6_gram182 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_6_gram182_checked : box27034_6_gram182.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram180_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram182_run (by decide +kernel)

def box27034_6_gram180 : Tree 12 := .split 5 0x42b0423121b0b2604260 4 6 (-136507749586644) box27034_6_gram181 box27034_6_gram182
private theorem box27034_6_gram180_checked : box27034_6_gram180.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram179_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram180_run box27034_6_gram180_left_eq box27034_6_gram180_right_eq box27034_6_gram181_checked box27034_6_gram182_checked

private def box27034_6_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram179_right.bind (run row27034Orientation.signs 3 0x631061406120))).map Grid.toRows)
private def box27034_6_gram183_run0 : Option (Grid 12) := box27034_6_gram183_run0Rows.map Grid.ofRows
private theorem box27034_6_gram183_run0_eq : (box27034_6_gram179_right.bind (run row27034Orientation.signs 3 0x631061406120)) = box27034_6_gram183_run0 := by decide +kernel

private theorem box27034_6_gram183_run : box27034_6_gram179_right.bind (run row27034Orientation.signs 3 0x631061406120) = box27034_6_gram183_run0 :=
  box27034_6_gram183_run0_eq

private def box27034_6_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram183_run0 0 0 4 6 (-136507749586644) false).map Grid.toRows)
private def box27034_6_gram183_left : Option (Grid 12) := box27034_6_gram183_leftRows.map Grid.ofRows
private theorem box27034_6_gram183_left_eq : splitChild? row27034Orientation.signs box27034_6_gram183_run0 0 0 4 6 (-136507749586644) false = box27034_6_gram183_left := by decide +kernel

private def box27034_6_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram183_run0 0 0 4 6 (-136507749586644) true).map Grid.toRows)
private def box27034_6_gram183_right : Option (Grid 12) := box27034_6_gram183_rightRows.map Grid.ofRows
private theorem box27034_6_gram183_right_eq : splitChild? row27034Orientation.signs box27034_6_gram183_run0 0 0 4 6 (-136507749586644) true = box27034_6_gram183_right := by decide +kernel

private def box27034_6_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram183_left.bind (run row27034Orientation.signs 5 0xb064b4636340b4966394))).map Grid.toRows)
private def box27034_6_gram184_run0 : Option (Grid 12) := box27034_6_gram184_run0Rows.map Grid.ofRows
private theorem box27034_6_gram184_run0_eq : (box27034_6_gram183_left.bind (run row27034Orientation.signs 5 0xb064b4636340b4966394)) = box27034_6_gram184_run0 := by decide +kernel

private theorem box27034_6_gram184_run : box27034_6_gram183_left.bind (run row27034Orientation.signs 5 0xb064b4636340b4966394) = box27034_6_gram184_run0 :=
  box27034_6_gram184_run0_eq

def box27034_6_gram184 : Tree 12 := .close 5 0xb064b4636340b4966394
private theorem box27034_6_gram184_checked : box27034_6_gram184.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram183_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram184_run (by decide +kernel)

private def box27034_6_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram183_right.bind (run row27034Orientation.signs 3 0xb064b4636340))).map Grid.toRows)
private def box27034_6_gram185_run0 : Option (Grid 12) := box27034_6_gram185_run0Rows.map Grid.ofRows
private theorem box27034_6_gram185_run0_eq : (box27034_6_gram183_right.bind (run row27034Orientation.signs 3 0xb064b4636340)) = box27034_6_gram185_run0 := by decide +kernel

private theorem box27034_6_gram185_run : box27034_6_gram183_right.bind (run row27034Orientation.signs 3 0xb064b4636340) = box27034_6_gram185_run0 :=
  box27034_6_gram185_run0_eq

def box27034_6_gram185 : Tree 12 := .close 3 0xb064b4636340
private theorem box27034_6_gram185_checked : box27034_6_gram185.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram183_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram185_run (by decide +kernel)

def box27034_6_gram183 : Tree 12 := .split 3 0x631061406120 4 6 (-136507749586644) box27034_6_gram184 box27034_6_gram185
private theorem box27034_6_gram183_checked : box27034_6_gram183.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram179_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram183_run box27034_6_gram183_left_eq box27034_6_gram183_right_eq box27034_6_gram184_checked box27034_6_gram185_checked

def box27034_6_gram179 : Tree 12 := .split 3 0xb130b410b310 0 6 (89930292986377) box27034_6_gram180 box27034_6_gram183
private theorem box27034_6_gram179_checked : box27034_6_gram179.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram175_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram179_run box27034_6_gram179_left_eq box27034_6_gram179_right_eq box27034_6_gram180_checked box27034_6_gram183_checked

def box27034_6_gram175 : Tree 12 := .split 0 0x0 0 11 (88120842756980) box27034_6_gram176 box27034_6_gram179
private theorem box27034_6_gram175_checked : box27034_6_gram175.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram159_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram175_run box27034_6_gram175_left_eq box27034_6_gram175_right_eq box27034_6_gram176_checked box27034_6_gram179_checked

def box27034_6_gram159 : Tree 12 := .split 0 0x0 4 6 (-159796477886777) box27034_6_gram160 box27034_6_gram175
private theorem box27034_6_gram159_checked : box27034_6_gram159.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram137_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram159_run box27034_6_gram159_left_eq box27034_6_gram159_right_eq box27034_6_gram160_checked box27034_6_gram175_checked

def box27034_6_gram137 : Tree 12 := .split 0 0x0 0 6 (66641564686244) box27034_6_gram138 box27034_6_gram159
private theorem box27034_6_gram137_checked : box27034_6_gram137.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram117_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram137_run box27034_6_gram137_left_eq box27034_6_gram137_right_eq box27034_6_gram138_checked box27034_6_gram159_checked

def box27034_6_gram117 : Tree 12 := .split 1 0xb496 0 11 (64470224410968) box27034_6_gram118 box27034_6_gram137
private theorem box27034_6_gram117_checked : box27034_6_gram117.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram116_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram117_run box27034_6_gram117_left_eq box27034_6_gram117_right_eq box27034_6_gram118_checked box27034_6_gram137_checked

private def box27034_6_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram116_right.bind (run row27034Orientation.signs 1 0x6140))).map Grid.toRows)
private def box27034_6_gram186_run0 : Option (Grid 12) := box27034_6_gram186_run0Rows.map Grid.ofRows
private theorem box27034_6_gram186_run0_eq : (box27034_6_gram116_right.bind (run row27034Orientation.signs 1 0x6140)) = box27034_6_gram186_run0 := by decide +kernel

private theorem box27034_6_gram186_run : box27034_6_gram116_right.bind (run row27034Orientation.signs 1 0x6140) = box27034_6_gram186_run0 :=
  box27034_6_gram186_run0_eq

private def box27034_6_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram186_run0 0 0 0 11 (64470224410968) false).map Grid.toRows)
private def box27034_6_gram186_left : Option (Grid 12) := box27034_6_gram186_leftRows.map Grid.ofRows
private theorem box27034_6_gram186_left_eq : splitChild? row27034Orientation.signs box27034_6_gram186_run0 0 0 0 11 (64470224410968) false = box27034_6_gram186_left := by decide +kernel

private def box27034_6_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram186_run0 0 0 0 11 (64470224410968) true).map Grid.toRows)
private def box27034_6_gram186_right : Option (Grid 12) := box27034_6_gram186_rightRows.map Grid.ofRows
private theorem box27034_6_gram186_right_eq : splitChild? row27034Orientation.signs box27034_6_gram186_run0 0 0 0 11 (64470224410968) true = box27034_6_gram186_right := by decide +kernel

private def box27034_6_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram186_left.bind (run row27034Orientation.signs 3 0xb430b410b310))).map Grid.toRows)
private def box27034_6_gram187_run0 : Option (Grid 12) := box27034_6_gram187_run0Rows.map Grid.ofRows
private theorem box27034_6_gram187_run0_eq : (box27034_6_gram186_left.bind (run row27034Orientation.signs 3 0xb430b410b310)) = box27034_6_gram187_run0 := by decide +kernel

private theorem box27034_6_gram187_run : box27034_6_gram186_left.bind (run row27034Orientation.signs 3 0xb430b410b310) = box27034_6_gram187_run0 :=
  box27034_6_gram187_run0_eq

private def box27034_6_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram187_run0 0 0 4 6 (-66641564686245) false).map Grid.toRows)
private def box27034_6_gram187_left : Option (Grid 12) := box27034_6_gram187_leftRows.map Grid.ofRows
private theorem box27034_6_gram187_left_eq : splitChild? row27034Orientation.signs box27034_6_gram187_run0 0 0 4 6 (-66641564686245) false = box27034_6_gram187_left := by decide +kernel

private def box27034_6_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram187_run0 0 0 4 6 (-66641564686245) true).map Grid.toRows)
private def box27034_6_gram187_right : Option (Grid 12) := box27034_6_gram187_rightRows.map Grid.ofRows
private theorem box27034_6_gram187_right_eq : splitChild? row27034Orientation.signs box27034_6_gram187_run0 0 0 4 6 (-66641564686245) true = box27034_6_gram187_right := by decide +kernel

private def box27034_6_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram187_left.bind (run row27034Orientation.signs 1 0xb496))).map Grid.toRows)
private def box27034_6_gram188_run0 : Option (Grid 12) := box27034_6_gram188_run0Rows.map Grid.ofRows
private theorem box27034_6_gram188_run0_eq : (box27034_6_gram187_left.bind (run row27034Orientation.signs 1 0xb496)) = box27034_6_gram188_run0 := by decide +kernel

private theorem box27034_6_gram188_run : box27034_6_gram187_left.bind (run row27034Orientation.signs 1 0xb496) = box27034_6_gram188_run0 :=
  box27034_6_gram188_run0_eq

private def box27034_6_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram188_run0 0 0 0 6 (66641564686244) false).map Grid.toRows)
private def box27034_6_gram188_left : Option (Grid 12) := box27034_6_gram188_leftRows.map Grid.ofRows
private theorem box27034_6_gram188_left_eq : splitChild? row27034Orientation.signs box27034_6_gram188_run0 0 0 0 6 (66641564686244) false = box27034_6_gram188_left := by decide +kernel

private def box27034_6_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram188_run0 0 0 0 6 (66641564686244) true).map Grid.toRows)
private def box27034_6_gram188_right : Option (Grid 12) := box27034_6_gram188_rightRows.map Grid.ofRows
private theorem box27034_6_gram188_right_eq : splitChild? row27034Orientation.signs box27034_6_gram188_run0 0 0 0 6 (66641564686244) true = box27034_6_gram188_right := by decide +kernel

private def box27034_6_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram188_left.bind (run row27034Orientation.signs 6 0xb054504154b050b1b140b460))).map Grid.toRows)
private def box27034_6_gram189_run0 : Option (Grid 12) := box27034_6_gram189_run0Rows.map Grid.ofRows
private theorem box27034_6_gram189_run0_eq : (box27034_6_gram188_left.bind (run row27034Orientation.signs 6 0xb054504154b050b1b140b460)) = box27034_6_gram189_run0 := by decide +kernel

private theorem box27034_6_gram189_run : box27034_6_gram188_left.bind (run row27034Orientation.signs 6 0xb054504154b050b1b140b460) = box27034_6_gram189_run0 :=
  box27034_6_gram189_run0_eq

def box27034_6_gram189 : Tree 12 := .close 6 0xb054504154b050b1b140b460
private theorem box27034_6_gram189_checked : box27034_6_gram189.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram188_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram189_run (by decide +kernel)

private def box27034_6_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram188_right.bind (run row27034Orientation.signs 2 0x93646340))).map Grid.toRows)
private def box27034_6_gram190_run0 : Option (Grid 12) := box27034_6_gram190_run0Rows.map Grid.ofRows
private theorem box27034_6_gram190_run0_eq : (box27034_6_gram188_right.bind (run row27034Orientation.signs 2 0x93646340)) = box27034_6_gram190_run0 := by decide +kernel

private theorem box27034_6_gram190_run : box27034_6_gram188_right.bind (run row27034Orientation.signs 2 0x93646340) = box27034_6_gram190_run0 :=
  box27034_6_gram190_run0_eq

private def box27034_6_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram190_run0 0 0 0 11 (40819606064955) false).map Grid.toRows)
private def box27034_6_gram190_left : Option (Grid 12) := box27034_6_gram190_leftRows.map Grid.ofRows
private theorem box27034_6_gram190_left_eq : splitChild? row27034Orientation.signs box27034_6_gram190_run0 0 0 0 11 (40819606064955) false = box27034_6_gram190_left := by decide +kernel

private def box27034_6_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram190_run0 0 0 0 11 (40819606064955) true).map Grid.toRows)
private def box27034_6_gram190_right : Option (Grid 12) := box27034_6_gram190_rightRows.map Grid.ofRows
private theorem box27034_6_gram190_right_eq : splitChild? row27034Orientation.signs box27034_6_gram190_run0 0 0 0 11 (40819606064955) true = box27034_6_gram190_right := by decide +kernel

private def box27034_6_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram190_left.bind (run row27034Orientation.signs 27 0x605465b3634260425341504165b064b054b042b0b460b450324064205410429692b350b132b0b340b140b96442b0b460b260b130b410))).map Grid.toRows)
private def box27034_6_gram191_run0 : Option (Grid 12) := box27034_6_gram191_run0Rows.map Grid.ofRows
private theorem box27034_6_gram191_run0_eq : (box27034_6_gram190_left.bind (run row27034Orientation.signs 27 0x605465b3634260425341504165b064b054b042b0b460b450324064205410429692b350b132b0b340b140b96442b0b460b260b130b410)) = box27034_6_gram191_run0 := by decide +kernel

private theorem box27034_6_gram191_run : box27034_6_gram190_left.bind (run row27034Orientation.signs 27 0x605465b3634260425341504165b064b054b042b0b460b450324064205410429692b350b132b0b340b140b96442b0b460b260b130b410) = box27034_6_gram191_run0 :=
  box27034_6_gram191_run0_eq

def box27034_6_gram191 : Tree 12 := .close 27 0x605465b3634260425341504165b064b054b042b0b460b450324064205410429692b350b132b0b340b140b96442b0b460b260b130b410
private theorem box27034_6_gram191_checked : box27034_6_gram191.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram190_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram191_run (by decide +kernel)

private def box27034_6_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram190_right.bind (run row27034Orientation.signs 10 0x6420429692b332b0b340b96442b0b460b260b410))).map Grid.toRows)
private def box27034_6_gram192_run0 : Option (Grid 12) := box27034_6_gram192_run0Rows.map Grid.ofRows
private theorem box27034_6_gram192_run0_eq : (box27034_6_gram190_right.bind (run row27034Orientation.signs 10 0x6420429692b332b0b340b96442b0b460b260b410)) = box27034_6_gram192_run0 := by decide +kernel

private theorem box27034_6_gram192_run : box27034_6_gram190_right.bind (run row27034Orientation.signs 10 0x6420429692b332b0b340b96442b0b460b260b410) = box27034_6_gram192_run0 :=
  box27034_6_gram192_run0_eq

def box27034_6_gram192 : Tree 12 := .close 10 0x6420429692b332b0b340b96442b0b460b260b410
private theorem box27034_6_gram192_checked : box27034_6_gram192.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram190_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram192_run (by decide +kernel)

def box27034_6_gram190 : Tree 12 := .split 2 0x93646340 0 11 (40819606064955) box27034_6_gram191 box27034_6_gram192
private theorem box27034_6_gram190_checked : box27034_6_gram190.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram188_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram190_run box27034_6_gram190_left_eq box27034_6_gram190_right_eq box27034_6_gram191_checked box27034_6_gram192_checked

def box27034_6_gram188 : Tree 12 := .split 1 0xb496 0 6 (66641564686244) box27034_6_gram189 box27034_6_gram190
private theorem box27034_6_gram188_checked : box27034_6_gram188.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram187_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram188_run box27034_6_gram188_left_eq box27034_6_gram188_right_eq box27034_6_gram189_checked box27034_6_gram190_checked

private def box27034_6_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram187_right.bind (run row27034Orientation.signs 2 0x61436340))).map Grid.toRows)
private def box27034_6_gram193_run0 : Option (Grid 12) := box27034_6_gram193_run0Rows.map Grid.ofRows
private theorem box27034_6_gram193_run0_eq : (box27034_6_gram187_right.bind (run row27034Orientation.signs 2 0x61436340)) = box27034_6_gram193_run0 := by decide +kernel

private theorem box27034_6_gram193_run : box27034_6_gram187_right.bind (run row27034Orientation.signs 2 0x61436340) = box27034_6_gram193_run0 :=
  box27034_6_gram193_run0_eq

private def box27034_6_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram193_run0 0 0 0 6 (66641564686244) false).map Grid.toRows)
private def box27034_6_gram193_left : Option (Grid 12) := box27034_6_gram193_leftRows.map Grid.ofRows
private theorem box27034_6_gram193_left_eq : splitChild? row27034Orientation.signs box27034_6_gram193_run0 0 0 0 6 (66641564686244) false = box27034_6_gram193_left := by decide +kernel

private def box27034_6_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram193_run0 0 0 0 6 (66641564686244) true).map Grid.toRows)
private def box27034_6_gram193_right : Option (Grid 12) := box27034_6_gram193_rightRows.map Grid.ofRows
private theorem box27034_6_gram193_right_eq : splitChild? row27034Orientation.signs box27034_6_gram193_run0 0 0 0 6 (66641564686244) true = box27034_6_gram193_right := by decide +kernel

private def box27034_6_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram193_left.bind (run row27034Orientation.signs 15 0xb54154b0b460b1606140b13060b4b064b46350b1b351b160634061406310))).map Grid.toRows)
private def box27034_6_gram194_run0 : Option (Grid 12) := box27034_6_gram194_run0Rows.map Grid.ofRows
private theorem box27034_6_gram194_run0_eq : (box27034_6_gram193_left.bind (run row27034Orientation.signs 15 0xb54154b0b460b1606140b13060b4b064b46350b1b351b160634061406310)) = box27034_6_gram194_run0 := by decide +kernel

private theorem box27034_6_gram194_run : box27034_6_gram193_left.bind (run row27034Orientation.signs 15 0xb54154b0b460b1606140b13060b4b064b46350b1b351b160634061406310) = box27034_6_gram194_run0 :=
  box27034_6_gram194_run0_eq

def box27034_6_gram194 : Tree 12 := .close 15 0xb54154b0b460b1606140b13060b4b064b46350b1b351b160634061406310
private theorem box27034_6_gram194_checked : box27034_6_gram194.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram193_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram194_run (by decide +kernel)

private def box27034_6_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram193_right.bind (run row27034Orientation.signs 11 0x54b0541050b450b1b460b1606140b463614363406310))).map Grid.toRows)
private def box27034_6_gram195_run0 : Option (Grid 12) := box27034_6_gram195_run0Rows.map Grid.ofRows
private theorem box27034_6_gram195_run0_eq : (box27034_6_gram193_right.bind (run row27034Orientation.signs 11 0x54b0541050b450b1b460b1606140b463614363406310)) = box27034_6_gram195_run0 := by decide +kernel

private theorem box27034_6_gram195_run : box27034_6_gram193_right.bind (run row27034Orientation.signs 11 0x54b0541050b450b1b460b1606140b463614363406310) = box27034_6_gram195_run0 :=
  box27034_6_gram195_run0_eq

def box27034_6_gram195 : Tree 12 := .close 11 0x54b0541050b450b1b460b1606140b463614363406310
private theorem box27034_6_gram195_checked : box27034_6_gram195.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram193_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram195_run (by decide +kernel)

def box27034_6_gram193 : Tree 12 := .split 2 0x61436340 0 6 (66641564686244) box27034_6_gram194 box27034_6_gram195
private theorem box27034_6_gram193_checked : box27034_6_gram193.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram187_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram193_run box27034_6_gram193_left_eq box27034_6_gram193_right_eq box27034_6_gram194_checked box27034_6_gram195_checked

def box27034_6_gram187 : Tree 12 := .split 3 0xb430b410b310 4 6 (-66641564686245) box27034_6_gram188 box27034_6_gram193
private theorem box27034_6_gram187_checked : box27034_6_gram187.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram186_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram187_run box27034_6_gram187_left_eq box27034_6_gram187_right_eq box27034_6_gram188_checked box27034_6_gram193_checked

private def box27034_6_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram186_right.bind (run row27034Orientation.signs 2 0xb430b310))).map Grid.toRows)
private def box27034_6_gram196_run0 : Option (Grid 12) := box27034_6_gram196_run0Rows.map Grid.ofRows
private theorem box27034_6_gram196_run0_eq : (box27034_6_gram186_right.bind (run row27034Orientation.signs 2 0xb430b310)) = box27034_6_gram196_run0 := by decide +kernel

private theorem box27034_6_gram196_run : box27034_6_gram186_right.bind (run row27034Orientation.signs 2 0xb430b310) = box27034_6_gram196_run0 :=
  box27034_6_gram196_run0_eq

private def box27034_6_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram196_run0 0 0 4 6 (-66641564686245) false).map Grid.toRows)
private def box27034_6_gram196_left : Option (Grid 12) := box27034_6_gram196_leftRows.map Grid.ofRows
private theorem box27034_6_gram196_left_eq : splitChild? row27034Orientation.signs box27034_6_gram196_run0 0 0 4 6 (-66641564686245) false = box27034_6_gram196_left := by decide +kernel

private def box27034_6_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram196_run0 0 0 4 6 (-66641564686245) true).map Grid.toRows)
private def box27034_6_gram196_right : Option (Grid 12) := box27034_6_gram196_rightRows.map Grid.ofRows
private theorem box27034_6_gram196_right_eq : splitChild? row27034Orientation.signs box27034_6_gram196_run0 0 0 4 6 (-66641564686245) true = box27034_6_gram196_right := by decide +kernel

private theorem box27034_6_gram197_run : box27034_6_gram196_left.bind (run row27034Orientation.signs 0 0x0) = box27034_6_gram196_left :=
  run_from_zero row27034Orientation.signs 0 box27034_6_gram196_left

private def box27034_6_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram196_left 0 0 0 6 (66641564686244) false).map Grid.toRows)
private def box27034_6_gram197_left : Option (Grid 12) := box27034_6_gram197_leftRows.map Grid.ofRows
private theorem box27034_6_gram197_left_eq : splitChild? row27034Orientation.signs box27034_6_gram196_left 0 0 0 6 (66641564686244) false = box27034_6_gram197_left := by decide +kernel

private def box27034_6_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram196_left 0 0 0 6 (66641564686244) true).map Grid.toRows)
private def box27034_6_gram197_right : Option (Grid 12) := box27034_6_gram197_rightRows.map Grid.ofRows
private theorem box27034_6_gram197_right_eq : splitChild? row27034Orientation.signs box27034_6_gram196_left 0 0 0 6 (66641564686244) true = box27034_6_gram197_right := by decide +kernel

private def box27034_6_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram197_left.bind (run row27034Orientation.signs 9 0xb064b043b460b46363106143634061406320))).map Grid.toRows)
private def box27034_6_gram198_run0 : Option (Grid 12) := box27034_6_gram198_run0Rows.map Grid.ofRows
private theorem box27034_6_gram198_run0_eq : (box27034_6_gram197_left.bind (run row27034Orientation.signs 9 0xb064b043b460b46363106143634061406320)) = box27034_6_gram198_run0 := by decide +kernel

private theorem box27034_6_gram198_run : box27034_6_gram197_left.bind (run row27034Orientation.signs 9 0xb064b043b460b46363106143634061406320) = box27034_6_gram198_run0 :=
  box27034_6_gram198_run0_eq

def box27034_6_gram198 : Tree 12 := .close 9 0xb064b043b460b46363106143634061406320
private theorem box27034_6_gram198_checked : box27034_6_gram198.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram197_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram198_run (by decide +kernel)

private def box27034_6_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram197_right.bind (run row27034Orientation.signs 1 0x6340))).map Grid.toRows)
private def box27034_6_gram199_run0 : Option (Grid 12) := box27034_6_gram199_run0Rows.map Grid.ofRows
private theorem box27034_6_gram199_run0_eq : (box27034_6_gram197_right.bind (run row27034Orientation.signs 1 0x6340)) = box27034_6_gram199_run0 := by decide +kernel

private theorem box27034_6_gram199_run : box27034_6_gram197_right.bind (run row27034Orientation.signs 1 0x6340) = box27034_6_gram199_run0 :=
  box27034_6_gram199_run0_eq

private def box27034_6_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram199_run0 0 0 0 11 (88120842756980) false).map Grid.toRows)
private def box27034_6_gram199_left : Option (Grid 12) := box27034_6_gram199_leftRows.map Grid.ofRows
private theorem box27034_6_gram199_left_eq : splitChild? row27034Orientation.signs box27034_6_gram199_run0 0 0 0 11 (88120842756980) false = box27034_6_gram199_left := by decide +kernel

private def box27034_6_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram199_run0 0 0 0 11 (88120842756980) true).map Grid.toRows)
private def box27034_6_gram199_right : Option (Grid 12) := box27034_6_gram199_rightRows.map Grid.ofRows
private theorem box27034_6_gram199_right_eq : splitChild? row27034Orientation.signs box27034_6_gram199_run0 0 0 0 11 (88120842756980) true = box27034_6_gram199_right := by decide +kernel

private def box27034_6_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram199_left.bind (run row27034Orientation.signs 7 0x61436320321061b021b0b260b130))).map Grid.toRows)
private def box27034_6_gram200_run0 : Option (Grid 12) := box27034_6_gram200_run0Rows.map Grid.ofRows
private theorem box27034_6_gram200_run0_eq : (box27034_6_gram199_left.bind (run row27034Orientation.signs 7 0x61436320321061b021b0b260b130)) = box27034_6_gram200_run0 := by decide +kernel

private theorem box27034_6_gram200_run : box27034_6_gram199_left.bind (run row27034Orientation.signs 7 0x61436320321061b021b0b260b130) = box27034_6_gram200_run0 :=
  box27034_6_gram200_run0_eq

private def box27034_6_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram200_run0 0 0 0 6 (89930292986377) false).map Grid.toRows)
private def box27034_6_gram200_left : Option (Grid 12) := box27034_6_gram200_leftRows.map Grid.ofRows
private theorem box27034_6_gram200_left_eq : splitChild? row27034Orientation.signs box27034_6_gram200_run0 0 0 0 6 (89930292986377) false = box27034_6_gram200_left := by decide +kernel

private def box27034_6_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram200_run0 0 0 0 6 (89930292986377) true).map Grid.toRows)
private def box27034_6_gram200_right : Option (Grid 12) := box27034_6_gram200_rightRows.map Grid.ofRows
private theorem box27034_6_gram200_right_eq : splitChild? row27034Orientation.signs box27034_6_gram200_run0 0 0 0 6 (89930292986377) true = box27034_6_gram200_right := by decide +kernel

private def box27034_6_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram200_left.bind (run row27034Orientation.signs 13 0xb460b450b064b46350b1b321b160216063406140631061436310))).map Grid.toRows)
private def box27034_6_gram201_run0 : Option (Grid 12) := box27034_6_gram201_run0Rows.map Grid.ofRows
private theorem box27034_6_gram201_run0_eq : (box27034_6_gram200_left.bind (run row27034Orientation.signs 13 0xb460b450b064b46350b1b321b160216063406140631061436310)) = box27034_6_gram201_run0 := by decide +kernel

private theorem box27034_6_gram201_run : box27034_6_gram200_left.bind (run row27034Orientation.signs 13 0xb460b450b064b46350b1b321b160216063406140631061436310) = box27034_6_gram201_run0 :=
  box27034_6_gram201_run0_eq

def box27034_6_gram201 : Tree 12 := .close 13 0xb460b450b064b46350b1b321b160216063406140631061436310
private theorem box27034_6_gram201_checked : box27034_6_gram201.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram200_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram201_run (by decide +kernel)

private def box27034_6_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram200_right.bind (run row27034Orientation.signs 11 0x50b4b04350b154b0b460b160b4636143634063106120))).map Grid.toRows)
private def box27034_6_gram202_run0 : Option (Grid 12) := box27034_6_gram202_run0Rows.map Grid.ofRows
private theorem box27034_6_gram202_run0_eq : (box27034_6_gram200_right.bind (run row27034Orientation.signs 11 0x50b4b04350b154b0b460b160b4636143634063106120)) = box27034_6_gram202_run0 := by decide +kernel

private theorem box27034_6_gram202_run : box27034_6_gram200_right.bind (run row27034Orientation.signs 11 0x50b4b04350b154b0b460b160b4636143634063106120) = box27034_6_gram202_run0 :=
  box27034_6_gram202_run0_eq

def box27034_6_gram202 : Tree 12 := .close 11 0x50b4b04350b154b0b460b160b4636143634063106120
private theorem box27034_6_gram202_checked : box27034_6_gram202.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram200_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram202_run (by decide +kernel)

def box27034_6_gram200 : Tree 12 := .split 7 0x61436320321061b021b0b260b130 0 6 (89930292986377) box27034_6_gram201 box27034_6_gram202
private theorem box27034_6_gram200_checked : box27034_6_gram200.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram199_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram200_run box27034_6_gram200_left_eq box27034_6_gram200_right_eq box27034_6_gram201_checked box27034_6_gram202_checked

private def box27034_6_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram199_right.bind (run row27034Orientation.signs 8 0x61436320321021b0b260b430b130b410))).map Grid.toRows)
private def box27034_6_gram203_run0 : Option (Grid 12) := box27034_6_gram203_run0Rows.map Grid.ofRows
private theorem box27034_6_gram203_run0_eq : (box27034_6_gram199_right.bind (run row27034Orientation.signs 8 0x61436320321021b0b260b430b130b410)) = box27034_6_gram203_run0 := by decide +kernel

private theorem box27034_6_gram203_run : box27034_6_gram199_right.bind (run row27034Orientation.signs 8 0x61436320321021b0b260b430b130b410) = box27034_6_gram203_run0 :=
  box27034_6_gram203_run0_eq

private def box27034_6_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram203_run0 0 0 0 6 (89930292986377) false).map Grid.toRows)
private def box27034_6_gram203_left : Option (Grid 12) := box27034_6_gram203_leftRows.map Grid.ofRows
private theorem box27034_6_gram203_left_eq : splitChild? row27034Orientation.signs box27034_6_gram203_run0 0 0 0 6 (89930292986377) false = box27034_6_gram203_left := by decide +kernel

private def box27034_6_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram203_run0 0 0 0 6 (89930292986377) true).map Grid.toRows)
private def box27034_6_gram203_right : Option (Grid 12) := box27034_6_gram203_rightRows.map Grid.ofRows
private theorem box27034_6_gram203_right_eq : splitChild? row27034Orientation.signs box27034_6_gram203_run0 0 0 0 6 (89930292986377) true = box27034_6_gram203_right := by decide +kernel

private def box27034_6_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram203_left.bind (run row27034Orientation.signs 7 0x654365b064b054b0b46063406310))).map Grid.toRows)
private def box27034_6_gram204_run0 : Option (Grid 12) := box27034_6_gram204_run0Rows.map Grid.ofRows
private theorem box27034_6_gram204_run0_eq : (box27034_6_gram203_left.bind (run row27034Orientation.signs 7 0x654365b064b054b0b46063406310)) = box27034_6_gram204_run0 := by decide +kernel

private theorem box27034_6_gram204_run : box27034_6_gram203_left.bind (run row27034Orientation.signs 7 0x654365b064b054b0b46063406310) = box27034_6_gram204_run0 :=
  box27034_6_gram204_run0_eq

def box27034_6_gram204 : Tree 12 := .close 7 0x654365b064b054b0b46063406310
private theorem box27034_6_gram204_checked : box27034_6_gram204.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram203_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram204_run (by decide +kernel)

private def box27034_6_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram203_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_6_gram205_run0 : Option (Grid 12) := box27034_6_gram205_run0Rows.map Grid.ofRows
private theorem box27034_6_gram205_run0_eq : (box27034_6_gram203_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_6_gram205_run0 := by decide +kernel

private theorem box27034_6_gram205_run : box27034_6_gram203_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_6_gram205_run0 :=
  box27034_6_gram205_run0_eq

def box27034_6_gram205 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_6_gram205_checked : box27034_6_gram205.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram203_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram205_run (by decide +kernel)

def box27034_6_gram203 : Tree 12 := .split 8 0x61436320321021b0b260b430b130b410 0 6 (89930292986377) box27034_6_gram204 box27034_6_gram205
private theorem box27034_6_gram203_checked : box27034_6_gram203.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram199_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram203_run box27034_6_gram203_left_eq box27034_6_gram203_right_eq box27034_6_gram204_checked box27034_6_gram205_checked

def box27034_6_gram199 : Tree 12 := .split 1 0x6340 0 11 (88120842756980) box27034_6_gram200 box27034_6_gram203
private theorem box27034_6_gram199_checked : box27034_6_gram199.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram197_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram199_run box27034_6_gram199_left_eq box27034_6_gram199_right_eq box27034_6_gram200_checked box27034_6_gram203_checked

def box27034_6_gram197 : Tree 12 := .split 0 0x0 0 6 (66641564686244) box27034_6_gram198 box27034_6_gram199
private theorem box27034_6_gram197_checked : box27034_6_gram197.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram196_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram197_run box27034_6_gram197_left_eq box27034_6_gram197_right_eq box27034_6_gram198_checked box27034_6_gram199_checked

private def box27034_6_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram196_right.bind (run row27034Orientation.signs 2 0x61436340))).map Grid.toRows)
private def box27034_6_gram206_run0 : Option (Grid 12) := box27034_6_gram206_run0Rows.map Grid.ofRows
private theorem box27034_6_gram206_run0_eq : (box27034_6_gram196_right.bind (run row27034Orientation.signs 2 0x61436340)) = box27034_6_gram206_run0 := by decide +kernel

private theorem box27034_6_gram206_run : box27034_6_gram196_right.bind (run row27034Orientation.signs 2 0x61436340) = box27034_6_gram206_run0 :=
  box27034_6_gram206_run0_eq

private def box27034_6_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram206_run0 0 0 0 6 (66641564686244) false).map Grid.toRows)
private def box27034_6_gram206_left : Option (Grid 12) := box27034_6_gram206_leftRows.map Grid.ofRows
private theorem box27034_6_gram206_left_eq : splitChild? row27034Orientation.signs box27034_6_gram206_run0 0 0 0 6 (66641564686244) false = box27034_6_gram206_left := by decide +kernel

private def box27034_6_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram206_run0 0 0 0 6 (66641564686244) true).map Grid.toRows)
private def box27034_6_gram206_right : Option (Grid 12) := box27034_6_gram206_rightRows.map Grid.ofRows
private theorem box27034_6_gram206_right_eq : splitChild? row27034Orientation.signs box27034_6_gram206_run0 0 0 0 6 (66641564686244) true = box27034_6_gram206_right := by decide +kernel

private def box27034_6_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram206_left.bind (run row27034Orientation.signs 4 0x41b0b460b1606140))).map Grid.toRows)
private def box27034_6_gram207_run0 : Option (Grid 12) := box27034_6_gram207_run0Rows.map Grid.ofRows
private theorem box27034_6_gram207_run0_eq : (box27034_6_gram206_left.bind (run row27034Orientation.signs 4 0x41b0b460b1606140)) = box27034_6_gram207_run0 := by decide +kernel

private theorem box27034_6_gram207_run : box27034_6_gram206_left.bind (run row27034Orientation.signs 4 0x41b0b460b1606140) = box27034_6_gram207_run0 :=
  box27034_6_gram207_run0_eq

def box27034_6_gram207 : Tree 12 := .close 4 0x41b0b460b1606140
private theorem box27034_6_gram207_checked : box27034_6_gram207.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram206_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram207_run (by decide +kernel)

private def box27034_6_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram206_right.bind (run row27034Orientation.signs 4 0xb463b46063406310))).map Grid.toRows)
private def box27034_6_gram208_run0 : Option (Grid 12) := box27034_6_gram208_run0Rows.map Grid.ofRows
private theorem box27034_6_gram208_run0_eq : (box27034_6_gram206_right.bind (run row27034Orientation.signs 4 0xb463b46063406310)) = box27034_6_gram208_run0 := by decide +kernel

private theorem box27034_6_gram208_run : box27034_6_gram206_right.bind (run row27034Orientation.signs 4 0xb463b46063406310) = box27034_6_gram208_run0 :=
  box27034_6_gram208_run0_eq

def box27034_6_gram208 : Tree 12 := .close 4 0xb463b46063406310
private theorem box27034_6_gram208_checked : box27034_6_gram208.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram206_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram208_run (by decide +kernel)

def box27034_6_gram206 : Tree 12 := .split 2 0x61436340 0 6 (66641564686244) box27034_6_gram207 box27034_6_gram208
private theorem box27034_6_gram206_checked : box27034_6_gram206.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram196_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram206_run box27034_6_gram206_left_eq box27034_6_gram206_right_eq box27034_6_gram207_checked box27034_6_gram208_checked

def box27034_6_gram196 : Tree 12 := .split 2 0xb430b310 4 6 (-66641564686245) box27034_6_gram197 box27034_6_gram206
private theorem box27034_6_gram196_checked : box27034_6_gram196.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram186_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram196_run box27034_6_gram196_left_eq box27034_6_gram196_right_eq box27034_6_gram197_checked box27034_6_gram206_checked

def box27034_6_gram186 : Tree 12 := .split 1 0x6140 0 11 (64470224410968) box27034_6_gram187 box27034_6_gram196
private theorem box27034_6_gram186_checked : box27034_6_gram186.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram116_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram186_run box27034_6_gram186_left_eq box27034_6_gram186_right_eq box27034_6_gram187_checked box27034_6_gram196_checked

def box27034_6_gram116 : Tree 12 := .split 1 0x6320 4 6 (-113219021286511) box27034_6_gram117 box27034_6_gram186
theorem box27034_6_gram116_checked : box27034_6_gram116.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram115_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram116_run box27034_6_gram116_left_eq box27034_6_gram116_right_eq box27034_6_gram117_checked box27034_6_gram186_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
