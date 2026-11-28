module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box07.Bounds

/-! # Gram checks for row 27034 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27034_7_gram116_run : box27034_7_gram115_left.bind (run row27034Orientation.signs 0 0x0) = box27034_7_gram115_left :=
  run_from_zero row27034Orientation.signs 0 box27034_7_gram115_left

private def box27034_7_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram115_left 0 0 4 6 (-113944985933378) false).map Grid.toRows)
private def box27034_7_gram116_left : Option (Grid 12) := box27034_7_gram116_leftRows.map Grid.ofRows
private theorem box27034_7_gram116_left_eq : splitChild? row27034Orientation.signs box27034_7_gram115_left 0 0 4 6 (-113944985933378) false = box27034_7_gram116_left := by decide +kernel

private def box27034_7_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram115_left 0 0 4 6 (-113944985933378) true).map Grid.toRows)
private def box27034_7_gram116_right : Option (Grid 12) := box27034_7_gram116_rightRows.map Grid.ofRows
private theorem box27034_7_gram116_right_eq : splitChild? row27034Orientation.signs box27034_7_gram115_left 0 0 4 6 (-113944985933378) true = box27034_7_gram116_right := by decide +kernel

private def box27034_7_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram116_left.bind (run row27034Orientation.signs 1 0xb496))).map Grid.toRows)
private def box27034_7_gram117_run0 : Option (Grid 12) := box27034_7_gram117_run0Rows.map Grid.ofRows
private theorem box27034_7_gram117_run0_eq : (box27034_7_gram116_left.bind (run row27034Orientation.signs 1 0xb496)) = box27034_7_gram117_run0 := by decide +kernel

private theorem box27034_7_gram117_run : box27034_7_gram116_left.bind (run row27034Orientation.signs 1 0xb496) = box27034_7_gram117_run0 :=
  box27034_7_gram117_run0_eq

private def box27034_7_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram117_run0 0 0 0 11 (65142783726486) false).map Grid.toRows)
private def box27034_7_gram117_left : Option (Grid 12) := box27034_7_gram117_leftRows.map Grid.ofRows
private theorem box27034_7_gram117_left_eq : splitChild? row27034Orientation.signs box27034_7_gram117_run0 0 0 0 11 (65142783726486) false = box27034_7_gram117_left := by decide +kernel

private def box27034_7_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram117_run0 0 0 0 11 (65142783726486) true).map Grid.toRows)
private def box27034_7_gram117_right : Option (Grid 12) := box27034_7_gram117_rightRows.map Grid.ofRows
private theorem box27034_7_gram117_right_eq : splitChild? row27034Orientation.signs box27034_7_gram117_run0 0 0 0 11 (65142783726486) true = box27034_7_gram117_right := by decide +kernel

private def box27034_7_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram117_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_7_gram118_run0 : Option (Grid 12) := box27034_7_gram118_run0Rows.map Grid.ofRows
private theorem box27034_7_gram118_run0_eq : (box27034_7_gram117_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_7_gram118_run0 := by decide +kernel

private theorem box27034_7_gram118_run : box27034_7_gram117_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_7_gram118_run0 :=
  box27034_7_gram118_run0_eq

private def box27034_7_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram118_run0 0 0 0 6 (67545793703079) false).map Grid.toRows)
private def box27034_7_gram118_left : Option (Grid 12) := box27034_7_gram118_leftRows.map Grid.ofRows
private theorem box27034_7_gram118_left_eq : splitChild? row27034Orientation.signs box27034_7_gram118_run0 0 0 0 6 (67545793703079) false = box27034_7_gram118_left := by decide +kernel

private def box27034_7_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram118_run0 0 0 0 6 (67545793703079) true).map Grid.toRows)
private def box27034_7_gram118_right : Option (Grid 12) := box27034_7_gram118_rightRows.map Grid.ofRows
private theorem box27034_7_gram118_right_eq : splitChild? row27034Orientation.signs box27034_7_gram118_run0 0 0 0 6 (67545793703079) true = box27034_7_gram118_right := by decide +kernel

private def box27034_7_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram118_left.bind (run row27034Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box27034_7_gram119_run0 : Option (Grid 12) := box27034_7_gram119_run0Rows.map Grid.ofRows
private theorem box27034_7_gram119_run0_eq : (box27034_7_gram118_left.bind (run row27034Orientation.signs 1 0x90b6)) = box27034_7_gram119_run0 := by decide +kernel

private theorem box27034_7_gram119_run : box27034_7_gram118_left.bind (run row27034Orientation.signs 1 0x90b6) = box27034_7_gram119_run0 :=
  box27034_7_gram119_run0_eq

private def box27034_7_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram119_run0 0 0 4 6 (-160344178163677) false).map Grid.toRows)
private def box27034_7_gram119_left : Option (Grid 12) := box27034_7_gram119_leftRows.map Grid.ofRows
private theorem box27034_7_gram119_left_eq : splitChild? row27034Orientation.signs box27034_7_gram119_run0 0 0 4 6 (-160344178163677) false = box27034_7_gram119_left := by decide +kernel

private def box27034_7_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram119_run0 0 0 4 6 (-160344178163677) true).map Grid.toRows)
private def box27034_7_gram119_right : Option (Grid 12) := box27034_7_gram119_rightRows.map Grid.ofRows
private theorem box27034_7_gram119_right_eq : splitChild? row27034Orientation.signs box27034_7_gram119_run0 0 0 4 6 (-160344178163677) true = box27034_7_gram119_right := by decide +kernel

private def box27034_7_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram119_left.bind (run row27034Orientation.signs 4 0xb496b940b496b460))).map Grid.toRows)
private def box27034_7_gram120_run0 : Option (Grid 12) := box27034_7_gram120_run0Rows.map Grid.ofRows
private theorem box27034_7_gram120_run0_eq : (box27034_7_gram119_left.bind (run row27034Orientation.signs 4 0xb496b940b496b460)) = box27034_7_gram120_run0 := by decide +kernel

private theorem box27034_7_gram120_run : box27034_7_gram119_left.bind (run row27034Orientation.signs 4 0xb496b940b496b460) = box27034_7_gram120_run0 :=
  box27034_7_gram120_run0_eq

def box27034_7_gram120 : Tree 12 := .close 4 0xb496b940b496b460
private theorem box27034_7_gram120_checked : box27034_7_gram120.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram119_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram120_run (by decide +kernel)

private def box27034_7_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram119_right.bind (run row27034Orientation.signs 10 0x30949364906464b0634064b9b49663b464b0b460))).map Grid.toRows)
private def box27034_7_gram121_run0 : Option (Grid 12) := box27034_7_gram121_run0Rows.map Grid.ofRows
private theorem box27034_7_gram121_run0_eq : (box27034_7_gram119_right.bind (run row27034Orientation.signs 10 0x30949364906464b0634064b9b49663b464b0b460)) = box27034_7_gram121_run0 := by decide +kernel

private theorem box27034_7_gram121_run : box27034_7_gram119_right.bind (run row27034Orientation.signs 10 0x30949364906464b0634064b9b49663b464b0b460) = box27034_7_gram121_run0 :=
  box27034_7_gram121_run0_eq

def box27034_7_gram121 : Tree 12 := .close 10 0x30949364906464b0634064b9b49663b464b0b460
private theorem box27034_7_gram121_checked : box27034_7_gram121.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram119_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram121_run (by decide +kernel)

def box27034_7_gram119 : Tree 12 := .split 1 0x90b6 4 6 (-160344178163677) box27034_7_gram120 box27034_7_gram121
private theorem box27034_7_gram119_checked : box27034_7_gram119.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram118_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram119_run box27034_7_gram119_left_eq box27034_7_gram119_right_eq box27034_7_gram120_checked box27034_7_gram121_checked

private def box27034_7_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram118_right.bind (run row27034Orientation.signs 1 0x6140))).map Grid.toRows)
private def box27034_7_gram122_run0 : Option (Grid 12) := box27034_7_gram122_run0Rows.map Grid.ofRows
private theorem box27034_7_gram122_run0_eq : (box27034_7_gram118_right.bind (run row27034Orientation.signs 1 0x6140)) = box27034_7_gram122_run0 := by decide +kernel

private theorem box27034_7_gram122_run : box27034_7_gram118_right.bind (run row27034Orientation.signs 1 0x6140) = box27034_7_gram122_run0 :=
  box27034_7_gram122_run0_eq

private def box27034_7_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram122_run0 0 0 4 6 (-160344178163677) false).map Grid.toRows)
private def box27034_7_gram122_left : Option (Grid 12) := box27034_7_gram122_leftRows.map Grid.ofRows
private theorem box27034_7_gram122_left_eq : splitChild? row27034Orientation.signs box27034_7_gram122_run0 0 0 4 6 (-160344178163677) false = box27034_7_gram122_left := by decide +kernel

private def box27034_7_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram122_run0 0 0 4 6 (-160344178163677) true).map Grid.toRows)
private def box27034_7_gram122_right : Option (Grid 12) := box27034_7_gram122_rightRows.map Grid.ofRows
private theorem box27034_7_gram122_right_eq : splitChild? row27034Orientation.signs box27034_7_gram122_run0 0 0 4 6 (-160344178163677) true = box27034_7_gram122_right := by decide +kernel

private def box27034_7_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram122_left.bind (run row27034Orientation.signs 1 0xb496))).map Grid.toRows)
private def box27034_7_gram123_run0 : Option (Grid 12) := box27034_7_gram123_run0Rows.map Grid.ofRows
private theorem box27034_7_gram123_run0_eq : (box27034_7_gram122_left.bind (run row27034Orientation.signs 1 0xb496)) = box27034_7_gram123_run0 := by decide +kernel

private theorem box27034_7_gram123_run : box27034_7_gram122_left.bind (run row27034Orientation.signs 1 0xb496) = box27034_7_gram123_run0 :=
  box27034_7_gram123_run0_eq

private def box27034_7_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram123_run0 0 0 0 11 (41542685948571) false).map Grid.toRows)
private def box27034_7_gram123_left : Option (Grid 12) := box27034_7_gram123_leftRows.map Grid.ofRows
private theorem box27034_7_gram123_left_eq : splitChild? row27034Orientation.signs box27034_7_gram123_run0 0 0 0 11 (41542685948571) false = box27034_7_gram123_left := by decide +kernel

private def box27034_7_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram123_run0 0 0 0 11 (41542685948571) true).map Grid.toRows)
private def box27034_7_gram123_right : Option (Grid 12) := box27034_7_gram123_rightRows.map Grid.ofRows
private theorem box27034_7_gram123_right_eq : splitChild? row27034Orientation.signs box27034_7_gram123_run0 0 0 0 11 (41542685948571) true = box27034_7_gram123_right := by decide +kernel

private theorem box27034_7_gram124_run : box27034_7_gram123_left.bind (run row27034Orientation.signs 0 0x0) = box27034_7_gram123_left :=
  run_from_zero row27034Orientation.signs 0 box27034_7_gram123_left

private def box27034_7_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram123_left 0 0 0 6 (90745389818228) false).map Grid.toRows)
private def box27034_7_gram124_left : Option (Grid 12) := box27034_7_gram124_leftRows.map Grid.ofRows
private theorem box27034_7_gram124_left_eq : splitChild? row27034Orientation.signs box27034_7_gram123_left 0 0 0 6 (90745389818228) false = box27034_7_gram124_left := by decide +kernel

private def box27034_7_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram123_left 0 0 0 6 (90745389818228) true).map Grid.toRows)
private def box27034_7_gram124_right : Option (Grid 12) := box27034_7_gram124_rightRows.map Grid.ofRows
private theorem box27034_7_gram124_right_eq : splitChild? row27034Orientation.signs box27034_7_gram123_left 0 0 0 6 (90745389818228) true = box27034_7_gram124_right := by decide +kernel

private def box27034_7_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram124_left.bind (run row27034Orientation.signs 7 0x9364631061b0b14090b6b4606140))).map Grid.toRows)
private def box27034_7_gram125_run0 : Option (Grid 12) := box27034_7_gram125_run0Rows.map Grid.ofRows
private theorem box27034_7_gram125_run0_eq : (box27034_7_gram124_left.bind (run row27034Orientation.signs 7 0x9364631061b0b14090b6b4606140)) = box27034_7_gram125_run0 := by decide +kernel

private theorem box27034_7_gram125_run : box27034_7_gram124_left.bind (run row27034Orientation.signs 7 0x9364631061b0b14090b6b4606140) = box27034_7_gram125_run0 :=
  box27034_7_gram125_run0_eq

private def box27034_7_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram125_run0 0 0 4 6 (-183543774278827) false).map Grid.toRows)
private def box27034_7_gram125_left : Option (Grid 12) := box27034_7_gram125_leftRows.map Grid.ofRows
private theorem box27034_7_gram125_left_eq : splitChild? row27034Orientation.signs box27034_7_gram125_run0 0 0 4 6 (-183543774278827) false = box27034_7_gram125_left := by decide +kernel

private def box27034_7_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram125_run0 0 0 4 6 (-183543774278827) true).map Grid.toRows)
private def box27034_7_gram125_right : Option (Grid 12) := box27034_7_gram125_rightRows.map Grid.ofRows
private theorem box27034_7_gram125_right_eq : splitChild? row27034Orientation.signs box27034_7_gram125_run0 0 0 4 6 (-183543774278827) true = box27034_7_gram125_right := by decide +kernel

private def box27034_7_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram125_left.bind (run row27034Orientation.signs 5 0x964090b4b96490636340))).map Grid.toRows)
private def box27034_7_gram126_run0 : Option (Grid 12) := box27034_7_gram126_run0Rows.map Grid.ofRows
private theorem box27034_7_gram126_run0_eq : (box27034_7_gram125_left.bind (run row27034Orientation.signs 5 0x964090b4b96490636340)) = box27034_7_gram126_run0 := by decide +kernel

private theorem box27034_7_gram126_run : box27034_7_gram125_left.bind (run row27034Orientation.signs 5 0x964090b4b96490636340) = box27034_7_gram126_run0 :=
  box27034_7_gram126_run0_eq

def box27034_7_gram126 : Tree 12 := .close 5 0x964090b4b96490636340
private theorem box27034_7_gram126_checked : box27034_7_gram126.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram125_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram126_run (by decide +kernel)

private def box27034_7_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram125_right.bind (run row27034Orientation.signs 3 0xb094b964b460))).map Grid.toRows)
private def box27034_7_gram127_run0 : Option (Grid 12) := box27034_7_gram127_run0Rows.map Grid.ofRows
private theorem box27034_7_gram127_run0_eq : (box27034_7_gram125_right.bind (run row27034Orientation.signs 3 0xb094b964b460)) = box27034_7_gram127_run0 := by decide +kernel

private theorem box27034_7_gram127_run : box27034_7_gram125_right.bind (run row27034Orientation.signs 3 0xb094b964b460) = box27034_7_gram127_run0 :=
  box27034_7_gram127_run0_eq

def box27034_7_gram127 : Tree 12 := .close 3 0xb094b964b460
private theorem box27034_7_gram127_checked : box27034_7_gram127.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram125_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram127_run (by decide +kernel)

def box27034_7_gram125 : Tree 12 := .split 7 0x9364631061b0b14090b6b4606140 4 6 (-183543774278827) box27034_7_gram126 box27034_7_gram127
private theorem box27034_7_gram125_checked : box27034_7_gram125.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram124_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram125_run box27034_7_gram125_left_eq box27034_7_gram125_right_eq box27034_7_gram126_checked box27034_7_gram127_checked

private def box27034_7_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram124_right.bind (run row27034Orientation.signs 2 0x90b6b260))).map Grid.toRows)
private def box27034_7_gram128_run0 : Option (Grid 12) := box27034_7_gram128_run0Rows.map Grid.ofRows
private theorem box27034_7_gram128_run0_eq : (box27034_7_gram124_right.bind (run row27034Orientation.signs 2 0x90b6b260)) = box27034_7_gram128_run0 := by decide +kernel

private theorem box27034_7_gram128_run : box27034_7_gram124_right.bind (run row27034Orientation.signs 2 0x90b6b260) = box27034_7_gram128_run0 :=
  box27034_7_gram128_run0_eq

private def box27034_7_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram128_run0 0 0 4 6 (-183543774278827) false).map Grid.toRows)
private def box27034_7_gram128_left : Option (Grid 12) := box27034_7_gram128_leftRows.map Grid.ofRows
private theorem box27034_7_gram128_left_eq : splitChild? row27034Orientation.signs box27034_7_gram128_run0 0 0 4 6 (-183543774278827) false = box27034_7_gram128_left := by decide +kernel

private def box27034_7_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram128_run0 0 0 4 6 (-183543774278827) true).map Grid.toRows)
private def box27034_7_gram128_right : Option (Grid 12) := box27034_7_gram128_rightRows.map Grid.ofRows
private theorem box27034_7_gram128_right_eq : splitChild? row27034Orientation.signs box27034_7_gram128_run0 0 0 4 6 (-183543774278827) true = box27034_7_gram128_right := by decide +kernel

private def box27034_7_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram128_left.bind (run row27034Orientation.signs 8 0x964090b4b964906292b6b496b964b460))).map Grid.toRows)
private def box27034_7_gram129_run0 : Option (Grid 12) := box27034_7_gram129_run0Rows.map Grid.ofRows
private theorem box27034_7_gram129_run0_eq : (box27034_7_gram128_left.bind (run row27034Orientation.signs 8 0x964090b4b964906292b6b496b964b460)) = box27034_7_gram129_run0 := by decide +kernel

private theorem box27034_7_gram129_run : box27034_7_gram128_left.bind (run row27034Orientation.signs 8 0x964090b4b964906292b6b496b964b460) = box27034_7_gram129_run0 :=
  box27034_7_gram129_run0_eq

def box27034_7_gram129 : Tree 12 := .close 8 0x964090b4b964906292b6b496b964b460
private theorem box27034_7_gram129_checked : box27034_7_gram129.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram128_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram129_run (by decide +kernel)

private def box27034_7_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram128_right.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b460))).map Grid.toRows)
private def box27034_7_gram130_run0 : Option (Grid 12) := box27034_7_gram130_run0Rows.map Grid.ofRows
private theorem box27034_7_gram130_run0_eq : (box27034_7_gram128_right.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b460)) = box27034_7_gram130_run0 := by decide +kernel

private theorem box27034_7_gram130_run : box27034_7_gram128_right.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b460) = box27034_7_gram130_run0 :=
  box27034_7_gram130_run0_eq

def box27034_7_gram130 : Tree 12 := .close 6 0x209692b490b4b96442b0b460
private theorem box27034_7_gram130_checked : box27034_7_gram130.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram128_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram130_run (by decide +kernel)

def box27034_7_gram128 : Tree 12 := .split 2 0x90b6b260 4 6 (-183543774278827) box27034_7_gram129 box27034_7_gram130
private theorem box27034_7_gram128_checked : box27034_7_gram128.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram124_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram128_run box27034_7_gram128_left_eq box27034_7_gram128_right_eq box27034_7_gram129_checked box27034_7_gram130_checked

def box27034_7_gram124 : Tree 12 := .split 0 0x0 0 6 (90745389818228) box27034_7_gram125 box27034_7_gram128
private theorem box27034_7_gram124_checked : box27034_7_gram124.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram123_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram124_run box27034_7_gram124_left_eq box27034_7_gram124_right_eq box27034_7_gram125_checked box27034_7_gram128_checked

private def box27034_7_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram123_right.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_7_gram131_run0 : Option (Grid 12) := box27034_7_gram131_run0Rows.map Grid.ofRows
private theorem box27034_7_gram131_run0_eq : (box27034_7_gram123_right.bind (run row27034Orientation.signs 1 0xb410)) = box27034_7_gram131_run0 := by decide +kernel

private theorem box27034_7_gram131_run : box27034_7_gram123_right.bind (run row27034Orientation.signs 1 0xb410) = box27034_7_gram131_run0 :=
  box27034_7_gram131_run0_eq

private def box27034_7_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram131_run0 0 0 0 6 (90745389818228) false).map Grid.toRows)
private def box27034_7_gram131_left : Option (Grid 12) := box27034_7_gram131_leftRows.map Grid.ofRows
private theorem box27034_7_gram131_left_eq : splitChild? row27034Orientation.signs box27034_7_gram131_run0 0 0 0 6 (90745389818228) false = box27034_7_gram131_left := by decide +kernel

private def box27034_7_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram131_run0 0 0 0 6 (90745389818228) true).map Grid.toRows)
private def box27034_7_gram131_right : Option (Grid 12) := box27034_7_gram131_rightRows.map Grid.ofRows
private theorem box27034_7_gram131_right_eq : splitChild? row27034Orientation.signs box27034_7_gram131_run0 0 0 0 6 (90745389818228) true = box27034_7_gram131_right := by decide +kernel

private def box27034_7_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram131_left.bind (run row27034Orientation.signs 4 0xb496b94090b6b460))).map Grid.toRows)
private def box27034_7_gram132_run0 : Option (Grid 12) := box27034_7_gram132_run0Rows.map Grid.ofRows
private theorem box27034_7_gram132_run0_eq : (box27034_7_gram131_left.bind (run row27034Orientation.signs 4 0xb496b94090b6b460)) = box27034_7_gram132_run0 := by decide +kernel

private theorem box27034_7_gram132_run : box27034_7_gram131_left.bind (run row27034Orientation.signs 4 0xb496b94090b6b460) = box27034_7_gram132_run0 :=
  box27034_7_gram132_run0_eq

def box27034_7_gram132 : Tree 12 := .close 4 0xb496b94090b6b460
private theorem box27034_7_gram132_checked : box27034_7_gram132.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram131_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram132_run (by decide +kernel)

private def box27034_7_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram131_right.bind (run row27034Orientation.signs 3 0x90b6b460b260))).map Grid.toRows)
private def box27034_7_gram133_run0 : Option (Grid 12) := box27034_7_gram133_run0Rows.map Grid.ofRows
private theorem box27034_7_gram133_run0_eq : (box27034_7_gram131_right.bind (run row27034Orientation.signs 3 0x90b6b460b260)) = box27034_7_gram133_run0 := by decide +kernel

private theorem box27034_7_gram133_run : box27034_7_gram131_right.bind (run row27034Orientation.signs 3 0x90b6b460b260) = box27034_7_gram133_run0 :=
  box27034_7_gram133_run0_eq

private def box27034_7_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram133_run0 0 0 4 6 (-183543774278827) false).map Grid.toRows)
private def box27034_7_gram133_left : Option (Grid 12) := box27034_7_gram133_leftRows.map Grid.ofRows
private theorem box27034_7_gram133_left_eq : splitChild? row27034Orientation.signs box27034_7_gram133_run0 0 0 4 6 (-183543774278827) false = box27034_7_gram133_left := by decide +kernel

private def box27034_7_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram133_run0 0 0 4 6 (-183543774278827) true).map Grid.toRows)
private def box27034_7_gram133_right : Option (Grid 12) := box27034_7_gram133_rightRows.map Grid.ofRows
private theorem box27034_7_gram133_right_eq : splitChild? row27034Orientation.signs box27034_7_gram133_run0 0 0 4 6 (-183543774278827) true = box27034_7_gram133_right := by decide +kernel

private def box27034_7_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram133_left.bind (run row27034Orientation.signs 9 0x209692b490b4b964906242b092b6b496b964))).map Grid.toRows)
private def box27034_7_gram134_run0 : Option (Grid 12) := box27034_7_gram134_run0Rows.map Grid.ofRows
private theorem box27034_7_gram134_run0_eq : (box27034_7_gram133_left.bind (run row27034Orientation.signs 9 0x209692b490b4b964906242b092b6b496b964)) = box27034_7_gram134_run0 := by decide +kernel

private theorem box27034_7_gram134_run : box27034_7_gram133_left.bind (run row27034Orientation.signs 9 0x209692b490b4b964906242b092b6b496b964) = box27034_7_gram134_run0 :=
  box27034_7_gram134_run0_eq

def box27034_7_gram134 : Tree 12 := .close 9 0x209692b490b4b964906242b092b6b496b964
private theorem box27034_7_gram134_checked : box27034_7_gram134.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram133_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram134_run (by decide +kernel)

private def box27034_7_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram133_right.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b460))).map Grid.toRows)
private def box27034_7_gram135_run0 : Option (Grid 12) := box27034_7_gram135_run0Rows.map Grid.ofRows
private theorem box27034_7_gram135_run0_eq : (box27034_7_gram133_right.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b460)) = box27034_7_gram135_run0 := by decide +kernel

private theorem box27034_7_gram135_run : box27034_7_gram133_right.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b460) = box27034_7_gram135_run0 :=
  box27034_7_gram135_run0_eq

def box27034_7_gram135 : Tree 12 := .close 6 0x209692b490b4b96442b0b460
private theorem box27034_7_gram135_checked : box27034_7_gram135.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram133_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram135_run (by decide +kernel)

def box27034_7_gram133 : Tree 12 := .split 3 0x90b6b460b260 4 6 (-183543774278827) box27034_7_gram134 box27034_7_gram135
private theorem box27034_7_gram133_checked : box27034_7_gram133.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram131_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram133_run box27034_7_gram133_left_eq box27034_7_gram133_right_eq box27034_7_gram134_checked box27034_7_gram135_checked

def box27034_7_gram131 : Tree 12 := .split 1 0xb410 0 6 (90745389818228) box27034_7_gram132 box27034_7_gram133
private theorem box27034_7_gram131_checked : box27034_7_gram131.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram123_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram131_run box27034_7_gram131_left_eq box27034_7_gram131_right_eq box27034_7_gram132_checked box27034_7_gram133_checked

def box27034_7_gram123 : Tree 12 := .split 1 0xb496 0 11 (41542685948571) box27034_7_gram124 box27034_7_gram131
private theorem box27034_7_gram123_checked : box27034_7_gram123.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram122_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram123_run box27034_7_gram123_left_eq box27034_7_gram123_right_eq box27034_7_gram124_checked box27034_7_gram131_checked

private theorem box27034_7_gram136_run : box27034_7_gram122_right.bind (run row27034Orientation.signs 0 0x0) = box27034_7_gram122_right :=
  run_from_zero row27034Orientation.signs 0 box27034_7_gram122_right

private def box27034_7_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram122_right 0 0 0 11 (41542685948571) false).map Grid.toRows)
private def box27034_7_gram136_left : Option (Grid 12) := box27034_7_gram136_leftRows.map Grid.ofRows
private theorem box27034_7_gram136_left_eq : splitChild? row27034Orientation.signs box27034_7_gram122_right 0 0 0 11 (41542685948571) false = box27034_7_gram136_left := by decide +kernel

private def box27034_7_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram122_right 0 0 0 11 (41542685948571) true).map Grid.toRows)
private def box27034_7_gram136_right : Option (Grid 12) := box27034_7_gram136_rightRows.map Grid.ofRows
private theorem box27034_7_gram136_right_eq : splitChild? row27034Orientation.signs box27034_7_gram122_right 0 0 0 11 (41542685948571) true = box27034_7_gram136_right := by decide +kernel

private def box27034_7_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram136_left.bind (run row27034Orientation.signs 14 0x6420429692b3b96393646340631032b061b0b340b14042b0b460b260))).map Grid.toRows)
private def box27034_7_gram137_run0 : Option (Grid 12) := box27034_7_gram137_run0Rows.map Grid.ofRows
private theorem box27034_7_gram137_run0_eq : (box27034_7_gram136_left.bind (run row27034Orientation.signs 14 0x6420429692b3b96393646340631032b061b0b340b14042b0b460b260)) = box27034_7_gram137_run0 := by decide +kernel

private theorem box27034_7_gram137_run : box27034_7_gram136_left.bind (run row27034Orientation.signs 14 0x6420429692b3b96393646340631032b061b0b340b14042b0b460b260) = box27034_7_gram137_run0 :=
  box27034_7_gram137_run0_eq

def box27034_7_gram137 : Tree 12 := .close 14 0x6420429692b3b96393646340631032b061b0b340b14042b0b460b260
private theorem box27034_7_gram137_checked : box27034_7_gram137.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram136_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram137_run (by decide +kernel)

private def box27034_7_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram136_right.bind (run row27034Orientation.signs 13 0x429692b3b96393646340631032b061b0b340b14042b0b460b260))).map Grid.toRows)
private def box27034_7_gram138_run0 : Option (Grid 12) := box27034_7_gram138_run0Rows.map Grid.ofRows
private theorem box27034_7_gram138_run0_eq : (box27034_7_gram136_right.bind (run row27034Orientation.signs 13 0x429692b3b96393646340631032b061b0b340b14042b0b460b260)) = box27034_7_gram138_run0 := by decide +kernel

private theorem box27034_7_gram138_run : box27034_7_gram136_right.bind (run row27034Orientation.signs 13 0x429692b3b96393646340631032b061b0b340b14042b0b460b260) = box27034_7_gram138_run0 :=
  box27034_7_gram138_run0_eq

def box27034_7_gram138 : Tree 12 := .close 13 0x429692b3b96393646340631032b061b0b340b14042b0b460b260
private theorem box27034_7_gram138_checked : box27034_7_gram138.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram136_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram138_run (by decide +kernel)

def box27034_7_gram136 : Tree 12 := .split 0 0x0 0 11 (41542685948571) box27034_7_gram137 box27034_7_gram138
private theorem box27034_7_gram136_checked : box27034_7_gram136.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram122_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram136_run box27034_7_gram136_left_eq box27034_7_gram136_right_eq box27034_7_gram137_checked box27034_7_gram138_checked

def box27034_7_gram122 : Tree 12 := .split 1 0x6140 4 6 (-160344178163677) box27034_7_gram123 box27034_7_gram136
private theorem box27034_7_gram122_checked : box27034_7_gram122.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram118_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram122_run box27034_7_gram122_left_eq box27034_7_gram122_right_eq box27034_7_gram123_checked box27034_7_gram136_checked

def box27034_7_gram118 : Tree 12 := .split 1 0xb410 0 6 (67545793703079) box27034_7_gram119 box27034_7_gram122
private theorem box27034_7_gram118_checked : box27034_7_gram118.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram117_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram118_run box27034_7_gram118_left_eq box27034_7_gram118_right_eq box27034_7_gram119_checked box27034_7_gram122_checked

private theorem box27034_7_gram139_run : box27034_7_gram117_right.bind (run row27034Orientation.signs 0 0x0) = box27034_7_gram117_right :=
  run_from_zero row27034Orientation.signs 0 box27034_7_gram117_right

private def box27034_7_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram117_right 0 0 0 6 (67545793703079) false).map Grid.toRows)
private def box27034_7_gram139_left : Option (Grid 12) := box27034_7_gram139_leftRows.map Grid.ofRows
private theorem box27034_7_gram139_left_eq : splitChild? row27034Orientation.signs box27034_7_gram117_right 0 0 0 6 (67545793703079) false = box27034_7_gram139_left := by decide +kernel

private def box27034_7_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram117_right 0 0 0 6 (67545793703079) true).map Grid.toRows)
private def box27034_7_gram139_right : Option (Grid 12) := box27034_7_gram139_rightRows.map Grid.ofRows
private theorem box27034_7_gram139_right_eq : splitChild? row27034Orientation.signs box27034_7_gram117_right 0 0 0 6 (67545793703079) true = box27034_7_gram139_right := by decide +kernel

private theorem box27034_7_gram140_run : box27034_7_gram139_left.bind (run row27034Orientation.signs 0 0x0) = box27034_7_gram139_left :=
  run_from_zero row27034Orientation.signs 0 box27034_7_gram139_left

private def box27034_7_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram139_left 0 0 4 6 (-160344178163677) false).map Grid.toRows)
private def box27034_7_gram140_left : Option (Grid 12) := box27034_7_gram140_leftRows.map Grid.ofRows
private theorem box27034_7_gram140_left_eq : splitChild? row27034Orientation.signs box27034_7_gram139_left 0 0 4 6 (-160344178163677) false = box27034_7_gram140_left := by decide +kernel

private def box27034_7_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram139_left 0 0 4 6 (-160344178163677) true).map Grid.toRows)
private def box27034_7_gram140_right : Option (Grid 12) := box27034_7_gram140_rightRows.map Grid.ofRows
private theorem box27034_7_gram140_right_eq : splitChild? row27034Orientation.signs box27034_7_gram139_left 0 0 4 6 (-160344178163677) true = box27034_7_gram140_right := by decide +kernel

private def box27034_7_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram140_left.bind (run row27034Orientation.signs 1 0xb496))).map Grid.toRows)
private def box27034_7_gram141_run0 : Option (Grid 12) := box27034_7_gram141_run0Rows.map Grid.ofRows
private theorem box27034_7_gram141_run0_eq : (box27034_7_gram140_left.bind (run row27034Orientation.signs 1 0xb496)) = box27034_7_gram141_run0 := by decide +kernel

private theorem box27034_7_gram141_run : box27034_7_gram140_left.bind (run row27034Orientation.signs 1 0xb496) = box27034_7_gram141_run0 :=
  box27034_7_gram141_run0_eq

private def box27034_7_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram141_run0 0 0 0 11 (88742881504401) false).map Grid.toRows)
private def box27034_7_gram141_left : Option (Grid 12) := box27034_7_gram141_leftRows.map Grid.ofRows
private theorem box27034_7_gram141_left_eq : splitChild? row27034Orientation.signs box27034_7_gram141_run0 0 0 0 11 (88742881504401) false = box27034_7_gram141_left := by decide +kernel

private def box27034_7_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram141_run0 0 0 0 11 (88742881504401) true).map Grid.toRows)
private def box27034_7_gram141_right : Option (Grid 12) := box27034_7_gram141_rightRows.map Grid.ofRows
private theorem box27034_7_gram141_right_eq : splitChild? row27034Orientation.signs box27034_7_gram141_run0 0 0 0 11 (88742881504401) true = box27034_7_gram141_right := by decide +kernel

private def box27034_7_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram141_left.bind (run row27034Orientation.signs 3 0xb31090b6b410))).map Grid.toRows)
private def box27034_7_gram142_run0 : Option (Grid 12) := box27034_7_gram142_run0Rows.map Grid.ofRows
private theorem box27034_7_gram142_run0_eq : (box27034_7_gram141_left.bind (run row27034Orientation.signs 3 0xb31090b6b410)) = box27034_7_gram142_run0 := by decide +kernel

private theorem box27034_7_gram142_run : box27034_7_gram141_left.bind (run row27034Orientation.signs 3 0xb31090b6b410) = box27034_7_gram142_run0 :=
  box27034_7_gram142_run0_eq

private def box27034_7_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram142_run0 0 0 0 6 (44346197587929) false).map Grid.toRows)
private def box27034_7_gram142_left : Option (Grid 12) := box27034_7_gram142_leftRows.map Grid.ofRows
private theorem box27034_7_gram142_left_eq : splitChild? row27034Orientation.signs box27034_7_gram142_run0 0 0 0 6 (44346197587929) false = box27034_7_gram142_left := by decide +kernel

private def box27034_7_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram142_run0 0 0 0 6 (44346197587929) true).map Grid.toRows)
private def box27034_7_gram142_right : Option (Grid 12) := box27034_7_gram142_rightRows.map Grid.ofRows
private theorem box27034_7_gram142_right_eq : splitChild? row27034Orientation.signs box27034_7_gram142_run0 0 0 0 6 (44346197587929) true = box27034_7_gram142_right := by decide +kernel

private def box27034_7_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram142_left.bind (run row27034Orientation.signs 7 0x309693b490b46394b96464b0b460))).map Grid.toRows)
private def box27034_7_gram143_run0 : Option (Grid 12) := box27034_7_gram143_run0Rows.map Grid.ofRows
private theorem box27034_7_gram143_run0_eq : (box27034_7_gram142_left.bind (run row27034Orientation.signs 7 0x309693b490b46394b96464b0b460)) = box27034_7_gram143_run0 := by decide +kernel

private theorem box27034_7_gram143_run : box27034_7_gram142_left.bind (run row27034Orientation.signs 7 0x309693b490b46394b96464b0b460) = box27034_7_gram143_run0 :=
  box27034_7_gram143_run0_eq

def box27034_7_gram143 : Tree 12 := .close 7 0x309693b490b46394b96464b0b460
private theorem box27034_7_gram143_checked : box27034_7_gram143.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram142_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram143_run (by decide +kernel)

private def box27034_7_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram142_right.bind (run row27034Orientation.signs 7 0x309693b490b46394b96464b0b460))).map Grid.toRows)
private def box27034_7_gram144_run0 : Option (Grid 12) := box27034_7_gram144_run0Rows.map Grid.ofRows
private theorem box27034_7_gram144_run0_eq : (box27034_7_gram142_right.bind (run row27034Orientation.signs 7 0x309693b490b46394b96464b0b460)) = box27034_7_gram144_run0 := by decide +kernel

private theorem box27034_7_gram144_run : box27034_7_gram142_right.bind (run row27034Orientation.signs 7 0x309693b490b46394b96464b0b460) = box27034_7_gram144_run0 :=
  box27034_7_gram144_run0_eq

def box27034_7_gram144 : Tree 12 := .close 7 0x309693b490b46394b96464b0b460
private theorem box27034_7_gram144_checked : box27034_7_gram144.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram142_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram144_run (by decide +kernel)

def box27034_7_gram142 : Tree 12 := .split 3 0xb31090b6b410 0 6 (44346197587929) box27034_7_gram143 box27034_7_gram144
private theorem box27034_7_gram142_checked : box27034_7_gram142.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram141_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram142_run box27034_7_gram142_left_eq box27034_7_gram142_right_eq box27034_7_gram143_checked box27034_7_gram144_checked

private def box27034_7_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram141_right.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_7_gram145_run0 : Option (Grid 12) := box27034_7_gram145_run0Rows.map Grid.ofRows
private theorem box27034_7_gram145_run0_eq : (box27034_7_gram141_right.bind (run row27034Orientation.signs 1 0xb410)) = box27034_7_gram145_run0 := by decide +kernel

private theorem box27034_7_gram145_run : box27034_7_gram141_right.bind (run row27034Orientation.signs 1 0xb410) = box27034_7_gram145_run0 :=
  box27034_7_gram145_run0_eq

private def box27034_7_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram145_run0 0 0 0 6 (44346197587929) false).map Grid.toRows)
private def box27034_7_gram145_left : Option (Grid 12) := box27034_7_gram145_leftRows.map Grid.ofRows
private theorem box27034_7_gram145_left_eq : splitChild? row27034Orientation.signs box27034_7_gram145_run0 0 0 0 6 (44346197587929) false = box27034_7_gram145_left := by decide +kernel

private def box27034_7_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram145_run0 0 0 0 6 (44346197587929) true).map Grid.toRows)
private def box27034_7_gram145_right : Option (Grid 12) := box27034_7_gram145_rightRows.map Grid.ofRows
private theorem box27034_7_gram145_right_eq : splitChild? row27034Orientation.signs box27034_7_gram145_run0 0 0 0 6 (44346197587929) true = box27034_7_gram145_right := by decide +kernel

private theorem box27034_7_gram146_run : box27034_7_gram145_left.bind (run row27034Orientation.signs 0 0x0) = box27034_7_gram145_left :=
  run_from_zero row27034Orientation.signs 0 box27034_7_gram145_left

private def box27034_7_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram145_left 0 0 4 6 (-183543774278827) false).map Grid.toRows)
private def box27034_7_gram146_left : Option (Grid 12) := box27034_7_gram146_leftRows.map Grid.ofRows
private theorem box27034_7_gram146_left_eq : splitChild? row27034Orientation.signs box27034_7_gram145_left 0 0 4 6 (-183543774278827) false = box27034_7_gram146_left := by decide +kernel

private def box27034_7_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram145_left 0 0 4 6 (-183543774278827) true).map Grid.toRows)
private def box27034_7_gram146_right : Option (Grid 12) := box27034_7_gram146_rightRows.map Grid.ofRows
private theorem box27034_7_gram146_right_eq : splitChild? row27034Orientation.signs box27034_7_gram145_left 0 0 4 6 (-183543774278827) true = box27034_7_gram146_right := by decide +kernel

private def box27034_7_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram146_left.bind (run row27034Orientation.signs 3 0x64b0b460b496))).map Grid.toRows)
private def box27034_7_gram147_run0 : Option (Grid 12) := box27034_7_gram147_run0Rows.map Grid.ofRows
private theorem box27034_7_gram147_run0_eq : (box27034_7_gram146_left.bind (run row27034Orientation.signs 3 0x64b0b460b496)) = box27034_7_gram147_run0 := by decide +kernel

private theorem box27034_7_gram147_run : box27034_7_gram146_left.bind (run row27034Orientation.signs 3 0x64b0b460b496) = box27034_7_gram147_run0 :=
  box27034_7_gram147_run0_eq

def box27034_7_gram147 : Tree 12 := .close 3 0x64b0b460b496
private theorem box27034_7_gram147_checked : box27034_7_gram147.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram146_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram147_run (by decide +kernel)

private def box27034_7_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram146_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_7_gram148_run0 : Option (Grid 12) := box27034_7_gram148_run0Rows.map Grid.ofRows
private theorem box27034_7_gram148_run0_eq : (box27034_7_gram146_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_7_gram148_run0 := by decide +kernel

private theorem box27034_7_gram148_run : box27034_7_gram146_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_7_gram148_run0 :=
  box27034_7_gram148_run0_eq

def box27034_7_gram148 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_7_gram148_checked : box27034_7_gram148.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram146_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram148_run (by decide +kernel)

def box27034_7_gram146 : Tree 12 := .split 0 0x0 4 6 (-183543774278827) box27034_7_gram147 box27034_7_gram148
private theorem box27034_7_gram146_checked : box27034_7_gram146.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram145_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram146_run box27034_7_gram146_left_eq box27034_7_gram146_right_eq box27034_7_gram147_checked box27034_7_gram148_checked

private theorem box27034_7_gram149_run : box27034_7_gram145_right.bind (run row27034Orientation.signs 0 0x0) = box27034_7_gram145_right :=
  run_from_zero row27034Orientation.signs 0 box27034_7_gram145_right

private def box27034_7_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram145_right 0 0 4 6 (-183543774278827) false).map Grid.toRows)
private def box27034_7_gram149_left : Option (Grid 12) := box27034_7_gram149_leftRows.map Grid.ofRows
private theorem box27034_7_gram149_left_eq : splitChild? row27034Orientation.signs box27034_7_gram145_right 0 0 4 6 (-183543774278827) false = box27034_7_gram149_left := by decide +kernel

private def box27034_7_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram145_right 0 0 4 6 (-183543774278827) true).map Grid.toRows)
private def box27034_7_gram149_right : Option (Grid 12) := box27034_7_gram149_rightRows.map Grid.ofRows
private theorem box27034_7_gram149_right_eq : splitChild? row27034Orientation.signs box27034_7_gram145_right 0 0 4 6 (-183543774278827) true = box27034_7_gram149_right := by decide +kernel

private def box27034_7_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram149_left.bind (run row27034Orientation.signs 3 0x64b0b460b496))).map Grid.toRows)
private def box27034_7_gram150_run0 : Option (Grid 12) := box27034_7_gram150_run0Rows.map Grid.ofRows
private theorem box27034_7_gram150_run0_eq : (box27034_7_gram149_left.bind (run row27034Orientation.signs 3 0x64b0b460b496)) = box27034_7_gram150_run0 := by decide +kernel

private theorem box27034_7_gram150_run : box27034_7_gram149_left.bind (run row27034Orientation.signs 3 0x64b0b460b496) = box27034_7_gram150_run0 :=
  box27034_7_gram150_run0_eq

def box27034_7_gram150 : Tree 12 := .close 3 0x64b0b460b496
private theorem box27034_7_gram150_checked : box27034_7_gram150.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram149_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram150_run (by decide +kernel)

private def box27034_7_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram149_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_7_gram151_run0 : Option (Grid 12) := box27034_7_gram151_run0Rows.map Grid.ofRows
private theorem box27034_7_gram151_run0_eq : (box27034_7_gram149_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_7_gram151_run0 := by decide +kernel

private theorem box27034_7_gram151_run : box27034_7_gram149_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_7_gram151_run0 :=
  box27034_7_gram151_run0_eq

def box27034_7_gram151 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_7_gram151_checked : box27034_7_gram151.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram149_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram151_run (by decide +kernel)

def box27034_7_gram149 : Tree 12 := .split 0 0x0 4 6 (-183543774278827) box27034_7_gram150 box27034_7_gram151
private theorem box27034_7_gram149_checked : box27034_7_gram149.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram145_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram149_run box27034_7_gram149_left_eq box27034_7_gram149_right_eq box27034_7_gram150_checked box27034_7_gram151_checked

def box27034_7_gram145 : Tree 12 := .split 1 0xb410 0 6 (44346197587929) box27034_7_gram146 box27034_7_gram149
private theorem box27034_7_gram145_checked : box27034_7_gram145.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram141_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram145_run box27034_7_gram145_left_eq box27034_7_gram145_right_eq box27034_7_gram146_checked box27034_7_gram149_checked

def box27034_7_gram141 : Tree 12 := .split 1 0xb496 0 11 (88742881504401) box27034_7_gram142 box27034_7_gram145
private theorem box27034_7_gram141_checked : box27034_7_gram141.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram140_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram141_run box27034_7_gram141_left_eq box27034_7_gram141_right_eq box27034_7_gram142_checked box27034_7_gram145_checked

private theorem box27034_7_gram152_run : box27034_7_gram140_right.bind (run row27034Orientation.signs 0 0x0) = box27034_7_gram140_right :=
  run_from_zero row27034Orientation.signs 0 box27034_7_gram140_right

private def box27034_7_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram140_right 0 0 0 11 (88742881504401) false).map Grid.toRows)
private def box27034_7_gram152_left : Option (Grid 12) := box27034_7_gram152_leftRows.map Grid.ofRows
private theorem box27034_7_gram152_left_eq : splitChild? row27034Orientation.signs box27034_7_gram140_right 0 0 0 11 (88742881504401) false = box27034_7_gram152_left := by decide +kernel

private def box27034_7_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram140_right 0 0 0 11 (88742881504401) true).map Grid.toRows)
private def box27034_7_gram152_right : Option (Grid 12) := box27034_7_gram152_rightRows.map Grid.ofRows
private theorem box27034_7_gram152_right_eq : splitChild? row27034Orientation.signs box27034_7_gram140_right 0 0 0 11 (88742881504401) true = box27034_7_gram152_right := by decide +kernel

private def box27034_7_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram152_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_7_gram153_run0 : Option (Grid 12) := box27034_7_gram153_run0Rows.map Grid.ofRows
private theorem box27034_7_gram153_run0_eq : (box27034_7_gram152_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_7_gram153_run0 := by decide +kernel

private theorem box27034_7_gram153_run : box27034_7_gram152_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_7_gram153_run0 :=
  box27034_7_gram153_run0_eq

private def box27034_7_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram153_run0 0 0 0 6 (44346197587929) false).map Grid.toRows)
private def box27034_7_gram153_left : Option (Grid 12) := box27034_7_gram153_leftRows.map Grid.ofRows
private theorem box27034_7_gram153_left_eq : splitChild? row27034Orientation.signs box27034_7_gram153_run0 0 0 0 6 (44346197587929) false = box27034_7_gram153_left := by decide +kernel

private def box27034_7_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram153_run0 0 0 0 6 (44346197587929) true).map Grid.toRows)
private def box27034_7_gram153_right : Option (Grid 12) := box27034_7_gram153_rightRows.map Grid.ofRows
private theorem box27034_7_gram153_right_eq : splitChild? row27034Orientation.signs box27034_7_gram153_run0 0 0 0 6 (44346197587929) true = box27034_7_gram153_right := by decide +kernel

private def box27034_7_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram153_left.bind (run row27034Orientation.signs 3 0xb49664b0b460))).map Grid.toRows)
private def box27034_7_gram154_run0 : Option (Grid 12) := box27034_7_gram154_run0Rows.map Grid.ofRows
private theorem box27034_7_gram154_run0_eq : (box27034_7_gram153_left.bind (run row27034Orientation.signs 3 0xb49664b0b460)) = box27034_7_gram154_run0 := by decide +kernel

private theorem box27034_7_gram154_run : box27034_7_gram153_left.bind (run row27034Orientation.signs 3 0xb49664b0b460) = box27034_7_gram154_run0 :=
  box27034_7_gram154_run0_eq

def box27034_7_gram154 : Tree 12 := .close 3 0xb49664b0b460
private theorem box27034_7_gram154_checked : box27034_7_gram154.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram153_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram154_run (by decide +kernel)

private def box27034_7_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram153_right.bind (run row27034Orientation.signs 3 0xb49664b0b460))).map Grid.toRows)
private def box27034_7_gram155_run0 : Option (Grid 12) := box27034_7_gram155_run0Rows.map Grid.ofRows
private theorem box27034_7_gram155_run0_eq : (box27034_7_gram153_right.bind (run row27034Orientation.signs 3 0xb49664b0b460)) = box27034_7_gram155_run0 := by decide +kernel

private theorem box27034_7_gram155_run : box27034_7_gram153_right.bind (run row27034Orientation.signs 3 0xb49664b0b460) = box27034_7_gram155_run0 :=
  box27034_7_gram155_run0_eq

def box27034_7_gram155 : Tree 12 := .close 3 0xb49664b0b460
private theorem box27034_7_gram155_checked : box27034_7_gram155.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram153_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram155_run (by decide +kernel)

def box27034_7_gram153 : Tree 12 := .split 1 0xb410 0 6 (44346197587929) box27034_7_gram154 box27034_7_gram155
private theorem box27034_7_gram153_checked : box27034_7_gram153.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram152_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram153_run box27034_7_gram153_left_eq box27034_7_gram153_right_eq box27034_7_gram154_checked box27034_7_gram155_checked

private def box27034_7_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram152_right.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_7_gram156_run0 : Option (Grid 12) := box27034_7_gram156_run0Rows.map Grid.ofRows
private theorem box27034_7_gram156_run0_eq : (box27034_7_gram152_right.bind (run row27034Orientation.signs 1 0xb410)) = box27034_7_gram156_run0 := by decide +kernel

private theorem box27034_7_gram156_run : box27034_7_gram152_right.bind (run row27034Orientation.signs 1 0xb410) = box27034_7_gram156_run0 :=
  box27034_7_gram156_run0_eq

private def box27034_7_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram156_run0 0 0 0 6 (44346197587929) false).map Grid.toRows)
private def box27034_7_gram156_left : Option (Grid 12) := box27034_7_gram156_leftRows.map Grid.ofRows
private theorem box27034_7_gram156_left_eq : splitChild? row27034Orientation.signs box27034_7_gram156_run0 0 0 0 6 (44346197587929) false = box27034_7_gram156_left := by decide +kernel

private def box27034_7_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram156_run0 0 0 0 6 (44346197587929) true).map Grid.toRows)
private def box27034_7_gram156_right : Option (Grid 12) := box27034_7_gram156_rightRows.map Grid.ofRows
private theorem box27034_7_gram156_right_eq : splitChild? row27034Orientation.signs box27034_7_gram156_run0 0 0 0 6 (44346197587929) true = box27034_7_gram156_right := by decide +kernel

private def box27034_7_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram156_left.bind (run row27034Orientation.signs 16 0xb460b450541050b6504165b0546050b6504365b054605043546065b050b665b0))).map Grid.toRows)
private def box27034_7_gram157_run0 : Option (Grid 12) := box27034_7_gram157_run0Rows.map Grid.ofRows
private theorem box27034_7_gram157_run0_eq : (box27034_7_gram156_left.bind (run row27034Orientation.signs 16 0xb460b450541050b6504165b0546050b6504365b054605043546065b050b665b0)) = box27034_7_gram157_run0 := by decide +kernel

private theorem box27034_7_gram157_run : box27034_7_gram156_left.bind (run row27034Orientation.signs 16 0xb460b450541050b6504165b0546050b6504365b054605043546065b050b665b0) = box27034_7_gram157_run0 :=
  box27034_7_gram157_run0_eq

def box27034_7_gram157 : Tree 12 := .close 16 0xb460b450541050b6504165b0546050b6504365b054605043546065b050b665b0
private theorem box27034_7_gram157_checked : box27034_7_gram157.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram156_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram157_run (by decide +kernel)

private theorem box27034_7_gram158_run : box27034_7_gram156_right.bind (run row27034Orientation.signs 0 0x0) = box27034_7_gram156_right :=
  run_from_zero row27034Orientation.signs 0 box27034_7_gram156_right

private def box27034_7_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram156_right 0 0 4 6 (-137144582048528) false).map Grid.toRows)
private def box27034_7_gram158_left : Option (Grid 12) := box27034_7_gram158_leftRows.map Grid.ofRows
private theorem box27034_7_gram158_left_eq : splitChild? row27034Orientation.signs box27034_7_gram156_right 0 0 4 6 (-137144582048528) false = box27034_7_gram158_left := by decide +kernel

private def box27034_7_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram156_right 0 0 4 6 (-137144582048528) true).map Grid.toRows)
private def box27034_7_gram158_right : Option (Grid 12) := box27034_7_gram158_rightRows.map Grid.ofRows
private theorem box27034_7_gram158_right_eq : splitChild? row27034Orientation.signs box27034_7_gram156_right 0 0 4 6 (-137144582048528) true = box27034_7_gram158_right := by decide +kernel

private def box27034_7_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram158_left.bind (run row27034Orientation.signs 3 0x64b0b460b496))).map Grid.toRows)
private def box27034_7_gram159_run0 : Option (Grid 12) := box27034_7_gram159_run0Rows.map Grid.ofRows
private theorem box27034_7_gram159_run0_eq : (box27034_7_gram158_left.bind (run row27034Orientation.signs 3 0x64b0b460b496)) = box27034_7_gram159_run0 := by decide +kernel

private theorem box27034_7_gram159_run : box27034_7_gram158_left.bind (run row27034Orientation.signs 3 0x64b0b460b496) = box27034_7_gram159_run0 :=
  box27034_7_gram159_run0_eq

def box27034_7_gram159 : Tree 12 := .close 3 0x64b0b460b496
private theorem box27034_7_gram159_checked : box27034_7_gram159.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram158_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram159_run (by decide +kernel)

private def box27034_7_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram158_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_7_gram160_run0 : Option (Grid 12) := box27034_7_gram160_run0Rows.map Grid.ofRows
private theorem box27034_7_gram160_run0_eq : (box27034_7_gram158_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_7_gram160_run0 := by decide +kernel

private theorem box27034_7_gram160_run : box27034_7_gram158_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_7_gram160_run0 :=
  box27034_7_gram160_run0_eq

def box27034_7_gram160 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_7_gram160_checked : box27034_7_gram160.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram158_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram160_run (by decide +kernel)

def box27034_7_gram158 : Tree 12 := .split 0 0x0 4 6 (-137144582048528) box27034_7_gram159 box27034_7_gram160
private theorem box27034_7_gram158_checked : box27034_7_gram158.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram156_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram158_run box27034_7_gram158_left_eq box27034_7_gram158_right_eq box27034_7_gram159_checked box27034_7_gram160_checked

def box27034_7_gram156 : Tree 12 := .split 1 0xb410 0 6 (44346197587929) box27034_7_gram157 box27034_7_gram158
private theorem box27034_7_gram156_checked : box27034_7_gram156.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram152_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram156_run box27034_7_gram156_left_eq box27034_7_gram156_right_eq box27034_7_gram157_checked box27034_7_gram158_checked

def box27034_7_gram152 : Tree 12 := .split 0 0x0 0 11 (88742881504401) box27034_7_gram153 box27034_7_gram156
private theorem box27034_7_gram152_checked : box27034_7_gram152.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram140_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram152_run box27034_7_gram152_left_eq box27034_7_gram152_right_eq box27034_7_gram153_checked box27034_7_gram156_checked

def box27034_7_gram140 : Tree 12 := .split 0 0x0 4 6 (-160344178163677) box27034_7_gram141 box27034_7_gram152
private theorem box27034_7_gram140_checked : box27034_7_gram140.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram139_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram140_run box27034_7_gram140_left_eq box27034_7_gram140_right_eq box27034_7_gram141_checked box27034_7_gram152_checked

private def box27034_7_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram139_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_7_gram161_run0 : Option (Grid 12) := box27034_7_gram161_run0Rows.map Grid.ofRows
private theorem box27034_7_gram161_run0_eq : (box27034_7_gram139_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_7_gram161_run0 := by decide +kernel

private theorem box27034_7_gram161_run : box27034_7_gram139_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_7_gram161_run0 :=
  box27034_7_gram161_run0_eq

private def box27034_7_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram161_run0 0 0 4 6 (-160344178163677) false).map Grid.toRows)
private def box27034_7_gram161_left : Option (Grid 12) := box27034_7_gram161_leftRows.map Grid.ofRows
private theorem box27034_7_gram161_left_eq : splitChild? row27034Orientation.signs box27034_7_gram161_run0 0 0 4 6 (-160344178163677) false = box27034_7_gram161_left := by decide +kernel

private def box27034_7_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram161_run0 0 0 4 6 (-160344178163677) true).map Grid.toRows)
private def box27034_7_gram161_right : Option (Grid 12) := box27034_7_gram161_rightRows.map Grid.ofRows
private theorem box27034_7_gram161_right_eq : splitChild? row27034Orientation.signs box27034_7_gram161_run0 0 0 4 6 (-160344178163677) true = box27034_7_gram161_right := by decide +kernel

private def box27034_7_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram161_left.bind (run row27034Orientation.signs 3 0xb49642966394))).map Grid.toRows)
private def box27034_7_gram162_run0 : Option (Grid 12) := box27034_7_gram162_run0Rows.map Grid.ofRows
private theorem box27034_7_gram162_run0_eq : (box27034_7_gram161_left.bind (run row27034Orientation.signs 3 0xb49642966394)) = box27034_7_gram162_run0 := by decide +kernel

private theorem box27034_7_gram162_run : box27034_7_gram161_left.bind (run row27034Orientation.signs 3 0xb49642966394) = box27034_7_gram162_run0 :=
  box27034_7_gram162_run0_eq

private def box27034_7_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram162_run0 0 0 0 11 (88742881504401) false).map Grid.toRows)
private def box27034_7_gram162_left : Option (Grid 12) := box27034_7_gram162_leftRows.map Grid.ofRows
private theorem box27034_7_gram162_left_eq : splitChild? row27034Orientation.signs box27034_7_gram162_run0 0 0 0 11 (88742881504401) false = box27034_7_gram162_left := by decide +kernel

private def box27034_7_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram162_run0 0 0 0 11 (88742881504401) true).map Grid.toRows)
private def box27034_7_gram162_right : Option (Grid 12) := box27034_7_gram162_rightRows.map Grid.ofRows
private theorem box27034_7_gram162_right_eq : splitChild? row27034Orientation.signs box27034_7_gram162_run0 0 0 0 11 (88742881504401) true = box27034_7_gram162_right := by decide +kernel

private def box27034_7_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram162_left.bind (run row27034Orientation.signs 2 0xb140b410))).map Grid.toRows)
private def box27034_7_gram163_run0 : Option (Grid 12) := box27034_7_gram163_run0Rows.map Grid.ofRows
private theorem box27034_7_gram163_run0_eq : (box27034_7_gram162_left.bind (run row27034Orientation.signs 2 0xb140b410)) = box27034_7_gram163_run0 := by decide +kernel

private theorem box27034_7_gram163_run : box27034_7_gram162_left.bind (run row27034Orientation.signs 2 0xb140b410) = box27034_7_gram163_run0 :=
  box27034_7_gram163_run0_eq

private def box27034_7_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram163_run0 0 0 0 6 (90745389818228) false).map Grid.toRows)
private def box27034_7_gram163_left : Option (Grid 12) := box27034_7_gram163_leftRows.map Grid.ofRows
private theorem box27034_7_gram163_left_eq : splitChild? row27034Orientation.signs box27034_7_gram163_run0 0 0 0 6 (90745389818228) false = box27034_7_gram163_left := by decide +kernel

private def box27034_7_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram163_run0 0 0 0 6 (90745389818228) true).map Grid.toRows)
private def box27034_7_gram163_right : Option (Grid 12) := box27034_7_gram163_rightRows.map Grid.ofRows
private theorem box27034_7_gram163_right_eq : splitChild? row27034Orientation.signs box27034_7_gram163_run0 0 0 0 6 (90745389818228) true = box27034_7_gram163_right := by decide +kernel

private def box27034_7_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram163_left.bind (run row27034Orientation.signs 3 0x904393646340))).map Grid.toRows)
private def box27034_7_gram164_run0 : Option (Grid 12) := box27034_7_gram164_run0Rows.map Grid.ofRows
private theorem box27034_7_gram164_run0_eq : (box27034_7_gram163_left.bind (run row27034Orientation.signs 3 0x904393646340)) = box27034_7_gram164_run0 := by decide +kernel

private theorem box27034_7_gram164_run : box27034_7_gram163_left.bind (run row27034Orientation.signs 3 0x904393646340) = box27034_7_gram164_run0 :=
  box27034_7_gram164_run0_eq

private def box27034_7_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram164_run0 0 0 4 6 (-183543774278827) false).map Grid.toRows)
private def box27034_7_gram164_left : Option (Grid 12) := box27034_7_gram164_leftRows.map Grid.ofRows
private theorem box27034_7_gram164_left_eq : splitChild? row27034Orientation.signs box27034_7_gram164_run0 0 0 4 6 (-183543774278827) false = box27034_7_gram164_left := by decide +kernel

private def box27034_7_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram164_run0 0 0 4 6 (-183543774278827) true).map Grid.toRows)
private def box27034_7_gram164_right : Option (Grid 12) := box27034_7_gram164_rightRows.map Grid.ofRows
private theorem box27034_7_gram164_right_eq : splitChild? row27034Orientation.signs box27034_7_gram164_run0 0 0 4 6 (-183543774278827) true = box27034_7_gram164_right := by decide +kernel

private def box27034_7_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram164_left.bind (run row27034Orientation.signs 5 0xb94090b6b496b964b460))).map Grid.toRows)
private def box27034_7_gram165_run0 : Option (Grid 12) := box27034_7_gram165_run0Rows.map Grid.ofRows
private theorem box27034_7_gram165_run0_eq : (box27034_7_gram164_left.bind (run row27034Orientation.signs 5 0xb94090b6b496b964b460)) = box27034_7_gram165_run0 := by decide +kernel

private theorem box27034_7_gram165_run : box27034_7_gram164_left.bind (run row27034Orientation.signs 5 0xb94090b6b496b964b460) = box27034_7_gram165_run0 :=
  box27034_7_gram165_run0_eq

def box27034_7_gram165 : Tree 12 := .close 5 0xb94090b6b496b964b460
private theorem box27034_7_gram165_checked : box27034_7_gram165.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram164_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram165_run (by decide +kernel)

private def box27034_7_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram164_right.bind (run row27034Orientation.signs 2 0xb064b460))).map Grid.toRows)
private def box27034_7_gram166_run0 : Option (Grid 12) := box27034_7_gram166_run0Rows.map Grid.ofRows
private theorem box27034_7_gram166_run0_eq : (box27034_7_gram164_right.bind (run row27034Orientation.signs 2 0xb064b460)) = box27034_7_gram166_run0 := by decide +kernel

private theorem box27034_7_gram166_run : box27034_7_gram164_right.bind (run row27034Orientation.signs 2 0xb064b460) = box27034_7_gram166_run0 :=
  box27034_7_gram166_run0_eq

def box27034_7_gram166 : Tree 12 := .close 2 0xb064b460
private theorem box27034_7_gram166_checked : box27034_7_gram166.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram164_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram166_run (by decide +kernel)

def box27034_7_gram164 : Tree 12 := .split 3 0x904393646340 4 6 (-183543774278827) box27034_7_gram165 box27034_7_gram166
private theorem box27034_7_gram164_checked : box27034_7_gram164.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram163_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram164_run box27034_7_gram164_left_eq box27034_7_gram164_right_eq box27034_7_gram165_checked box27034_7_gram166_checked

private def box27034_7_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram163_right.bind (run row27034Orientation.signs 4 0x321090b621b0b260))).map Grid.toRows)
private def box27034_7_gram167_run0 : Option (Grid 12) := box27034_7_gram167_run0Rows.map Grid.ofRows
private theorem box27034_7_gram167_run0_eq : (box27034_7_gram163_right.bind (run row27034Orientation.signs 4 0x321090b621b0b260)) = box27034_7_gram167_run0 := by decide +kernel

private theorem box27034_7_gram167_run : box27034_7_gram163_right.bind (run row27034Orientation.signs 4 0x321090b621b0b260) = box27034_7_gram167_run0 :=
  box27034_7_gram167_run0_eq

private def box27034_7_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram167_run0 0 0 4 6 (-183543774278827) false).map Grid.toRows)
private def box27034_7_gram167_left : Option (Grid 12) := box27034_7_gram167_leftRows.map Grid.ofRows
private theorem box27034_7_gram167_left_eq : splitChild? row27034Orientation.signs box27034_7_gram167_run0 0 0 4 6 (-183543774278827) false = box27034_7_gram167_left := by decide +kernel

private def box27034_7_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram167_run0 0 0 4 6 (-183543774278827) true).map Grid.toRows)
private def box27034_7_gram167_right : Option (Grid 12) := box27034_7_gram167_rightRows.map Grid.ofRows
private theorem box27034_7_gram167_right_eq : splitChild? row27034Orientation.signs box27034_7_gram167_run0 0 0 4 6 (-183543774278827) true = box27034_7_gram167_right := by decide +kernel

private def box27034_7_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram167_left.bind (run row27034Orientation.signs 13 0x6240429692b3b9634260b3109364423121b06340b140b4966394))).map Grid.toRows)
private def box27034_7_gram168_run0 : Option (Grid 12) := box27034_7_gram168_run0Rows.map Grid.ofRows
private theorem box27034_7_gram168_run0_eq : (box27034_7_gram167_left.bind (run row27034Orientation.signs 13 0x6240429692b3b9634260b3109364423121b06340b140b4966394)) = box27034_7_gram168_run0 := by decide +kernel

private theorem box27034_7_gram168_run : box27034_7_gram167_left.bind (run row27034Orientation.signs 13 0x6240429692b3b9634260b3109364423121b06340b140b4966394) = box27034_7_gram168_run0 :=
  box27034_7_gram168_run0_eq

def box27034_7_gram168 : Tree 12 := .close 13 0x6240429692b3b9634260b3109364423121b06340b140b4966394
private theorem box27034_7_gram168_checked : box27034_7_gram168.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram167_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram168_run (by decide +kernel)

private def box27034_7_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram167_right.bind (run row27034Orientation.signs 3 0xb094b964b460))).map Grid.toRows)
private def box27034_7_gram169_run0 : Option (Grid 12) := box27034_7_gram169_run0Rows.map Grid.ofRows
private theorem box27034_7_gram169_run0_eq : (box27034_7_gram167_right.bind (run row27034Orientation.signs 3 0xb094b964b460)) = box27034_7_gram169_run0 := by decide +kernel

private theorem box27034_7_gram169_run : box27034_7_gram167_right.bind (run row27034Orientation.signs 3 0xb094b964b460) = box27034_7_gram169_run0 :=
  box27034_7_gram169_run0_eq

def box27034_7_gram169 : Tree 12 := .close 3 0xb094b964b460
private theorem box27034_7_gram169_checked : box27034_7_gram169.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram167_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram169_run (by decide +kernel)

def box27034_7_gram167 : Tree 12 := .split 4 0x321090b621b0b260 4 6 (-183543774278827) box27034_7_gram168 box27034_7_gram169
private theorem box27034_7_gram167_checked : box27034_7_gram167.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram163_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram167_run box27034_7_gram167_left_eq box27034_7_gram167_right_eq box27034_7_gram168_checked box27034_7_gram169_checked

def box27034_7_gram163 : Tree 12 := .split 2 0xb140b410 0 6 (90745389818228) box27034_7_gram164 box27034_7_gram167
private theorem box27034_7_gram163_checked : box27034_7_gram163.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram162_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram163_run box27034_7_gram163_left_eq box27034_7_gram163_right_eq box27034_7_gram164_checked box27034_7_gram167_checked

private def box27034_7_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram162_right.bind (run row27034Orientation.signs 3 0xb140b410b310))).map Grid.toRows)
private def box27034_7_gram170_run0 : Option (Grid 12) := box27034_7_gram170_run0Rows.map Grid.ofRows
private theorem box27034_7_gram170_run0_eq : (box27034_7_gram162_right.bind (run row27034Orientation.signs 3 0xb140b410b310)) = box27034_7_gram170_run0 := by decide +kernel

private theorem box27034_7_gram170_run : box27034_7_gram162_right.bind (run row27034Orientation.signs 3 0xb140b410b310) = box27034_7_gram170_run0 :=
  box27034_7_gram170_run0_eq

private def box27034_7_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram170_run0 0 0 0 6 (90745389818228) false).map Grid.toRows)
private def box27034_7_gram170_left : Option (Grid 12) := box27034_7_gram170_leftRows.map Grid.ofRows
private theorem box27034_7_gram170_left_eq : splitChild? row27034Orientation.signs box27034_7_gram170_run0 0 0 0 6 (90745389818228) false = box27034_7_gram170_left := by decide +kernel

private def box27034_7_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram170_run0 0 0 0 6 (90745389818228) true).map Grid.toRows)
private def box27034_7_gram170_right : Option (Grid 12) := box27034_7_gram170_rightRows.map Grid.ofRows
private theorem box27034_7_gram170_right_eq : splitChild? row27034Orientation.signs box27034_7_gram170_run0 0 0 0 6 (90745389818228) true = box27034_7_gram170_right := by decide +kernel

private theorem box27034_7_gram171_run : box27034_7_gram170_left.bind (run row27034Orientation.signs 0 0x0) = box27034_7_gram170_left :=
  run_from_zero row27034Orientation.signs 0 box27034_7_gram170_left

private def box27034_7_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram170_left 0 0 4 6 (-183543774278827) false).map Grid.toRows)
private def box27034_7_gram171_left : Option (Grid 12) := box27034_7_gram171_leftRows.map Grid.ofRows
private theorem box27034_7_gram171_left_eq : splitChild? row27034Orientation.signs box27034_7_gram170_left 0 0 4 6 (-183543774278827) false = box27034_7_gram171_left := by decide +kernel

private def box27034_7_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram170_left 0 0 4 6 (-183543774278827) true).map Grid.toRows)
private def box27034_7_gram171_right : Option (Grid 12) := box27034_7_gram171_rightRows.map Grid.ofRows
private theorem box27034_7_gram171_right_eq : splitChild? row27034Orientation.signs box27034_7_gram170_left 0 0 4 6 (-183543774278827) true = box27034_7_gram171_right := by decide +kernel

private def box27034_7_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram171_left.bind (run row27034Orientation.signs 9 0x9064904390b6b9649364b4636340b4966394))).map Grid.toRows)
private def box27034_7_gram172_run0 : Option (Grid 12) := box27034_7_gram172_run0Rows.map Grid.ofRows
private theorem box27034_7_gram172_run0_eq : (box27034_7_gram171_left.bind (run row27034Orientation.signs 9 0x9064904390b6b9649364b4636340b4966394)) = box27034_7_gram172_run0 := by decide +kernel

private theorem box27034_7_gram172_run : box27034_7_gram171_left.bind (run row27034Orientation.signs 9 0x9064904390b6b9649364b4636340b4966394) = box27034_7_gram172_run0 :=
  box27034_7_gram172_run0_eq

def box27034_7_gram172 : Tree 12 := .close 9 0x9064904390b6b9649364b4636340b4966394
private theorem box27034_7_gram172_checked : box27034_7_gram172.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram171_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram172_run (by decide +kernel)

private def box27034_7_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram171_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_7_gram173_run0 : Option (Grid 12) := box27034_7_gram173_run0Rows.map Grid.ofRows
private theorem box27034_7_gram173_run0_eq : (box27034_7_gram171_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_7_gram173_run0 := by decide +kernel

private theorem box27034_7_gram173_run : box27034_7_gram171_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_7_gram173_run0 :=
  box27034_7_gram173_run0_eq

def box27034_7_gram173 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_7_gram173_checked : box27034_7_gram173.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram171_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram173_run (by decide +kernel)

def box27034_7_gram171 : Tree 12 := .split 0 0x0 4 6 (-183543774278827) box27034_7_gram172 box27034_7_gram173
private theorem box27034_7_gram171_checked : box27034_7_gram171.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram170_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram171_run box27034_7_gram171_left_eq box27034_7_gram171_right_eq box27034_7_gram172_checked box27034_7_gram173_checked

private def box27034_7_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram170_right.bind (run row27034Orientation.signs 4 0x4231321021b0b260))).map Grid.toRows)
private def box27034_7_gram174_run0 : Option (Grid 12) := box27034_7_gram174_run0Rows.map Grid.ofRows
private theorem box27034_7_gram174_run0_eq : (box27034_7_gram170_right.bind (run row27034Orientation.signs 4 0x4231321021b0b260)) = box27034_7_gram174_run0 := by decide +kernel

private theorem box27034_7_gram174_run : box27034_7_gram170_right.bind (run row27034Orientation.signs 4 0x4231321021b0b260) = box27034_7_gram174_run0 :=
  box27034_7_gram174_run0_eq

private def box27034_7_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram174_run0 0 0 4 6 (-183543774278827) false).map Grid.toRows)
private def box27034_7_gram174_left : Option (Grid 12) := box27034_7_gram174_leftRows.map Grid.ofRows
private theorem box27034_7_gram174_left_eq : splitChild? row27034Orientation.signs box27034_7_gram174_run0 0 0 4 6 (-183543774278827) false = box27034_7_gram174_left := by decide +kernel

private def box27034_7_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram174_run0 0 0 4 6 (-183543774278827) true).map Grid.toRows)
private def box27034_7_gram174_right : Option (Grid 12) := box27034_7_gram174_rightRows.map Grid.ofRows
private theorem box27034_7_gram174_right_eq : splitChild? row27034Orientation.signs box27034_7_gram174_run0 0 0 4 6 (-183543774278827) true = box27034_7_gram174_right := by decide +kernel

private def box27034_7_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram174_left.bind (run row27034Orientation.signs 12 0x6420429692b3b9633210936421b06340b140b49663944260))).map Grid.toRows)
private def box27034_7_gram175_run0 : Option (Grid 12) := box27034_7_gram175_run0Rows.map Grid.ofRows
private theorem box27034_7_gram175_run0_eq : (box27034_7_gram174_left.bind (run row27034Orientation.signs 12 0x6420429692b3b9633210936421b06340b140b49663944260)) = box27034_7_gram175_run0 := by decide +kernel

private theorem box27034_7_gram175_run : box27034_7_gram174_left.bind (run row27034Orientation.signs 12 0x6420429692b3b9633210936421b06340b140b49663944260) = box27034_7_gram175_run0 :=
  box27034_7_gram175_run0_eq

def box27034_7_gram175 : Tree 12 := .close 12 0x6420429692b3b9633210936421b06340b140b49663944260
private theorem box27034_7_gram175_checked : box27034_7_gram175.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram174_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram175_run (by decide +kernel)

private def box27034_7_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram174_right.bind (run row27034Orientation.signs 10 0x9064904364b0b46090b6b9649364b064b4636340))).map Grid.toRows)
private def box27034_7_gram176_run0 : Option (Grid 12) := box27034_7_gram176_run0Rows.map Grid.ofRows
private theorem box27034_7_gram176_run0_eq : (box27034_7_gram174_right.bind (run row27034Orientation.signs 10 0x9064904364b0b46090b6b9649364b064b4636340)) = box27034_7_gram176_run0 := by decide +kernel

private theorem box27034_7_gram176_run : box27034_7_gram174_right.bind (run row27034Orientation.signs 10 0x9064904364b0b46090b6b9649364b064b4636340) = box27034_7_gram176_run0 :=
  box27034_7_gram176_run0_eq

def box27034_7_gram176 : Tree 12 := .close 10 0x9064904364b0b46090b6b9649364b064b4636340
private theorem box27034_7_gram176_checked : box27034_7_gram176.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram174_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram176_run (by decide +kernel)

def box27034_7_gram174 : Tree 12 := .split 4 0x4231321021b0b260 4 6 (-183543774278827) box27034_7_gram175 box27034_7_gram176
private theorem box27034_7_gram174_checked : box27034_7_gram174.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram170_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram174_run box27034_7_gram174_left_eq box27034_7_gram174_right_eq box27034_7_gram175_checked box27034_7_gram176_checked

def box27034_7_gram170 : Tree 12 := .split 3 0xb140b410b310 0 6 (90745389818228) box27034_7_gram171 box27034_7_gram174
private theorem box27034_7_gram170_checked : box27034_7_gram170.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram162_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram170_run box27034_7_gram170_left_eq box27034_7_gram170_right_eq box27034_7_gram171_checked box27034_7_gram174_checked

def box27034_7_gram162 : Tree 12 := .split 3 0xb49642966394 0 11 (88742881504401) box27034_7_gram163 box27034_7_gram170
private theorem box27034_7_gram162_checked : box27034_7_gram162.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram161_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram162_run box27034_7_gram162_left_eq box27034_7_gram162_right_eq box27034_7_gram163_checked box27034_7_gram170_checked

private theorem box27034_7_gram177_run : box27034_7_gram161_right.bind (run row27034Orientation.signs 0 0x0) = box27034_7_gram161_right :=
  run_from_zero row27034Orientation.signs 0 box27034_7_gram161_right

private def box27034_7_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram161_right 0 0 0 11 (88742881504401) false).map Grid.toRows)
private def box27034_7_gram177_left : Option (Grid 12) := box27034_7_gram177_leftRows.map Grid.ofRows
private theorem box27034_7_gram177_left_eq : splitChild? row27034Orientation.signs box27034_7_gram161_right 0 0 0 11 (88742881504401) false = box27034_7_gram177_left := by decide +kernel

private def box27034_7_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram161_right 0 0 0 11 (88742881504401) true).map Grid.toRows)
private def box27034_7_gram177_right : Option (Grid 12) := box27034_7_gram177_rightRows.map Grid.ofRows
private theorem box27034_7_gram177_right_eq : splitChild? row27034Orientation.signs box27034_7_gram161_right 0 0 0 11 (88742881504401) true = box27034_7_gram177_right := by decide +kernel

private def box27034_7_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram177_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_7_gram178_run0 : Option (Grid 12) := box27034_7_gram178_run0Rows.map Grid.ofRows
private theorem box27034_7_gram178_run0_eq : (box27034_7_gram177_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_7_gram178_run0 := by decide +kernel

private theorem box27034_7_gram178_run : box27034_7_gram177_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_7_gram178_run0 :=
  box27034_7_gram178_run0_eq

private def box27034_7_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram178_run0 0 0 0 6 (90745389818228) false).map Grid.toRows)
private def box27034_7_gram178_left : Option (Grid 12) := box27034_7_gram178_leftRows.map Grid.ofRows
private theorem box27034_7_gram178_left_eq : splitChild? row27034Orientation.signs box27034_7_gram178_run0 0 0 0 6 (90745389818228) false = box27034_7_gram178_left := by decide +kernel

private def box27034_7_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram178_run0 0 0 0 6 (90745389818228) true).map Grid.toRows)
private def box27034_7_gram178_right : Option (Grid 12) := box27034_7_gram178_rightRows.map Grid.ofRows
private theorem box27034_7_gram178_right_eq : splitChild? row27034Orientation.signs box27034_7_gram178_run0 0 0 0 6 (90745389818228) true = box27034_7_gram178_right := by decide +kernel

private def box27034_7_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram178_left.bind (run row27034Orientation.signs 6 0xb64064b9b496b96464b0b460))).map Grid.toRows)
private def box27034_7_gram179_run0 : Option (Grid 12) := box27034_7_gram179_run0Rows.map Grid.ofRows
private theorem box27034_7_gram179_run0_eq : (box27034_7_gram178_left.bind (run row27034Orientation.signs 6 0xb64064b9b496b96464b0b460)) = box27034_7_gram179_run0 := by decide +kernel

private theorem box27034_7_gram179_run : box27034_7_gram178_left.bind (run row27034Orientation.signs 6 0xb64064b9b496b96464b0b460) = box27034_7_gram179_run0 :=
  box27034_7_gram179_run0_eq

def box27034_7_gram179 : Tree 12 := .close 6 0xb64064b9b496b96464b0b460
private theorem box27034_7_gram179_checked : box27034_7_gram179.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram178_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram179_run (by decide +kernel)

private def box27034_7_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram178_right.bind (run row27034Orientation.signs 20 0xb294b964926492b364b042b0b460b940b340324064b990b6b496b964936464b042b0b460b2606340))).map Grid.toRows)
private def box27034_7_gram180_run0 : Option (Grid 12) := box27034_7_gram180_run0Rows.map Grid.ofRows
private theorem box27034_7_gram180_run0_eq : (box27034_7_gram178_right.bind (run row27034Orientation.signs 20 0xb294b964926492b364b042b0b460b940b340324064b990b6b496b964936464b042b0b460b2606340)) = box27034_7_gram180_run0 := by decide +kernel

private theorem box27034_7_gram180_run : box27034_7_gram178_right.bind (run row27034Orientation.signs 20 0xb294b964926492b364b042b0b460b940b340324064b990b6b496b964936464b042b0b460b2606340) = box27034_7_gram180_run0 :=
  box27034_7_gram180_run0_eq

def box27034_7_gram180 : Tree 12 := .close 20 0xb294b964926492b364b042b0b460b940b340324064b990b6b496b964936464b042b0b460b2606340
private theorem box27034_7_gram180_checked : box27034_7_gram180.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram178_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram180_run (by decide +kernel)

def box27034_7_gram178 : Tree 12 := .split 1 0xb410 0 6 (90745389818228) box27034_7_gram179 box27034_7_gram180
private theorem box27034_7_gram178_checked : box27034_7_gram178.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram177_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram178_run box27034_7_gram178_left_eq box27034_7_gram178_right_eq box27034_7_gram179_checked box27034_7_gram180_checked

private def box27034_7_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram177_right.bind (run row27034Orientation.signs 3 0xb130b410b310))).map Grid.toRows)
private def box27034_7_gram181_run0 : Option (Grid 12) := box27034_7_gram181_run0Rows.map Grid.ofRows
private theorem box27034_7_gram181_run0_eq : (box27034_7_gram177_right.bind (run row27034Orientation.signs 3 0xb130b410b310)) = box27034_7_gram181_run0 := by decide +kernel

private theorem box27034_7_gram181_run : box27034_7_gram177_right.bind (run row27034Orientation.signs 3 0xb130b410b310) = box27034_7_gram181_run0 :=
  box27034_7_gram181_run0_eq

private def box27034_7_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram181_run0 0 0 0 6 (90745389818228) false).map Grid.toRows)
private def box27034_7_gram181_left : Option (Grid 12) := box27034_7_gram181_leftRows.map Grid.ofRows
private theorem box27034_7_gram181_left_eq : splitChild? row27034Orientation.signs box27034_7_gram181_run0 0 0 0 6 (90745389818228) false = box27034_7_gram181_left := by decide +kernel

private def box27034_7_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram181_run0 0 0 0 6 (90745389818228) true).map Grid.toRows)
private def box27034_7_gram181_right : Option (Grid 12) := box27034_7_gram181_rightRows.map Grid.ofRows
private theorem box27034_7_gram181_right_eq : splitChild? row27034Orientation.signs box27034_7_gram181_run0 0 0 0 6 (90745389818228) true = box27034_7_gram181_right := by decide +kernel

private def box27034_7_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram181_left.bind (run row27034Orientation.signs 7 0x42b06310423161b021b0b2604260))).map Grid.toRows)
private def box27034_7_gram182_run0 : Option (Grid 12) := box27034_7_gram182_run0Rows.map Grid.ofRows
private theorem box27034_7_gram182_run0_eq : (box27034_7_gram181_left.bind (run row27034Orientation.signs 7 0x42b06310423161b021b0b2604260)) = box27034_7_gram182_run0 := by decide +kernel

private theorem box27034_7_gram182_run : box27034_7_gram181_left.bind (run row27034Orientation.signs 7 0x42b06310423161b021b0b2604260) = box27034_7_gram182_run0 :=
  box27034_7_gram182_run0_eq

private def box27034_7_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram182_run0 0 0 4 6 (-137144582048528) false).map Grid.toRows)
private def box27034_7_gram182_left : Option (Grid 12) := box27034_7_gram182_leftRows.map Grid.ofRows
private theorem box27034_7_gram182_left_eq : splitChild? row27034Orientation.signs box27034_7_gram182_run0 0 0 4 6 (-137144582048528) false = box27034_7_gram182_left := by decide +kernel

private def box27034_7_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram182_run0 0 0 4 6 (-137144582048528) true).map Grid.toRows)
private def box27034_7_gram182_right : Option (Grid 12) := box27034_7_gram182_rightRows.map Grid.ofRows
private theorem box27034_7_gram182_right_eq : splitChild? row27034Orientation.signs box27034_7_gram182_run0 0 0 4 6 (-137144582048528) true = box27034_7_gram182_right := by decide +kernel

private def box27034_7_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram182_left.bind (run row27034Orientation.signs 5 0xb460642042b6b4964260))).map Grid.toRows)
private def box27034_7_gram183_run0 : Option (Grid 12) := box27034_7_gram183_run0Rows.map Grid.ofRows
private theorem box27034_7_gram183_run0_eq : (box27034_7_gram182_left.bind (run row27034Orientation.signs 5 0xb460642042b6b4964260)) = box27034_7_gram183_run0 := by decide +kernel

private theorem box27034_7_gram183_run : box27034_7_gram182_left.bind (run row27034Orientation.signs 5 0xb460642042b6b4964260) = box27034_7_gram183_run0 :=
  box27034_7_gram183_run0_eq

def box27034_7_gram183 : Tree 12 := .close 5 0xb460642042b6b4964260
private theorem box27034_7_gram183_checked : box27034_7_gram183.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram182_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram183_run (by decide +kernel)

private def box27034_7_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram182_right.bind (run row27034Orientation.signs 6 0xb064b4636340631061436340))).map Grid.toRows)
private def box27034_7_gram184_run0 : Option (Grid 12) := box27034_7_gram184_run0Rows.map Grid.ofRows
private theorem box27034_7_gram184_run0_eq : (box27034_7_gram182_right.bind (run row27034Orientation.signs 6 0xb064b4636340631061436340)) = box27034_7_gram184_run0 := by decide +kernel

private theorem box27034_7_gram184_run : box27034_7_gram182_right.bind (run row27034Orientation.signs 6 0xb064b4636340631061436340) = box27034_7_gram184_run0 :=
  box27034_7_gram184_run0_eq

def box27034_7_gram184 : Tree 12 := .close 6 0xb064b4636340631061436340
private theorem box27034_7_gram184_checked : box27034_7_gram184.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram182_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram184_run (by decide +kernel)

def box27034_7_gram182 : Tree 12 := .split 7 0x42b06310423161b021b0b2604260 4 6 (-137144582048528) box27034_7_gram183 box27034_7_gram184
private theorem box27034_7_gram182_checked : box27034_7_gram182.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram181_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram182_run box27034_7_gram182_left_eq box27034_7_gram182_right_eq box27034_7_gram183_checked box27034_7_gram184_checked

private def box27034_7_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram181_right.bind (run row27034Orientation.signs 3 0x631061406120))).map Grid.toRows)
private def box27034_7_gram185_run0 : Option (Grid 12) := box27034_7_gram185_run0Rows.map Grid.ofRows
private theorem box27034_7_gram185_run0_eq : (box27034_7_gram181_right.bind (run row27034Orientation.signs 3 0x631061406120)) = box27034_7_gram185_run0 := by decide +kernel

private theorem box27034_7_gram185_run : box27034_7_gram181_right.bind (run row27034Orientation.signs 3 0x631061406120) = box27034_7_gram185_run0 :=
  box27034_7_gram185_run0_eq

private def box27034_7_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram185_run0 0 0 4 6 (-137144582048528) false).map Grid.toRows)
private def box27034_7_gram185_left : Option (Grid 12) := box27034_7_gram185_leftRows.map Grid.ofRows
private theorem box27034_7_gram185_left_eq : splitChild? row27034Orientation.signs box27034_7_gram185_run0 0 0 4 6 (-137144582048528) false = box27034_7_gram185_left := by decide +kernel

private def box27034_7_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram185_run0 0 0 4 6 (-137144582048528) true).map Grid.toRows)
private def box27034_7_gram185_right : Option (Grid 12) := box27034_7_gram185_rightRows.map Grid.ofRows
private theorem box27034_7_gram185_right_eq : splitChild? row27034Orientation.signs box27034_7_gram185_run0 0 0 4 6 (-137144582048528) true = box27034_7_gram185_right := by decide +kernel

private def box27034_7_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram185_left.bind (run row27034Orientation.signs 5 0xb064b4636340b4966394))).map Grid.toRows)
private def box27034_7_gram186_run0 : Option (Grid 12) := box27034_7_gram186_run0Rows.map Grid.ofRows
private theorem box27034_7_gram186_run0_eq : (box27034_7_gram185_left.bind (run row27034Orientation.signs 5 0xb064b4636340b4966394)) = box27034_7_gram186_run0 := by decide +kernel

private theorem box27034_7_gram186_run : box27034_7_gram185_left.bind (run row27034Orientation.signs 5 0xb064b4636340b4966394) = box27034_7_gram186_run0 :=
  box27034_7_gram186_run0_eq

def box27034_7_gram186 : Tree 12 := .close 5 0xb064b4636340b4966394
private theorem box27034_7_gram186_checked : box27034_7_gram186.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram185_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram186_run (by decide +kernel)

private def box27034_7_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram185_right.bind (run row27034Orientation.signs 3 0xb064b4636340))).map Grid.toRows)
private def box27034_7_gram187_run0 : Option (Grid 12) := box27034_7_gram187_run0Rows.map Grid.ofRows
private theorem box27034_7_gram187_run0_eq : (box27034_7_gram185_right.bind (run row27034Orientation.signs 3 0xb064b4636340)) = box27034_7_gram187_run0 := by decide +kernel

private theorem box27034_7_gram187_run : box27034_7_gram185_right.bind (run row27034Orientation.signs 3 0xb064b4636340) = box27034_7_gram187_run0 :=
  box27034_7_gram187_run0_eq

def box27034_7_gram187 : Tree 12 := .close 3 0xb064b4636340
private theorem box27034_7_gram187_checked : box27034_7_gram187.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram185_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram187_run (by decide +kernel)

def box27034_7_gram185 : Tree 12 := .split 3 0x631061406120 4 6 (-137144582048528) box27034_7_gram186 box27034_7_gram187
private theorem box27034_7_gram185_checked : box27034_7_gram185.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram181_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram185_run box27034_7_gram185_left_eq box27034_7_gram185_right_eq box27034_7_gram186_checked box27034_7_gram187_checked

def box27034_7_gram181 : Tree 12 := .split 3 0xb130b410b310 0 6 (90745389818228) box27034_7_gram182 box27034_7_gram185
private theorem box27034_7_gram181_checked : box27034_7_gram181.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram177_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram181_run box27034_7_gram181_left_eq box27034_7_gram181_right_eq box27034_7_gram182_checked box27034_7_gram185_checked

def box27034_7_gram177 : Tree 12 := .split 0 0x0 0 11 (88742881504401) box27034_7_gram178 box27034_7_gram181
private theorem box27034_7_gram177_checked : box27034_7_gram177.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram161_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram177_run box27034_7_gram177_left_eq box27034_7_gram177_right_eq box27034_7_gram178_checked box27034_7_gram181_checked

def box27034_7_gram161 : Tree 12 := .split 1 0x6120 4 6 (-160344178163677) box27034_7_gram162 box27034_7_gram177
private theorem box27034_7_gram161_checked : box27034_7_gram161.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram139_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram161_run box27034_7_gram161_left_eq box27034_7_gram161_right_eq box27034_7_gram162_checked box27034_7_gram177_checked

def box27034_7_gram139 : Tree 12 := .split 0 0x0 0 6 (67545793703079) box27034_7_gram140 box27034_7_gram161
private theorem box27034_7_gram139_checked : box27034_7_gram139.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram117_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram139_run box27034_7_gram139_left_eq box27034_7_gram139_right_eq box27034_7_gram140_checked box27034_7_gram161_checked

def box27034_7_gram117 : Tree 12 := .split 1 0xb496 0 11 (65142783726486) box27034_7_gram118 box27034_7_gram139
private theorem box27034_7_gram117_checked : box27034_7_gram117.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram116_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram117_run box27034_7_gram117_left_eq box27034_7_gram117_right_eq box27034_7_gram118_checked box27034_7_gram139_checked

private theorem box27034_7_gram188_run : box27034_7_gram116_right.bind (run row27034Orientation.signs 0 0x0) = box27034_7_gram116_right :=
  run_from_zero row27034Orientation.signs 0 box27034_7_gram116_right

private def box27034_7_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram116_right 0 0 0 11 (65142783726486) false).map Grid.toRows)
private def box27034_7_gram188_left : Option (Grid 12) := box27034_7_gram188_leftRows.map Grid.ofRows
private theorem box27034_7_gram188_left_eq : splitChild? row27034Orientation.signs box27034_7_gram116_right 0 0 0 11 (65142783726486) false = box27034_7_gram188_left := by decide +kernel

private def box27034_7_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram116_right 0 0 0 11 (65142783726486) true).map Grid.toRows)
private def box27034_7_gram188_right : Option (Grid 12) := box27034_7_gram188_rightRows.map Grid.ofRows
private theorem box27034_7_gram188_right_eq : splitChild? row27034Orientation.signs box27034_7_gram116_right 0 0 0 11 (65142783726486) true = box27034_7_gram188_right := by decide +kernel

private def box27034_7_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram188_left.bind (run row27034Orientation.signs 1 0xb430))).map Grid.toRows)
private def box27034_7_gram189_run0 : Option (Grid 12) := box27034_7_gram189_run0Rows.map Grid.ofRows
private theorem box27034_7_gram189_run0_eq : (box27034_7_gram188_left.bind (run row27034Orientation.signs 1 0xb430)) = box27034_7_gram189_run0 := by decide +kernel

private theorem box27034_7_gram189_run : box27034_7_gram188_left.bind (run row27034Orientation.signs 1 0xb430) = box27034_7_gram189_run0 :=
  box27034_7_gram189_run0_eq

private def box27034_7_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram189_run0 0 0 0 6 (67545793703079) false).map Grid.toRows)
private def box27034_7_gram189_left : Option (Grid 12) := box27034_7_gram189_leftRows.map Grid.ofRows
private theorem box27034_7_gram189_left_eq : splitChild? row27034Orientation.signs box27034_7_gram189_run0 0 0 0 6 (67545793703079) false = box27034_7_gram189_left := by decide +kernel

private def box27034_7_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram189_run0 0 0 0 6 (67545793703079) true).map Grid.toRows)
private def box27034_7_gram189_right : Option (Grid 12) := box27034_7_gram189_rightRows.map Grid.ofRows
private theorem box27034_7_gram189_right_eq : splitChild? row27034Orientation.signs box27034_7_gram189_run0 0 0 0 6 (67545793703079) true = box27034_7_gram189_right := by decide +kernel

private def box27034_7_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram189_left.bind (run row27034Orientation.signs 15 0x40b5504154b0b460b41050b1b16061406143634063106143634061406320))).map Grid.toRows)
private def box27034_7_gram190_run0 : Option (Grid 12) := box27034_7_gram190_run0Rows.map Grid.ofRows
private theorem box27034_7_gram190_run0_eq : (box27034_7_gram189_left.bind (run row27034Orientation.signs 15 0x40b5504154b0b460b41050b1b16061406143634063106143634061406320)) = box27034_7_gram190_run0 := by decide +kernel

private theorem box27034_7_gram190_run : box27034_7_gram189_left.bind (run row27034Orientation.signs 15 0x40b5504154b0b460b41050b1b16061406143634063106143634061406320) = box27034_7_gram190_run0 :=
  box27034_7_gram190_run0_eq

def box27034_7_gram190 : Tree 12 := .close 15 0x40b5504154b0b460b41050b1b16061406143634063106143634061406320
private theorem box27034_7_gram190_checked : box27034_7_gram190.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram189_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram190_run (by decide +kernel)

private def box27034_7_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram189_right.bind (run row27034Orientation.signs 1 0x6320))).map Grid.toRows)
private def box27034_7_gram191_run0 : Option (Grid 12) := box27034_7_gram191_run0Rows.map Grid.ofRows
private theorem box27034_7_gram191_run0_eq : (box27034_7_gram189_right.bind (run row27034Orientation.signs 1 0x6320)) = box27034_7_gram191_run0 := by decide +kernel

private theorem box27034_7_gram191_run : box27034_7_gram189_right.bind (run row27034Orientation.signs 1 0x6320) = box27034_7_gram191_run0 :=
  box27034_7_gram191_run0_eq

private def box27034_7_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram191_run0 0 0 4 6 (-67545793703079) false).map Grid.toRows)
private def box27034_7_gram191_left : Option (Grid 12) := box27034_7_gram191_leftRows.map Grid.ofRows
private theorem box27034_7_gram191_left_eq : splitChild? row27034Orientation.signs box27034_7_gram191_run0 0 0 4 6 (-67545793703079) false = box27034_7_gram191_left := by decide +kernel

private def box27034_7_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram191_run0 0 0 4 6 (-67545793703079) true).map Grid.toRows)
private def box27034_7_gram191_right : Option (Grid 12) := box27034_7_gram191_rightRows.map Grid.ofRows
private theorem box27034_7_gram191_right_eq : splitChild? row27034Orientation.signs box27034_7_gram191_run0 0 0 4 6 (-67545793703079) true = box27034_7_gram191_right := by decide +kernel

private def box27034_7_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram191_left.bind (run row27034Orientation.signs 3 0xb49693646340))).map Grid.toRows)
private def box27034_7_gram192_run0 : Option (Grid 12) := box27034_7_gram192_run0Rows.map Grid.ofRows
private theorem box27034_7_gram192_run0_eq : (box27034_7_gram191_left.bind (run row27034Orientation.signs 3 0xb49693646340)) = box27034_7_gram192_run0 := by decide +kernel

private theorem box27034_7_gram192_run : box27034_7_gram191_left.bind (run row27034Orientation.signs 3 0xb49693646340) = box27034_7_gram192_run0 :=
  box27034_7_gram192_run0_eq

private def box27034_7_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram192_run0 0 0 0 11 (41542685948571) false).map Grid.toRows)
private def box27034_7_gram192_left : Option (Grid 12) := box27034_7_gram192_leftRows.map Grid.ofRows
private theorem box27034_7_gram192_left_eq : splitChild? row27034Orientation.signs box27034_7_gram192_run0 0 0 0 11 (41542685948571) false = box27034_7_gram192_left := by decide +kernel

private def box27034_7_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram192_run0 0 0 0 11 (41542685948571) true).map Grid.toRows)
private def box27034_7_gram192_right : Option (Grid 12) := box27034_7_gram192_rightRows.map Grid.ofRows
private theorem box27034_7_gram192_right_eq : splitChild? row27034Orientation.signs box27034_7_gram192_run0 0 0 0 11 (41542685948571) true = box27034_7_gram192_right := by decide +kernel

private def box27034_7_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram192_left.bind (run row27034Orientation.signs 16 0xb054504154b0b4606420429692b350b132b0b340b140b96442b0b460b260b410))).map Grid.toRows)
private def box27034_7_gram193_run0 : Option (Grid 12) := box27034_7_gram193_run0Rows.map Grid.ofRows
private theorem box27034_7_gram193_run0_eq : (box27034_7_gram192_left.bind (run row27034Orientation.signs 16 0xb054504154b0b4606420429692b350b132b0b340b140b96442b0b460b260b410)) = box27034_7_gram193_run0 := by decide +kernel

private theorem box27034_7_gram193_run : box27034_7_gram192_left.bind (run row27034Orientation.signs 16 0xb054504154b0b4606420429692b350b132b0b340b140b96442b0b460b260b410) = box27034_7_gram193_run0 :=
  box27034_7_gram193_run0_eq

def box27034_7_gram193 : Tree 12 := .close 16 0xb054504154b0b4606420429692b350b132b0b340b140b96442b0b460b260b410
private theorem box27034_7_gram193_checked : box27034_7_gram193.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram192_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram193_run (by decide +kernel)

private def box27034_7_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram192_right.bind (run row27034Orientation.signs 10 0x6420429692b332b0b340b96442b0b460b260b410))).map Grid.toRows)
private def box27034_7_gram194_run0 : Option (Grid 12) := box27034_7_gram194_run0Rows.map Grid.ofRows
private theorem box27034_7_gram194_run0_eq : (box27034_7_gram192_right.bind (run row27034Orientation.signs 10 0x6420429692b332b0b340b96442b0b460b260b410)) = box27034_7_gram194_run0 := by decide +kernel

private theorem box27034_7_gram194_run : box27034_7_gram192_right.bind (run row27034Orientation.signs 10 0x6420429692b332b0b340b96442b0b460b260b410) = box27034_7_gram194_run0 :=
  box27034_7_gram194_run0_eq

def box27034_7_gram194 : Tree 12 := .close 10 0x6420429692b332b0b340b96442b0b460b260b410
private theorem box27034_7_gram194_checked : box27034_7_gram194.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram192_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram194_run (by decide +kernel)

def box27034_7_gram192 : Tree 12 := .split 3 0xb49693646340 0 11 (41542685948571) box27034_7_gram193 box27034_7_gram194
private theorem box27034_7_gram192_checked : box27034_7_gram192.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram191_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram192_run box27034_7_gram192_left_eq box27034_7_gram192_right_eq box27034_7_gram193_checked box27034_7_gram194_checked

private def box27034_7_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram191_right.bind (run row27034Orientation.signs 10 0xb054504154b0b460b41050b1b160614061436340))).map Grid.toRows)
private def box27034_7_gram195_run0 : Option (Grid 12) := box27034_7_gram195_run0Rows.map Grid.ofRows
private theorem box27034_7_gram195_run0_eq : (box27034_7_gram191_right.bind (run row27034Orientation.signs 10 0xb054504154b0b460b41050b1b160614061436340)) = box27034_7_gram195_run0 := by decide +kernel

private theorem box27034_7_gram195_run : box27034_7_gram191_right.bind (run row27034Orientation.signs 10 0xb054504154b0b460b41050b1b160614061436340) = box27034_7_gram195_run0 :=
  box27034_7_gram195_run0_eq

def box27034_7_gram195 : Tree 12 := .close 10 0xb054504154b0b460b41050b1b160614061436340
private theorem box27034_7_gram195_checked : box27034_7_gram195.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram191_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram195_run (by decide +kernel)

def box27034_7_gram191 : Tree 12 := .split 1 0x6320 4 6 (-67545793703079) box27034_7_gram192 box27034_7_gram195
private theorem box27034_7_gram191_checked : box27034_7_gram191.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram189_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram191_run box27034_7_gram191_left_eq box27034_7_gram191_right_eq box27034_7_gram192_checked box27034_7_gram195_checked

def box27034_7_gram189 : Tree 12 := .split 1 0xb430 0 6 (67545793703079) box27034_7_gram190 box27034_7_gram191
private theorem box27034_7_gram189_checked : box27034_7_gram189.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram188_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram189_run box27034_7_gram189_left_eq box27034_7_gram189_right_eq box27034_7_gram190_checked box27034_7_gram191_checked

private def box27034_7_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram188_right.bind (run row27034Orientation.signs 1 0xb430))).map Grid.toRows)
private def box27034_7_gram196_run0 : Option (Grid 12) := box27034_7_gram196_run0Rows.map Grid.ofRows
private theorem box27034_7_gram196_run0_eq : (box27034_7_gram188_right.bind (run row27034Orientation.signs 1 0xb430)) = box27034_7_gram196_run0 := by decide +kernel

private theorem box27034_7_gram196_run : box27034_7_gram188_right.bind (run row27034Orientation.signs 1 0xb430) = box27034_7_gram196_run0 :=
  box27034_7_gram196_run0_eq

private def box27034_7_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram196_run0 0 0 0 6 (67545793703079) false).map Grid.toRows)
private def box27034_7_gram196_left : Option (Grid 12) := box27034_7_gram196_leftRows.map Grid.ofRows
private theorem box27034_7_gram196_left_eq : splitChild? row27034Orientation.signs box27034_7_gram196_run0 0 0 0 6 (67545793703079) false = box27034_7_gram196_left := by decide +kernel

private def box27034_7_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram196_run0 0 0 0 6 (67545793703079) true).map Grid.toRows)
private def box27034_7_gram196_right : Option (Grid 12) := box27034_7_gram196_rightRows.map Grid.ofRows
private theorem box27034_7_gram196_right_eq : splitChild? row27034Orientation.signs box27034_7_gram196_run0 0 0 0 6 (67545793703079) true = box27034_7_gram196_right := by decide +kernel

private def box27034_7_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram196_left.bind (run row27034Orientation.signs 13 0xb064b043b460b410b1606140614363406310614361b063406320))).map Grid.toRows)
private def box27034_7_gram197_run0 : Option (Grid 12) := box27034_7_gram197_run0Rows.map Grid.ofRows
private theorem box27034_7_gram197_run0_eq : (box27034_7_gram196_left.bind (run row27034Orientation.signs 13 0xb064b043b460b410b1606140614363406310614361b063406320)) = box27034_7_gram197_run0 := by decide +kernel

private theorem box27034_7_gram197_run : box27034_7_gram196_left.bind (run row27034Orientation.signs 13 0xb064b043b460b410b1606140614363406310614361b063406320) = box27034_7_gram197_run0 :=
  box27034_7_gram197_run0_eq

def box27034_7_gram197 : Tree 12 := .close 13 0xb064b043b460b410b1606140614363406310614361b063406320
private theorem box27034_7_gram197_checked : box27034_7_gram197.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram196_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram197_run (by decide +kernel)

private def box27034_7_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram196_right.bind (run row27034Orientation.signs 2 0x63206120))).map Grid.toRows)
private def box27034_7_gram198_run0 : Option (Grid 12) := box27034_7_gram198_run0Rows.map Grid.ofRows
private theorem box27034_7_gram198_run0_eq : (box27034_7_gram196_right.bind (run row27034Orientation.signs 2 0x63206120)) = box27034_7_gram198_run0 := by decide +kernel

private theorem box27034_7_gram198_run : box27034_7_gram196_right.bind (run row27034Orientation.signs 2 0x63206120) = box27034_7_gram198_run0 :=
  box27034_7_gram198_run0_eq

private def box27034_7_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram198_run0 0 0 4 6 (-67545793703079) false).map Grid.toRows)
private def box27034_7_gram198_left : Option (Grid 12) := box27034_7_gram198_leftRows.map Grid.ofRows
private theorem box27034_7_gram198_left_eq : splitChild? row27034Orientation.signs box27034_7_gram198_run0 0 0 4 6 (-67545793703079) false = box27034_7_gram198_left := by decide +kernel

private def box27034_7_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram198_run0 0 0 4 6 (-67545793703079) true).map Grid.toRows)
private def box27034_7_gram198_right : Option (Grid 12) := box27034_7_gram198_rightRows.map Grid.ofRows
private theorem box27034_7_gram198_right_eq : splitChild? row27034Orientation.signs box27034_7_gram198_run0 0 0 4 6 (-67545793703079) true = box27034_7_gram198_right := by decide +kernel

private theorem box27034_7_gram199_run : box27034_7_gram198_left.bind (run row27034Orientation.signs 0 0x0) = box27034_7_gram198_left :=
  run_from_zero row27034Orientation.signs 0 box27034_7_gram198_left

private def box27034_7_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram198_left 0 0 0 11 (88742881504401) false).map Grid.toRows)
private def box27034_7_gram199_left : Option (Grid 12) := box27034_7_gram199_leftRows.map Grid.ofRows
private theorem box27034_7_gram199_left_eq : splitChild? row27034Orientation.signs box27034_7_gram198_left 0 0 0 11 (88742881504401) false = box27034_7_gram199_left := by decide +kernel

private def box27034_7_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram198_left 0 0 0 11 (88742881504401) true).map Grid.toRows)
private def box27034_7_gram199_right : Option (Grid 12) := box27034_7_gram199_rightRows.map Grid.ofRows
private theorem box27034_7_gram199_right_eq : splitChild? row27034Orientation.signs box27034_7_gram198_left 0 0 0 11 (88742881504401) true = box27034_7_gram199_right := by decide +kernel

private def box27034_7_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram199_left.bind (run row27034Orientation.signs 3 0x61b0b430b310))).map Grid.toRows)
private def box27034_7_gram200_run0 : Option (Grid 12) := box27034_7_gram200_run0Rows.map Grid.ofRows
private theorem box27034_7_gram200_run0_eq : (box27034_7_gram199_left.bind (run row27034Orientation.signs 3 0x61b0b430b310)) = box27034_7_gram200_run0 := by decide +kernel

private theorem box27034_7_gram200_run : box27034_7_gram199_left.bind (run row27034Orientation.signs 3 0x61b0b430b310) = box27034_7_gram200_run0 :=
  box27034_7_gram200_run0_eq

private def box27034_7_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram200_run0 0 0 0 6 (90745389818228) false).map Grid.toRows)
private def box27034_7_gram200_left : Option (Grid 12) := box27034_7_gram200_leftRows.map Grid.ofRows
private theorem box27034_7_gram200_left_eq : splitChild? row27034Orientation.signs box27034_7_gram200_run0 0 0 0 6 (90745389818228) false = box27034_7_gram200_left := by decide +kernel

private def box27034_7_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram200_run0 0 0 0 6 (90745389818228) true).map Grid.toRows)
private def box27034_7_gram200_right : Option (Grid 12) := box27034_7_gram200_rightRows.map Grid.ofRows
private theorem box27034_7_gram200_right_eq : splitChild? row27034Orientation.signs box27034_7_gram200_run0 0 0 0 6 (90745389818228) true = box27034_7_gram200_right := by decide +kernel

private def box27034_7_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram200_left.bind (run row27034Orientation.signs 7 0xb064b46363406310614363406310))).map Grid.toRows)
private def box27034_7_gram201_run0 : Option (Grid 12) := box27034_7_gram201_run0Rows.map Grid.ofRows
private theorem box27034_7_gram201_run0_eq : (box27034_7_gram200_left.bind (run row27034Orientation.signs 7 0xb064b46363406310614363406310)) = box27034_7_gram201_run0 := by decide +kernel

private theorem box27034_7_gram201_run : box27034_7_gram200_left.bind (run row27034Orientation.signs 7 0xb064b46363406310614363406310) = box27034_7_gram201_run0 :=
  box27034_7_gram201_run0_eq

def box27034_7_gram201 : Tree 12 := .close 7 0xb064b46363406310614363406310
private theorem box27034_7_gram201_checked : box27034_7_gram201.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram200_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram201_run (by decide +kernel)

private def box27034_7_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram200_right.bind (run row27034Orientation.signs 14 0x50b4b04354b150b154b0b460b160b1406140b4636143634063106120))).map Grid.toRows)
private def box27034_7_gram202_run0 : Option (Grid 12) := box27034_7_gram202_run0Rows.map Grid.ofRows
private theorem box27034_7_gram202_run0_eq : (box27034_7_gram200_right.bind (run row27034Orientation.signs 14 0x50b4b04354b150b154b0b460b160b1406140b4636143634063106120)) = box27034_7_gram202_run0 := by decide +kernel

private theorem box27034_7_gram202_run : box27034_7_gram200_right.bind (run row27034Orientation.signs 14 0x50b4b04354b150b154b0b460b160b1406140b4636143634063106120) = box27034_7_gram202_run0 :=
  box27034_7_gram202_run0_eq

def box27034_7_gram202 : Tree 12 := .close 14 0x50b4b04354b150b154b0b460b160b1406140b4636143634063106120
private theorem box27034_7_gram202_checked : box27034_7_gram202.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram200_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram202_run (by decide +kernel)

def box27034_7_gram200 : Tree 12 := .split 3 0x61b0b430b310 0 6 (90745389818228) box27034_7_gram201 box27034_7_gram202
private theorem box27034_7_gram200_checked : box27034_7_gram200.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram199_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram200_run box27034_7_gram200_left_eq box27034_7_gram200_right_eq box27034_7_gram201_checked box27034_7_gram202_checked

private def box27034_7_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram199_right.bind (run row27034Orientation.signs 9 0x60b46054504165b064b054b0b460b430b410))).map Grid.toRows)
private def box27034_7_gram203_run0 : Option (Grid 12) := box27034_7_gram203_run0Rows.map Grid.ofRows
private theorem box27034_7_gram203_run0_eq : (box27034_7_gram199_right.bind (run row27034Orientation.signs 9 0x60b46054504165b064b054b0b460b430b410)) = box27034_7_gram203_run0 := by decide +kernel

private theorem box27034_7_gram203_run : box27034_7_gram199_right.bind (run row27034Orientation.signs 9 0x60b46054504165b064b054b0b460b430b410) = box27034_7_gram203_run0 :=
  box27034_7_gram203_run0_eq

def box27034_7_gram203 : Tree 12 := .close 9 0x60b46054504165b064b054b0b460b430b410
private theorem box27034_7_gram203_checked : box27034_7_gram203.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram199_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram203_run (by decide +kernel)

def box27034_7_gram199 : Tree 12 := .split 0 0x0 0 11 (88742881504401) box27034_7_gram200 box27034_7_gram203
private theorem box27034_7_gram199_checked : box27034_7_gram199.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram198_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram199_run box27034_7_gram199_left_eq box27034_7_gram199_right_eq box27034_7_gram200_checked box27034_7_gram203_checked

private def box27034_7_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram198_right.bind (run row27034Orientation.signs 6 0xb160b14061406143b4606340))).map Grid.toRows)
private def box27034_7_gram204_run0 : Option (Grid 12) := box27034_7_gram204_run0Rows.map Grid.ofRows
private theorem box27034_7_gram204_run0_eq : (box27034_7_gram198_right.bind (run row27034Orientation.signs 6 0xb160b14061406143b4606340)) = box27034_7_gram204_run0 := by decide +kernel

private theorem box27034_7_gram204_run : box27034_7_gram198_right.bind (run row27034Orientation.signs 6 0xb160b14061406143b4606340) = box27034_7_gram204_run0 :=
  box27034_7_gram204_run0_eq

def box27034_7_gram204 : Tree 12 := .close 6 0xb160b14061406143b4606340
private theorem box27034_7_gram204_checked : box27034_7_gram204.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram198_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram204_run (by decide +kernel)

def box27034_7_gram198 : Tree 12 := .split 2 0x63206120 4 6 (-67545793703079) box27034_7_gram199 box27034_7_gram204
private theorem box27034_7_gram198_checked : box27034_7_gram198.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram196_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram198_run box27034_7_gram198_left_eq box27034_7_gram198_right_eq box27034_7_gram199_checked box27034_7_gram204_checked

def box27034_7_gram196 : Tree 12 := .split 1 0xb430 0 6 (67545793703079) box27034_7_gram197 box27034_7_gram198
private theorem box27034_7_gram196_checked : box27034_7_gram196.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram188_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram196_run box27034_7_gram196_left_eq box27034_7_gram196_right_eq box27034_7_gram197_checked box27034_7_gram198_checked

def box27034_7_gram188 : Tree 12 := .split 0 0x0 0 11 (65142783726486) box27034_7_gram189 box27034_7_gram196
private theorem box27034_7_gram188_checked : box27034_7_gram188.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram116_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram188_run box27034_7_gram188_left_eq box27034_7_gram188_right_eq box27034_7_gram189_checked box27034_7_gram196_checked

def box27034_7_gram116 : Tree 12 := .split 0 0x0 4 6 (-113944985933378) box27034_7_gram117 box27034_7_gram188
theorem box27034_7_gram116_checked : box27034_7_gram116.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram115_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram116_run box27034_7_gram116_left_eq box27034_7_gram116_right_eq box27034_7_gram117_checked box27034_7_gram188_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
