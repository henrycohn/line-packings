module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box08.Bounds

/-! # Gram checks for row 27034 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27034_8_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram119_left.bind (run row27034Orientation.signs 1 0x9062))).map Grid.toRows)
private def box27034_8_gram120_run0 : Option (Grid 12) := box27034_8_gram120_run0Rows.map Grid.ofRows
private theorem box27034_8_gram120_run0_eq : (box27034_8_gram119_left.bind (run row27034Orientation.signs 1 0x9062)) = box27034_8_gram120_run0 := by decide +kernel

private theorem box27034_8_gram120_run : box27034_8_gram119_left.bind (run row27034Orientation.signs 1 0x9062) = box27034_8_gram120_run0 :=
  box27034_8_gram120_run0_eq

private def box27034_8_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram120_run0 0 0 4 6 (-114671920349500) false).map Grid.toRows)
private def box27034_8_gram120_left : Option (Grid 12) := box27034_8_gram120_leftRows.map Grid.ofRows
private theorem box27034_8_gram120_left_eq : splitChild? row27034Orientation.signs box27034_8_gram120_run0 0 0 4 6 (-114671920349500) false = box27034_8_gram120_left := by decide +kernel

private def box27034_8_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram120_run0 0 0 4 6 (-114671920349500) true).map Grid.toRows)
private def box27034_8_gram120_right : Option (Grid 12) := box27034_8_gram120_rightRows.map Grid.ofRows
private theorem box27034_8_gram120_right_eq : splitChild? row27034Orientation.signs box27034_8_gram120_run0 0 0 4 6 (-114671920349500) true = box27034_8_gram120_right := by decide +kernel

private def box27034_8_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram120_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_8_gram121_run0 : Option (Grid 12) := box27034_8_gram121_run0Rows.map Grid.ofRows
private theorem box27034_8_gram121_run0_eq : (box27034_8_gram120_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_8_gram121_run0 := by decide +kernel

private theorem box27034_8_gram121_run : box27034_8_gram120_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_8_gram121_run0 :=
  box27034_8_gram121_run0_eq

private def box27034_8_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram121_run0 0 0 0 11 (65818790487638) false).map Grid.toRows)
private def box27034_8_gram121_left : Option (Grid 12) := box27034_8_gram121_leftRows.map Grid.ofRows
private theorem box27034_8_gram121_left_eq : splitChild? row27034Orientation.signs box27034_8_gram121_run0 0 0 0 11 (65818790487638) false = box27034_8_gram121_left := by decide +kernel

private def box27034_8_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram121_run0 0 0 0 11 (65818790487638) true).map Grid.toRows)
private def box27034_8_gram121_right : Option (Grid 12) := box27034_8_gram121_rightRows.map Grid.ofRows
private theorem box27034_8_gram121_right_eq : splitChild? row27034Orientation.signs box27034_8_gram121_run0 0 0 0 11 (65818790487638) true = box27034_8_gram121_right := by decide +kernel

private def box27034_8_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram121_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_8_gram122_run0 : Option (Grid 12) := box27034_8_gram122_run0Rows.map Grid.ofRows
private theorem box27034_8_gram122_run0_eq : (box27034_8_gram121_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_8_gram122_run0 := by decide +kernel

private theorem box27034_8_gram122_run : box27034_8_gram121_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_8_gram122_run0 :=
  box27034_8_gram122_run0_eq

private def box27034_8_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram122_run0 0 0 0 6 (68451477373796) false).map Grid.toRows)
private def box27034_8_gram122_left : Option (Grid 12) := box27034_8_gram122_leftRows.map Grid.ofRows
private theorem box27034_8_gram122_left_eq : splitChild? row27034Orientation.signs box27034_8_gram122_run0 0 0 0 6 (68451477373796) false = box27034_8_gram122_left := by decide +kernel

private def box27034_8_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram122_run0 0 0 0 6 (68451477373796) true).map Grid.toRows)
private def box27034_8_gram122_right : Option (Grid 12) := box27034_8_gram122_rightRows.map Grid.ofRows
private theorem box27034_8_gram122_right_eq : splitChild? row27034Orientation.signs box27034_8_gram122_run0 0 0 0 6 (68451477373796) true = box27034_8_gram122_right := by decide +kernel

private def box27034_8_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram122_left.bind (run row27034Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box27034_8_gram123_run0 : Option (Grid 12) := box27034_8_gram123_run0Rows.map Grid.ofRows
private theorem box27034_8_gram123_run0_eq : (box27034_8_gram122_left.bind (run row27034Orientation.signs 1 0x90b6)) = box27034_8_gram123_run0 := by decide +kernel

private theorem box27034_8_gram123_run : box27034_8_gram122_left.bind (run row27034Orientation.signs 1 0x90b6) = box27034_8_gram123_run0 :=
  box27034_8_gram123_run0_eq

private def box27034_8_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram123_run0 0 0 4 6 (-160892363325204) false).map Grid.toRows)
private def box27034_8_gram123_left : Option (Grid 12) := box27034_8_gram123_leftRows.map Grid.ofRows
private theorem box27034_8_gram123_left_eq : splitChild? row27034Orientation.signs box27034_8_gram123_run0 0 0 4 6 (-160892363325204) false = box27034_8_gram123_left := by decide +kernel

private def box27034_8_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram123_run0 0 0 4 6 (-160892363325204) true).map Grid.toRows)
private def box27034_8_gram123_right : Option (Grid 12) := box27034_8_gram123_rightRows.map Grid.ofRows
private theorem box27034_8_gram123_right_eq : splitChild? row27034Orientation.signs box27034_8_gram123_run0 0 0 4 6 (-160892363325204) true = box27034_8_gram123_right := by decide +kernel

private def box27034_8_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram123_left.bind (run row27034Orientation.signs 4 0xb496b940b496b460))).map Grid.toRows)
private def box27034_8_gram124_run0 : Option (Grid 12) := box27034_8_gram124_run0Rows.map Grid.ofRows
private theorem box27034_8_gram124_run0_eq : (box27034_8_gram123_left.bind (run row27034Orientation.signs 4 0xb496b940b496b460)) = box27034_8_gram124_run0 := by decide +kernel

private theorem box27034_8_gram124_run : box27034_8_gram123_left.bind (run row27034Orientation.signs 4 0xb496b940b496b460) = box27034_8_gram124_run0 :=
  box27034_8_gram124_run0_eq

def box27034_8_gram124 : Tree 12 := .close 4 0xb496b940b496b460
private theorem box27034_8_gram124_checked : box27034_8_gram124.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram123_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram124_run (by decide +kernel)

private def box27034_8_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram123_right.bind (run row27034Orientation.signs 11 0x30949364906464b0634064b9b49663b4b96464b0b460))).map Grid.toRows)
private def box27034_8_gram125_run0 : Option (Grid 12) := box27034_8_gram125_run0Rows.map Grid.ofRows
private theorem box27034_8_gram125_run0_eq : (box27034_8_gram123_right.bind (run row27034Orientation.signs 11 0x30949364906464b0634064b9b49663b4b96464b0b460)) = box27034_8_gram125_run0 := by decide +kernel

private theorem box27034_8_gram125_run : box27034_8_gram123_right.bind (run row27034Orientation.signs 11 0x30949364906464b0634064b9b49663b4b96464b0b460) = box27034_8_gram125_run0 :=
  box27034_8_gram125_run0_eq

def box27034_8_gram125 : Tree 12 := .close 11 0x30949364906464b0634064b9b49663b4b96464b0b460
private theorem box27034_8_gram125_checked : box27034_8_gram125.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram123_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram125_run (by decide +kernel)

def box27034_8_gram123 : Tree 12 := .split 1 0x90b6 4 6 (-160892363325204) box27034_8_gram124 box27034_8_gram125
private theorem box27034_8_gram123_checked : box27034_8_gram123.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram122_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram123_run box27034_8_gram123_left_eq box27034_8_gram123_right_eq box27034_8_gram124_checked box27034_8_gram125_checked

private def box27034_8_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram122_right.bind (run row27034Orientation.signs 1 0x6140))).map Grid.toRows)
private def box27034_8_gram126_run0 : Option (Grid 12) := box27034_8_gram126_run0Rows.map Grid.ofRows
private theorem box27034_8_gram126_run0_eq : (box27034_8_gram122_right.bind (run row27034Orientation.signs 1 0x6140)) = box27034_8_gram126_run0 := by decide +kernel

private theorem box27034_8_gram126_run : box27034_8_gram122_right.bind (run row27034Orientation.signs 1 0x6140) = box27034_8_gram126_run0 :=
  box27034_8_gram126_run0_eq

private def box27034_8_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram126_run0 0 0 4 6 (-160892363325204) false).map Grid.toRows)
private def box27034_8_gram126_left : Option (Grid 12) := box27034_8_gram126_leftRows.map Grid.ofRows
private theorem box27034_8_gram126_left_eq : splitChild? row27034Orientation.signs box27034_8_gram126_run0 0 0 4 6 (-160892363325204) false = box27034_8_gram126_left := by decide +kernel

private def box27034_8_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram126_run0 0 0 4 6 (-160892363325204) true).map Grid.toRows)
private def box27034_8_gram126_right : Option (Grid 12) := box27034_8_gram126_rightRows.map Grid.ofRows
private theorem box27034_8_gram126_right_eq : splitChild? row27034Orientation.signs box27034_8_gram126_run0 0 0 4 6 (-160892363325204) true = box27034_8_gram126_right := by decide +kernel

private def box27034_8_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram126_left.bind (run row27034Orientation.signs 1 0xb496))).map Grid.toRows)
private def box27034_8_gram127_run0 : Option (Grid 12) := box27034_8_gram127_run0Rows.map Grid.ofRows
private theorem box27034_8_gram127_run0_eq : (box27034_8_gram126_left.bind (run row27034Orientation.signs 1 0xb496)) = box27034_8_gram127_run0 := by decide +kernel

private theorem box27034_8_gram127_run : box27034_8_gram126_left.bind (run row27034Orientation.signs 1 0xb496) = box27034_8_gram127_run0 :=
  box27034_8_gram127_run0_eq

private def box27034_8_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram127_run0 0 0 0 11 (42269787852093) false).map Grid.toRows)
private def box27034_8_gram127_left : Option (Grid 12) := box27034_8_gram127_leftRows.map Grid.ofRows
private theorem box27034_8_gram127_left_eq : splitChild? row27034Orientation.signs box27034_8_gram127_run0 0 0 0 11 (42269787852093) false = box27034_8_gram127_left := by decide +kernel

private def box27034_8_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram127_run0 0 0 0 11 (42269787852093) true).map Grid.toRows)
private def box27034_8_gram127_right : Option (Grid 12) := box27034_8_gram127_rightRows.map Grid.ofRows
private theorem box27034_8_gram127_right_eq : splitChild? row27034Orientation.signs box27034_8_gram127_run0 0 0 0 11 (42269787852093) true = box27034_8_gram127_right := by decide +kernel

private theorem box27034_8_gram128_run : box27034_8_gram127_left.bind (run row27034Orientation.signs 0 0x0) = box27034_8_gram127_left :=
  run_from_zero row27034Orientation.signs 0 box27034_8_gram127_left

private def box27034_8_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram127_left 0 0 0 6 (91561698861648) false).map Grid.toRows)
private def box27034_8_gram128_left : Option (Grid 12) := box27034_8_gram128_leftRows.map Grid.ofRows
private theorem box27034_8_gram128_left_eq : splitChild? row27034Orientation.signs box27034_8_gram127_left 0 0 0 6 (91561698861648) false = box27034_8_gram128_left := by decide +kernel

private def box27034_8_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram127_left 0 0 0 6 (91561698861648) true).map Grid.toRows)
private def box27034_8_gram128_right : Option (Grid 12) := box27034_8_gram128_rightRows.map Grid.ofRows
private theorem box27034_8_gram128_right_eq : splitChild? row27034Orientation.signs box27034_8_gram127_left 0 0 0 6 (91561698861648) true = box27034_8_gram128_right := by decide +kernel

private def box27034_8_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram128_left.bind (run row27034Orientation.signs 8 0x93646310614061b0b14090b6b460b260))).map Grid.toRows)
private def box27034_8_gram129_run0 : Option (Grid 12) := box27034_8_gram129_run0Rows.map Grid.ofRows
private theorem box27034_8_gram129_run0_eq : (box27034_8_gram128_left.bind (run row27034Orientation.signs 8 0x93646310614061b0b14090b6b460b260)) = box27034_8_gram129_run0 := by decide +kernel

private theorem box27034_8_gram129_run : box27034_8_gram128_left.bind (run row27034Orientation.signs 8 0x93646310614061b0b14090b6b460b260) = box27034_8_gram129_run0 :=
  box27034_8_gram129_run0_eq

private def box27034_8_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram129_run0 0 0 4 6 (-184002584813056) false).map Grid.toRows)
private def box27034_8_gram129_left : Option (Grid 12) := box27034_8_gram129_leftRows.map Grid.ofRows
private theorem box27034_8_gram129_left_eq : splitChild? row27034Orientation.signs box27034_8_gram129_run0 0 0 4 6 (-184002584813056) false = box27034_8_gram129_left := by decide +kernel

private def box27034_8_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram129_run0 0 0 4 6 (-184002584813056) true).map Grid.toRows)
private def box27034_8_gram129_right : Option (Grid 12) := box27034_8_gram129_rightRows.map Grid.ofRows
private theorem box27034_8_gram129_right_eq : splitChild? row27034Orientation.signs box27034_8_gram129_run0 0 0 4 6 (-184002584813056) true = box27034_8_gram129_right := by decide +kernel

private def box27034_8_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram129_left.bind (run row27034Orientation.signs 6 0x906292b090b4b96490636340))).map Grid.toRows)
private def box27034_8_gram130_run0 : Option (Grid 12) := box27034_8_gram130_run0Rows.map Grid.ofRows
private theorem box27034_8_gram130_run0_eq : (box27034_8_gram129_left.bind (run row27034Orientation.signs 6 0x906292b090b4b96490636340)) = box27034_8_gram130_run0 := by decide +kernel

private theorem box27034_8_gram130_run : box27034_8_gram129_left.bind (run row27034Orientation.signs 6 0x906292b090b4b96490636340) = box27034_8_gram130_run0 :=
  box27034_8_gram130_run0_eq

def box27034_8_gram130 : Tree 12 := .close 6 0x906292b090b4b96490636340
private theorem box27034_8_gram130_checked : box27034_8_gram130.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram129_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram130_run (by decide +kernel)

private def box27034_8_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram129_right.bind (run row27034Orientation.signs 3 0xb094b964b460))).map Grid.toRows)
private def box27034_8_gram131_run0 : Option (Grid 12) := box27034_8_gram131_run0Rows.map Grid.ofRows
private theorem box27034_8_gram131_run0_eq : (box27034_8_gram129_right.bind (run row27034Orientation.signs 3 0xb094b964b460)) = box27034_8_gram131_run0 := by decide +kernel

private theorem box27034_8_gram131_run : box27034_8_gram129_right.bind (run row27034Orientation.signs 3 0xb094b964b460) = box27034_8_gram131_run0 :=
  box27034_8_gram131_run0_eq

def box27034_8_gram131 : Tree 12 := .close 3 0xb094b964b460
private theorem box27034_8_gram131_checked : box27034_8_gram131.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram129_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram131_run (by decide +kernel)

def box27034_8_gram129 : Tree 12 := .split 8 0x93646310614061b0b14090b6b460b260 4 6 (-184002584813056) box27034_8_gram130 box27034_8_gram131
private theorem box27034_8_gram129_checked : box27034_8_gram129.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram128_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram129_run box27034_8_gram129_left_eq box27034_8_gram129_right_eq box27034_8_gram130_checked box27034_8_gram131_checked

private def box27034_8_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram128_right.bind (run row27034Orientation.signs 2 0x90b6b260))).map Grid.toRows)
private def box27034_8_gram132_run0 : Option (Grid 12) := box27034_8_gram132_run0Rows.map Grid.ofRows
private theorem box27034_8_gram132_run0_eq : (box27034_8_gram128_right.bind (run row27034Orientation.signs 2 0x90b6b260)) = box27034_8_gram132_run0 := by decide +kernel

private theorem box27034_8_gram132_run : box27034_8_gram128_right.bind (run row27034Orientation.signs 2 0x90b6b260) = box27034_8_gram132_run0 :=
  box27034_8_gram132_run0_eq

private def box27034_8_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram132_run0 0 0 4 6 (-184002584813056) false).map Grid.toRows)
private def box27034_8_gram132_left : Option (Grid 12) := box27034_8_gram132_leftRows.map Grid.ofRows
private theorem box27034_8_gram132_left_eq : splitChild? row27034Orientation.signs box27034_8_gram132_run0 0 0 4 6 (-184002584813056) false = box27034_8_gram132_left := by decide +kernel

private def box27034_8_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram132_run0 0 0 4 6 (-184002584813056) true).map Grid.toRows)
private def box27034_8_gram132_right : Option (Grid 12) := box27034_8_gram132_rightRows.map Grid.ofRows
private theorem box27034_8_gram132_right_eq : splitChild? row27034Orientation.signs box27034_8_gram132_run0 0 0 4 6 (-184002584813056) true = box27034_8_gram132_right := by decide +kernel

private def box27034_8_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram132_left.bind (run row27034Orientation.signs 9 0xb940b92090b4b964906292b6b496b964b460))).map Grid.toRows)
private def box27034_8_gram133_run0 : Option (Grid 12) := box27034_8_gram133_run0Rows.map Grid.ofRows
private theorem box27034_8_gram133_run0_eq : (box27034_8_gram132_left.bind (run row27034Orientation.signs 9 0xb940b92090b4b964906292b6b496b964b460)) = box27034_8_gram133_run0 := by decide +kernel

private theorem box27034_8_gram133_run : box27034_8_gram132_left.bind (run row27034Orientation.signs 9 0xb940b92090b4b964906292b6b496b964b460) = box27034_8_gram133_run0 :=
  box27034_8_gram133_run0_eq

def box27034_8_gram133 : Tree 12 := .close 9 0xb940b92090b4b964906292b6b496b964b460
private theorem box27034_8_gram133_checked : box27034_8_gram133.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram132_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram133_run (by decide +kernel)

private def box27034_8_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram132_right.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b460))).map Grid.toRows)
private def box27034_8_gram134_run0 : Option (Grid 12) := box27034_8_gram134_run0Rows.map Grid.ofRows
private theorem box27034_8_gram134_run0_eq : (box27034_8_gram132_right.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b460)) = box27034_8_gram134_run0 := by decide +kernel

private theorem box27034_8_gram134_run : box27034_8_gram132_right.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b460) = box27034_8_gram134_run0 :=
  box27034_8_gram134_run0_eq

def box27034_8_gram134 : Tree 12 := .close 6 0x209692b490b4b96442b0b460
private theorem box27034_8_gram134_checked : box27034_8_gram134.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram132_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram134_run (by decide +kernel)

def box27034_8_gram132 : Tree 12 := .split 2 0x90b6b260 4 6 (-184002584813056) box27034_8_gram133 box27034_8_gram134
private theorem box27034_8_gram132_checked : box27034_8_gram132.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram128_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram132_run box27034_8_gram132_left_eq box27034_8_gram132_right_eq box27034_8_gram133_checked box27034_8_gram134_checked

def box27034_8_gram128 : Tree 12 := .split 0 0x0 0 6 (91561698861648) box27034_8_gram129 box27034_8_gram132
private theorem box27034_8_gram128_checked : box27034_8_gram128.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram127_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram128_run box27034_8_gram128_left_eq box27034_8_gram128_right_eq box27034_8_gram129_checked box27034_8_gram132_checked

private def box27034_8_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram127_right.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_8_gram135_run0 : Option (Grid 12) := box27034_8_gram135_run0Rows.map Grid.ofRows
private theorem box27034_8_gram135_run0_eq : (box27034_8_gram127_right.bind (run row27034Orientation.signs 1 0xb410)) = box27034_8_gram135_run0 := by decide +kernel

private theorem box27034_8_gram135_run : box27034_8_gram127_right.bind (run row27034Orientation.signs 1 0xb410) = box27034_8_gram135_run0 :=
  box27034_8_gram135_run0_eq

private def box27034_8_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram135_run0 0 0 0 6 (91561698861648) false).map Grid.toRows)
private def box27034_8_gram135_left : Option (Grid 12) := box27034_8_gram135_leftRows.map Grid.ofRows
private theorem box27034_8_gram135_left_eq : splitChild? row27034Orientation.signs box27034_8_gram135_run0 0 0 0 6 (91561698861648) false = box27034_8_gram135_left := by decide +kernel

private def box27034_8_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram135_run0 0 0 0 6 (91561698861648) true).map Grid.toRows)
private def box27034_8_gram135_right : Option (Grid 12) := box27034_8_gram135_rightRows.map Grid.ofRows
private theorem box27034_8_gram135_right_eq : splitChild? row27034Orientation.signs box27034_8_gram135_run0 0 0 0 6 (91561698861648) true = box27034_8_gram135_right := by decide +kernel

private def box27034_8_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram135_left.bind (run row27034Orientation.signs 4 0xb496b94090b6b460))).map Grid.toRows)
private def box27034_8_gram136_run0 : Option (Grid 12) := box27034_8_gram136_run0Rows.map Grid.ofRows
private theorem box27034_8_gram136_run0_eq : (box27034_8_gram135_left.bind (run row27034Orientation.signs 4 0xb496b94090b6b460)) = box27034_8_gram136_run0 := by decide +kernel

private theorem box27034_8_gram136_run : box27034_8_gram135_left.bind (run row27034Orientation.signs 4 0xb496b94090b6b460) = box27034_8_gram136_run0 :=
  box27034_8_gram136_run0_eq

def box27034_8_gram136 : Tree 12 := .close 4 0xb496b94090b6b460
private theorem box27034_8_gram136_checked : box27034_8_gram136.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram135_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram136_run (by decide +kernel)

private def box27034_8_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram135_right.bind (run row27034Orientation.signs 3 0x90b6b460b260))).map Grid.toRows)
private def box27034_8_gram137_run0 : Option (Grid 12) := box27034_8_gram137_run0Rows.map Grid.ofRows
private theorem box27034_8_gram137_run0_eq : (box27034_8_gram135_right.bind (run row27034Orientation.signs 3 0x90b6b460b260)) = box27034_8_gram137_run0 := by decide +kernel

private theorem box27034_8_gram137_run : box27034_8_gram135_right.bind (run row27034Orientation.signs 3 0x90b6b460b260) = box27034_8_gram137_run0 :=
  box27034_8_gram137_run0_eq

private def box27034_8_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram137_run0 0 0 4 6 (-184002584813056) false).map Grid.toRows)
private def box27034_8_gram137_left : Option (Grid 12) := box27034_8_gram137_leftRows.map Grid.ofRows
private theorem box27034_8_gram137_left_eq : splitChild? row27034Orientation.signs box27034_8_gram137_run0 0 0 4 6 (-184002584813056) false = box27034_8_gram137_left := by decide +kernel

private def box27034_8_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram137_run0 0 0 4 6 (-184002584813056) true).map Grid.toRows)
private def box27034_8_gram137_right : Option (Grid 12) := box27034_8_gram137_rightRows.map Grid.ofRows
private theorem box27034_8_gram137_right_eq : splitChild? row27034Orientation.signs box27034_8_gram137_run0 0 0 4 6 (-184002584813056) true = box27034_8_gram137_right := by decide +kernel

private def box27034_8_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram137_left.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b496))).map Grid.toRows)
private def box27034_8_gram138_run0 : Option (Grid 12) := box27034_8_gram138_run0Rows.map Grid.ofRows
private theorem box27034_8_gram138_run0_eq : (box27034_8_gram137_left.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b496)) = box27034_8_gram138_run0 := by decide +kernel

private theorem box27034_8_gram138_run : box27034_8_gram137_left.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b496) = box27034_8_gram138_run0 :=
  box27034_8_gram138_run0_eq

def box27034_8_gram138 : Tree 12 := .close 6 0xb960b92092b690b4b964b496
private theorem box27034_8_gram138_checked : box27034_8_gram138.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram137_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram138_run (by decide +kernel)

private def box27034_8_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram137_right.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b460))).map Grid.toRows)
private def box27034_8_gram139_run0 : Option (Grid 12) := box27034_8_gram139_run0Rows.map Grid.ofRows
private theorem box27034_8_gram139_run0_eq : (box27034_8_gram137_right.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b460)) = box27034_8_gram139_run0 := by decide +kernel

private theorem box27034_8_gram139_run : box27034_8_gram137_right.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b460) = box27034_8_gram139_run0 :=
  box27034_8_gram139_run0_eq

def box27034_8_gram139 : Tree 12 := .close 6 0x209692b490b4b96442b0b460
private theorem box27034_8_gram139_checked : box27034_8_gram139.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram137_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram139_run (by decide +kernel)

def box27034_8_gram137 : Tree 12 := .split 3 0x90b6b460b260 4 6 (-184002584813056) box27034_8_gram138 box27034_8_gram139
private theorem box27034_8_gram137_checked : box27034_8_gram137.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram135_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram137_run box27034_8_gram137_left_eq box27034_8_gram137_right_eq box27034_8_gram138_checked box27034_8_gram139_checked

def box27034_8_gram135 : Tree 12 := .split 1 0xb410 0 6 (91561698861648) box27034_8_gram136 box27034_8_gram137
private theorem box27034_8_gram135_checked : box27034_8_gram135.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram127_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram135_run box27034_8_gram135_left_eq box27034_8_gram135_right_eq box27034_8_gram136_checked box27034_8_gram137_checked

def box27034_8_gram127 : Tree 12 := .split 1 0xb496 0 11 (42269787852093) box27034_8_gram128 box27034_8_gram135
private theorem box27034_8_gram127_checked : box27034_8_gram127.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram126_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram127_run box27034_8_gram127_left_eq box27034_8_gram127_right_eq box27034_8_gram128_checked box27034_8_gram135_checked

private theorem box27034_8_gram140_run : box27034_8_gram126_right.bind (run row27034Orientation.signs 0 0x0) = box27034_8_gram126_right :=
  run_from_zero row27034Orientation.signs 0 box27034_8_gram126_right

private def box27034_8_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram126_right 0 0 0 11 (42269787852093) false).map Grid.toRows)
private def box27034_8_gram140_left : Option (Grid 12) := box27034_8_gram140_leftRows.map Grid.ofRows
private theorem box27034_8_gram140_left_eq : splitChild? row27034Orientation.signs box27034_8_gram126_right 0 0 0 11 (42269787852093) false = box27034_8_gram140_left := by decide +kernel

private def box27034_8_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram126_right 0 0 0 11 (42269787852093) true).map Grid.toRows)
private def box27034_8_gram140_right : Option (Grid 12) := box27034_8_gram140_rightRows.map Grid.ofRows
private theorem box27034_8_gram140_right_eq : splitChild? row27034Orientation.signs box27034_8_gram126_right 0 0 0 11 (42269787852093) true = box27034_8_gram140_right := by decide +kernel

private def box27034_8_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram140_left.bind (run row27034Orientation.signs 14 0x6420429692b3b96393646340631032b061b0b340b14042b0b460b260))).map Grid.toRows)
private def box27034_8_gram141_run0 : Option (Grid 12) := box27034_8_gram141_run0Rows.map Grid.ofRows
private theorem box27034_8_gram141_run0_eq : (box27034_8_gram140_left.bind (run row27034Orientation.signs 14 0x6420429692b3b96393646340631032b061b0b340b14042b0b460b260)) = box27034_8_gram141_run0 := by decide +kernel

private theorem box27034_8_gram141_run : box27034_8_gram140_left.bind (run row27034Orientation.signs 14 0x6420429692b3b96393646340631032b061b0b340b14042b0b460b260) = box27034_8_gram141_run0 :=
  box27034_8_gram141_run0_eq

def box27034_8_gram141 : Tree 12 := .close 14 0x6420429692b3b96393646340631032b061b0b340b14042b0b460b260
private theorem box27034_8_gram141_checked : box27034_8_gram141.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram140_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram141_run (by decide +kernel)

private def box27034_8_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram140_right.bind (run row27034Orientation.signs 13 0x429692b3b96393646340631032b061b0b340b14042b0b460b260))).map Grid.toRows)
private def box27034_8_gram142_run0 : Option (Grid 12) := box27034_8_gram142_run0Rows.map Grid.ofRows
private theorem box27034_8_gram142_run0_eq : (box27034_8_gram140_right.bind (run row27034Orientation.signs 13 0x429692b3b96393646340631032b061b0b340b14042b0b460b260)) = box27034_8_gram142_run0 := by decide +kernel

private theorem box27034_8_gram142_run : box27034_8_gram140_right.bind (run row27034Orientation.signs 13 0x429692b3b96393646340631032b061b0b340b14042b0b460b260) = box27034_8_gram142_run0 :=
  box27034_8_gram142_run0_eq

def box27034_8_gram142 : Tree 12 := .close 13 0x429692b3b96393646340631032b061b0b340b14042b0b460b260
private theorem box27034_8_gram142_checked : box27034_8_gram142.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram140_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram142_run (by decide +kernel)

def box27034_8_gram140 : Tree 12 := .split 0 0x0 0 11 (42269787852093) box27034_8_gram141 box27034_8_gram142
private theorem box27034_8_gram140_checked : box27034_8_gram140.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram126_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram140_run box27034_8_gram140_left_eq box27034_8_gram140_right_eq box27034_8_gram141_checked box27034_8_gram142_checked

def box27034_8_gram126 : Tree 12 := .split 1 0x6140 4 6 (-160892363325204) box27034_8_gram127 box27034_8_gram140
private theorem box27034_8_gram126_checked : box27034_8_gram126.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram122_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram126_run box27034_8_gram126_left_eq box27034_8_gram126_right_eq box27034_8_gram127_checked box27034_8_gram140_checked

def box27034_8_gram122 : Tree 12 := .split 1 0xb410 0 6 (68451477373796) box27034_8_gram123 box27034_8_gram126
private theorem box27034_8_gram122_checked : box27034_8_gram122.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram121_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram122_run box27034_8_gram122_left_eq box27034_8_gram122_right_eq box27034_8_gram123_checked box27034_8_gram126_checked

private theorem box27034_8_gram143_run : box27034_8_gram121_right.bind (run row27034Orientation.signs 0 0x0) = box27034_8_gram121_right :=
  run_from_zero row27034Orientation.signs 0 box27034_8_gram121_right

private def box27034_8_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram121_right 0 0 0 6 (68451477373796) false).map Grid.toRows)
private def box27034_8_gram143_left : Option (Grid 12) := box27034_8_gram143_leftRows.map Grid.ofRows
private theorem box27034_8_gram143_left_eq : splitChild? row27034Orientation.signs box27034_8_gram121_right 0 0 0 6 (68451477373796) false = box27034_8_gram143_left := by decide +kernel

private def box27034_8_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram121_right 0 0 0 6 (68451477373796) true).map Grid.toRows)
private def box27034_8_gram143_right : Option (Grid 12) := box27034_8_gram143_rightRows.map Grid.ofRows
private theorem box27034_8_gram143_right_eq : splitChild? row27034Orientation.signs box27034_8_gram121_right 0 0 0 6 (68451477373796) true = box27034_8_gram143_right := by decide +kernel

private theorem box27034_8_gram144_run : box27034_8_gram143_left.bind (run row27034Orientation.signs 0 0x0) = box27034_8_gram143_left :=
  run_from_zero row27034Orientation.signs 0 box27034_8_gram143_left

private def box27034_8_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram143_left 0 0 4 6 (-160892363325204) false).map Grid.toRows)
private def box27034_8_gram144_left : Option (Grid 12) := box27034_8_gram144_leftRows.map Grid.ofRows
private theorem box27034_8_gram144_left_eq : splitChild? row27034Orientation.signs box27034_8_gram143_left 0 0 4 6 (-160892363325204) false = box27034_8_gram144_left := by decide +kernel

private def box27034_8_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram143_left 0 0 4 6 (-160892363325204) true).map Grid.toRows)
private def box27034_8_gram144_right : Option (Grid 12) := box27034_8_gram144_rightRows.map Grid.ofRows
private theorem box27034_8_gram144_right_eq : splitChild? row27034Orientation.signs box27034_8_gram143_left 0 0 4 6 (-160892363325204) true = box27034_8_gram144_right := by decide +kernel

private def box27034_8_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram144_left.bind (run row27034Orientation.signs 1 0xb496))).map Grid.toRows)
private def box27034_8_gram145_run0 : Option (Grid 12) := box27034_8_gram145_run0Rows.map Grid.ofRows
private theorem box27034_8_gram145_run0_eq : (box27034_8_gram144_left.bind (run row27034Orientation.signs 1 0xb496)) = box27034_8_gram145_run0 := by decide +kernel

private theorem box27034_8_gram145_run : box27034_8_gram144_left.bind (run row27034Orientation.signs 1 0xb496) = box27034_8_gram145_run0 :=
  box27034_8_gram145_run0_eq

private def box27034_8_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram145_run0 0 0 0 11 (89367793123183) false).map Grid.toRows)
private def box27034_8_gram145_left : Option (Grid 12) := box27034_8_gram145_leftRows.map Grid.ofRows
private theorem box27034_8_gram145_left_eq : splitChild? row27034Orientation.signs box27034_8_gram145_run0 0 0 0 11 (89367793123183) false = box27034_8_gram145_left := by decide +kernel

private def box27034_8_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram145_run0 0 0 0 11 (89367793123183) true).map Grid.toRows)
private def box27034_8_gram145_right : Option (Grid 12) := box27034_8_gram145_rightRows.map Grid.ofRows
private theorem box27034_8_gram145_right_eq : splitChild? row27034Orientation.signs box27034_8_gram145_run0 0 0 0 11 (89367793123183) true = box27034_8_gram145_right := by decide +kernel

private def box27034_8_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram145_left.bind (run row27034Orientation.signs 3 0xb31090b6b410))).map Grid.toRows)
private def box27034_8_gram146_run0 : Option (Grid 12) := box27034_8_gram146_run0Rows.map Grid.ofRows
private theorem box27034_8_gram146_run0_eq : (box27034_8_gram145_left.bind (run row27034Orientation.signs 3 0xb31090b6b410)) = box27034_8_gram146_run0 := by decide +kernel

private theorem box27034_8_gram146_run : box27034_8_gram145_left.bind (run row27034Orientation.signs 3 0xb31090b6b410) = box27034_8_gram146_run0 :=
  box27034_8_gram146_run0_eq

private def box27034_8_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram146_run0 0 0 0 6 (45341255885944) false).map Grid.toRows)
private def box27034_8_gram146_left : Option (Grid 12) := box27034_8_gram146_leftRows.map Grid.ofRows
private theorem box27034_8_gram146_left_eq : splitChild? row27034Orientation.signs box27034_8_gram146_run0 0 0 0 6 (45341255885944) false = box27034_8_gram146_left := by decide +kernel

private def box27034_8_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram146_run0 0 0 0 6 (45341255885944) true).map Grid.toRows)
private def box27034_8_gram146_right : Option (Grid 12) := box27034_8_gram146_rightRows.map Grid.ofRows
private theorem box27034_8_gram146_right_eq : splitChild? row27034Orientation.signs box27034_8_gram146_run0 0 0 0 6 (45341255885944) true = box27034_8_gram146_right := by decide +kernel

private def box27034_8_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram146_left.bind (run row27034Orientation.signs 7 0x309693b490b46394b96464b0b460))).map Grid.toRows)
private def box27034_8_gram147_run0 : Option (Grid 12) := box27034_8_gram147_run0Rows.map Grid.ofRows
private theorem box27034_8_gram147_run0_eq : (box27034_8_gram146_left.bind (run row27034Orientation.signs 7 0x309693b490b46394b96464b0b460)) = box27034_8_gram147_run0 := by decide +kernel

private theorem box27034_8_gram147_run : box27034_8_gram146_left.bind (run row27034Orientation.signs 7 0x309693b490b46394b96464b0b460) = box27034_8_gram147_run0 :=
  box27034_8_gram147_run0_eq

def box27034_8_gram147 : Tree 12 := .close 7 0x309693b490b46394b96464b0b460
private theorem box27034_8_gram147_checked : box27034_8_gram147.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram146_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram147_run (by decide +kernel)

private def box27034_8_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram146_right.bind (run row27034Orientation.signs 3 0xb49664b0b460))).map Grid.toRows)
private def box27034_8_gram148_run0 : Option (Grid 12) := box27034_8_gram148_run0Rows.map Grid.ofRows
private theorem box27034_8_gram148_run0_eq : (box27034_8_gram146_right.bind (run row27034Orientation.signs 3 0xb49664b0b460)) = box27034_8_gram148_run0 := by decide +kernel

private theorem box27034_8_gram148_run : box27034_8_gram146_right.bind (run row27034Orientation.signs 3 0xb49664b0b460) = box27034_8_gram148_run0 :=
  box27034_8_gram148_run0_eq

def box27034_8_gram148 : Tree 12 := .close 3 0xb49664b0b460
private theorem box27034_8_gram148_checked : box27034_8_gram148.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram146_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram148_run (by decide +kernel)

def box27034_8_gram146 : Tree 12 := .split 3 0xb31090b6b410 0 6 (45341255885944) box27034_8_gram147 box27034_8_gram148
private theorem box27034_8_gram146_checked : box27034_8_gram146.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram145_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram146_run box27034_8_gram146_left_eq box27034_8_gram146_right_eq box27034_8_gram147_checked box27034_8_gram148_checked

private def box27034_8_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram145_right.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_8_gram149_run0 : Option (Grid 12) := box27034_8_gram149_run0Rows.map Grid.ofRows
private theorem box27034_8_gram149_run0_eq : (box27034_8_gram145_right.bind (run row27034Orientation.signs 1 0xb410)) = box27034_8_gram149_run0 := by decide +kernel

private theorem box27034_8_gram149_run : box27034_8_gram145_right.bind (run row27034Orientation.signs 1 0xb410) = box27034_8_gram149_run0 :=
  box27034_8_gram149_run0_eq

private def box27034_8_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram149_run0 0 0 0 6 (45341255885944) false).map Grid.toRows)
private def box27034_8_gram149_left : Option (Grid 12) := box27034_8_gram149_leftRows.map Grid.ofRows
private theorem box27034_8_gram149_left_eq : splitChild? row27034Orientation.signs box27034_8_gram149_run0 0 0 0 6 (45341255885944) false = box27034_8_gram149_left := by decide +kernel

private def box27034_8_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram149_run0 0 0 0 6 (45341255885944) true).map Grid.toRows)
private def box27034_8_gram149_right : Option (Grid 12) := box27034_8_gram149_rightRows.map Grid.ofRows
private theorem box27034_8_gram149_right_eq : splitChild? row27034Orientation.signs box27034_8_gram149_run0 0 0 0 6 (45341255885944) true = box27034_8_gram149_right := by decide +kernel

private theorem box27034_8_gram150_run : box27034_8_gram149_left.bind (run row27034Orientation.signs 0 0x0) = box27034_8_gram149_left :=
  run_from_zero row27034Orientation.signs 0 box27034_8_gram149_left

private def box27034_8_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram149_left 0 0 4 6 (-184002584813056) false).map Grid.toRows)
private def box27034_8_gram150_left : Option (Grid 12) := box27034_8_gram150_leftRows.map Grid.ofRows
private theorem box27034_8_gram150_left_eq : splitChild? row27034Orientation.signs box27034_8_gram149_left 0 0 4 6 (-184002584813056) false = box27034_8_gram150_left := by decide +kernel

private def box27034_8_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram149_left 0 0 4 6 (-184002584813056) true).map Grid.toRows)
private def box27034_8_gram150_right : Option (Grid 12) := box27034_8_gram150_rightRows.map Grid.ofRows
private theorem box27034_8_gram150_right_eq : splitChild? row27034Orientation.signs box27034_8_gram149_left 0 0 4 6 (-184002584813056) true = box27034_8_gram150_right := by decide +kernel

private def box27034_8_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram150_left.bind (run row27034Orientation.signs 3 0x64b0b460b496))).map Grid.toRows)
private def box27034_8_gram151_run0 : Option (Grid 12) := box27034_8_gram151_run0Rows.map Grid.ofRows
private theorem box27034_8_gram151_run0_eq : (box27034_8_gram150_left.bind (run row27034Orientation.signs 3 0x64b0b460b496)) = box27034_8_gram151_run0 := by decide +kernel

private theorem box27034_8_gram151_run : box27034_8_gram150_left.bind (run row27034Orientation.signs 3 0x64b0b460b496) = box27034_8_gram151_run0 :=
  box27034_8_gram151_run0_eq

def box27034_8_gram151 : Tree 12 := .close 3 0x64b0b460b496
private theorem box27034_8_gram151_checked : box27034_8_gram151.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram150_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram151_run (by decide +kernel)

private def box27034_8_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram150_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_8_gram152_run0 : Option (Grid 12) := box27034_8_gram152_run0Rows.map Grid.ofRows
private theorem box27034_8_gram152_run0_eq : (box27034_8_gram150_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_8_gram152_run0 := by decide +kernel

private theorem box27034_8_gram152_run : box27034_8_gram150_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_8_gram152_run0 :=
  box27034_8_gram152_run0_eq

def box27034_8_gram152 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_8_gram152_checked : box27034_8_gram152.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram150_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram152_run (by decide +kernel)

def box27034_8_gram150 : Tree 12 := .split 0 0x0 4 6 (-184002584813056) box27034_8_gram151 box27034_8_gram152
private theorem box27034_8_gram150_checked : box27034_8_gram150.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram149_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram150_run box27034_8_gram150_left_eq box27034_8_gram150_right_eq box27034_8_gram151_checked box27034_8_gram152_checked

private theorem box27034_8_gram153_run : box27034_8_gram149_right.bind (run row27034Orientation.signs 0 0x0) = box27034_8_gram149_right :=
  run_from_zero row27034Orientation.signs 0 box27034_8_gram149_right

private def box27034_8_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram149_right 0 0 4 6 (-184002584813056) false).map Grid.toRows)
private def box27034_8_gram153_left : Option (Grid 12) := box27034_8_gram153_leftRows.map Grid.ofRows
private theorem box27034_8_gram153_left_eq : splitChild? row27034Orientation.signs box27034_8_gram149_right 0 0 4 6 (-184002584813056) false = box27034_8_gram153_left := by decide +kernel

private def box27034_8_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram149_right 0 0 4 6 (-184002584813056) true).map Grid.toRows)
private def box27034_8_gram153_right : Option (Grid 12) := box27034_8_gram153_rightRows.map Grid.ofRows
private theorem box27034_8_gram153_right_eq : splitChild? row27034Orientation.signs box27034_8_gram149_right 0 0 4 6 (-184002584813056) true = box27034_8_gram153_right := by decide +kernel

private def box27034_8_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram153_left.bind (run row27034Orientation.signs 3 0x64b0b460b496))).map Grid.toRows)
private def box27034_8_gram154_run0 : Option (Grid 12) := box27034_8_gram154_run0Rows.map Grid.ofRows
private theorem box27034_8_gram154_run0_eq : (box27034_8_gram153_left.bind (run row27034Orientation.signs 3 0x64b0b460b496)) = box27034_8_gram154_run0 := by decide +kernel

private theorem box27034_8_gram154_run : box27034_8_gram153_left.bind (run row27034Orientation.signs 3 0x64b0b460b496) = box27034_8_gram154_run0 :=
  box27034_8_gram154_run0_eq

def box27034_8_gram154 : Tree 12 := .close 3 0x64b0b460b496
private theorem box27034_8_gram154_checked : box27034_8_gram154.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram153_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram154_run (by decide +kernel)

private def box27034_8_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram153_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_8_gram155_run0 : Option (Grid 12) := box27034_8_gram155_run0Rows.map Grid.ofRows
private theorem box27034_8_gram155_run0_eq : (box27034_8_gram153_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_8_gram155_run0 := by decide +kernel

private theorem box27034_8_gram155_run : box27034_8_gram153_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_8_gram155_run0 :=
  box27034_8_gram155_run0_eq

def box27034_8_gram155 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_8_gram155_checked : box27034_8_gram155.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram153_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram155_run (by decide +kernel)

def box27034_8_gram153 : Tree 12 := .split 0 0x0 4 6 (-184002584813056) box27034_8_gram154 box27034_8_gram155
private theorem box27034_8_gram153_checked : box27034_8_gram153.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram149_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram153_run box27034_8_gram153_left_eq box27034_8_gram153_right_eq box27034_8_gram154_checked box27034_8_gram155_checked

def box27034_8_gram149 : Tree 12 := .split 1 0xb410 0 6 (45341255885944) box27034_8_gram150 box27034_8_gram153
private theorem box27034_8_gram149_checked : box27034_8_gram149.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram145_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram149_run box27034_8_gram149_left_eq box27034_8_gram149_right_eq box27034_8_gram150_checked box27034_8_gram153_checked

def box27034_8_gram145 : Tree 12 := .split 1 0xb496 0 11 (89367793123183) box27034_8_gram146 box27034_8_gram149
private theorem box27034_8_gram145_checked : box27034_8_gram145.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram144_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram145_run box27034_8_gram145_left_eq box27034_8_gram145_right_eq box27034_8_gram146_checked box27034_8_gram149_checked

private theorem box27034_8_gram156_run : box27034_8_gram144_right.bind (run row27034Orientation.signs 0 0x0) = box27034_8_gram144_right :=
  run_from_zero row27034Orientation.signs 0 box27034_8_gram144_right

private def box27034_8_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram144_right 0 0 0 11 (89367793123183) false).map Grid.toRows)
private def box27034_8_gram156_left : Option (Grid 12) := box27034_8_gram156_leftRows.map Grid.ofRows
private theorem box27034_8_gram156_left_eq : splitChild? row27034Orientation.signs box27034_8_gram144_right 0 0 0 11 (89367793123183) false = box27034_8_gram156_left := by decide +kernel

private def box27034_8_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram144_right 0 0 0 11 (89367793123183) true).map Grid.toRows)
private def box27034_8_gram156_right : Option (Grid 12) := box27034_8_gram156_rightRows.map Grid.ofRows
private theorem box27034_8_gram156_right_eq : splitChild? row27034Orientation.signs box27034_8_gram144_right 0 0 0 11 (89367793123183) true = box27034_8_gram156_right := by decide +kernel

private def box27034_8_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram156_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_8_gram157_run0 : Option (Grid 12) := box27034_8_gram157_run0Rows.map Grid.ofRows
private theorem box27034_8_gram157_run0_eq : (box27034_8_gram156_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_8_gram157_run0 := by decide +kernel

private theorem box27034_8_gram157_run : box27034_8_gram156_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_8_gram157_run0 :=
  box27034_8_gram157_run0_eq

private def box27034_8_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram157_run0 0 0 0 6 (45341255885944) false).map Grid.toRows)
private def box27034_8_gram157_left : Option (Grid 12) := box27034_8_gram157_leftRows.map Grid.ofRows
private theorem box27034_8_gram157_left_eq : splitChild? row27034Orientation.signs box27034_8_gram157_run0 0 0 0 6 (45341255885944) false = box27034_8_gram157_left := by decide +kernel

private def box27034_8_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram157_run0 0 0 0 6 (45341255885944) true).map Grid.toRows)
private def box27034_8_gram157_right : Option (Grid 12) := box27034_8_gram157_rightRows.map Grid.ofRows
private theorem box27034_8_gram157_right_eq : splitChild? row27034Orientation.signs box27034_8_gram157_run0 0 0 0 6 (45341255885944) true = box27034_8_gram157_right := by decide +kernel

private def box27034_8_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram157_left.bind (run row27034Orientation.signs 3 0xb49664b0b460))).map Grid.toRows)
private def box27034_8_gram158_run0 : Option (Grid 12) := box27034_8_gram158_run0Rows.map Grid.ofRows
private theorem box27034_8_gram158_run0_eq : (box27034_8_gram157_left.bind (run row27034Orientation.signs 3 0xb49664b0b460)) = box27034_8_gram158_run0 := by decide +kernel

private theorem box27034_8_gram158_run : box27034_8_gram157_left.bind (run row27034Orientation.signs 3 0xb49664b0b460) = box27034_8_gram158_run0 :=
  box27034_8_gram158_run0_eq

def box27034_8_gram158 : Tree 12 := .close 3 0xb49664b0b460
private theorem box27034_8_gram158_checked : box27034_8_gram158.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram157_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram158_run (by decide +kernel)

private def box27034_8_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram157_right.bind (run row27034Orientation.signs 3 0xb49664b0b460))).map Grid.toRows)
private def box27034_8_gram159_run0 : Option (Grid 12) := box27034_8_gram159_run0Rows.map Grid.ofRows
private theorem box27034_8_gram159_run0_eq : (box27034_8_gram157_right.bind (run row27034Orientation.signs 3 0xb49664b0b460)) = box27034_8_gram159_run0 := by decide +kernel

private theorem box27034_8_gram159_run : box27034_8_gram157_right.bind (run row27034Orientation.signs 3 0xb49664b0b460) = box27034_8_gram159_run0 :=
  box27034_8_gram159_run0_eq

def box27034_8_gram159 : Tree 12 := .close 3 0xb49664b0b460
private theorem box27034_8_gram159_checked : box27034_8_gram159.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram157_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram159_run (by decide +kernel)

def box27034_8_gram157 : Tree 12 := .split 1 0xb410 0 6 (45341255885944) box27034_8_gram158 box27034_8_gram159
private theorem box27034_8_gram157_checked : box27034_8_gram157.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram156_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram157_run box27034_8_gram157_left_eq box27034_8_gram157_right_eq box27034_8_gram158_checked box27034_8_gram159_checked

private def box27034_8_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram156_right.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_8_gram160_run0 : Option (Grid 12) := box27034_8_gram160_run0Rows.map Grid.ofRows
private theorem box27034_8_gram160_run0_eq : (box27034_8_gram156_right.bind (run row27034Orientation.signs 1 0xb410)) = box27034_8_gram160_run0 := by decide +kernel

private theorem box27034_8_gram160_run : box27034_8_gram156_right.bind (run row27034Orientation.signs 1 0xb410) = box27034_8_gram160_run0 :=
  box27034_8_gram160_run0_eq

private def box27034_8_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram160_run0 0 0 0 6 (45341255885944) false).map Grid.toRows)
private def box27034_8_gram160_left : Option (Grid 12) := box27034_8_gram160_leftRows.map Grid.ofRows
private theorem box27034_8_gram160_left_eq : splitChild? row27034Orientation.signs box27034_8_gram160_run0 0 0 0 6 (45341255885944) false = box27034_8_gram160_left := by decide +kernel

private def box27034_8_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram160_run0 0 0 0 6 (45341255885944) true).map Grid.toRows)
private def box27034_8_gram160_right : Option (Grid 12) := box27034_8_gram160_rightRows.map Grid.ofRows
private theorem box27034_8_gram160_right_eq : splitChild? row27034Orientation.signs box27034_8_gram160_run0 0 0 0 6 (45341255885944) true = box27034_8_gram160_right := by decide +kernel

private def box27034_8_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram160_left.bind (run row27034Orientation.signs 26 0x54b0b4605460b410b165504365b061b05460b165504365b061b0546050b6b165504361b05460b16565b061b050b6b16565b06140))).map Grid.toRows)
private def box27034_8_gram161_run0 : Option (Grid 12) := box27034_8_gram161_run0Rows.map Grid.ofRows
private theorem box27034_8_gram161_run0_eq : (box27034_8_gram160_left.bind (run row27034Orientation.signs 26 0x54b0b4605460b410b165504365b061b05460b165504365b061b0546050b6b165504361b05460b16565b061b050b6b16565b06140)) = box27034_8_gram161_run0 := by decide +kernel

private theorem box27034_8_gram161_run : box27034_8_gram160_left.bind (run row27034Orientation.signs 26 0x54b0b4605460b410b165504365b061b05460b165504365b061b0546050b6b165504361b05460b16565b061b050b6b16565b06140) = box27034_8_gram161_run0 :=
  box27034_8_gram161_run0_eq

def box27034_8_gram161 : Tree 12 := .close 26 0x54b0b4605460b410b165504365b061b05460b165504365b061b0546050b6b165504361b05460b16565b061b050b6b16565b06140
private theorem box27034_8_gram161_checked : box27034_8_gram161.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram160_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram161_run (by decide +kernel)

private theorem box27034_8_gram162_run : box27034_8_gram160_right.bind (run row27034Orientation.signs 0 0x0) = box27034_8_gram160_right :=
  run_from_zero row27034Orientation.signs 0 box27034_8_gram160_right

private def box27034_8_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram160_right 0 0 4 6 (-137782141837352) false).map Grid.toRows)
private def box27034_8_gram162_left : Option (Grid 12) := box27034_8_gram162_leftRows.map Grid.ofRows
private theorem box27034_8_gram162_left_eq : splitChild? row27034Orientation.signs box27034_8_gram160_right 0 0 4 6 (-137782141837352) false = box27034_8_gram162_left := by decide +kernel

private def box27034_8_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram160_right 0 0 4 6 (-137782141837352) true).map Grid.toRows)
private def box27034_8_gram162_right : Option (Grid 12) := box27034_8_gram162_rightRows.map Grid.ofRows
private theorem box27034_8_gram162_right_eq : splitChild? row27034Orientation.signs box27034_8_gram160_right 0 0 4 6 (-137782141837352) true = box27034_8_gram162_right := by decide +kernel

private def box27034_8_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram162_left.bind (run row27034Orientation.signs 3 0x64b0b460b496))).map Grid.toRows)
private def box27034_8_gram163_run0 : Option (Grid 12) := box27034_8_gram163_run0Rows.map Grid.ofRows
private theorem box27034_8_gram163_run0_eq : (box27034_8_gram162_left.bind (run row27034Orientation.signs 3 0x64b0b460b496)) = box27034_8_gram163_run0 := by decide +kernel

private theorem box27034_8_gram163_run : box27034_8_gram162_left.bind (run row27034Orientation.signs 3 0x64b0b460b496) = box27034_8_gram163_run0 :=
  box27034_8_gram163_run0_eq

def box27034_8_gram163 : Tree 12 := .close 3 0x64b0b460b496
private theorem box27034_8_gram163_checked : box27034_8_gram163.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram162_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram163_run (by decide +kernel)

private def box27034_8_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram162_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_8_gram164_run0 : Option (Grid 12) := box27034_8_gram164_run0Rows.map Grid.ofRows
private theorem box27034_8_gram164_run0_eq : (box27034_8_gram162_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_8_gram164_run0 := by decide +kernel

private theorem box27034_8_gram164_run : box27034_8_gram162_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_8_gram164_run0 :=
  box27034_8_gram164_run0_eq

def box27034_8_gram164 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_8_gram164_checked : box27034_8_gram164.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram162_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram164_run (by decide +kernel)

def box27034_8_gram162 : Tree 12 := .split 0 0x0 4 6 (-137782141837352) box27034_8_gram163 box27034_8_gram164
private theorem box27034_8_gram162_checked : box27034_8_gram162.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram160_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram162_run box27034_8_gram162_left_eq box27034_8_gram162_right_eq box27034_8_gram163_checked box27034_8_gram164_checked

def box27034_8_gram160 : Tree 12 := .split 1 0xb410 0 6 (45341255885944) box27034_8_gram161 box27034_8_gram162
private theorem box27034_8_gram160_checked : box27034_8_gram160.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram156_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram160_run box27034_8_gram160_left_eq box27034_8_gram160_right_eq box27034_8_gram161_checked box27034_8_gram162_checked

def box27034_8_gram156 : Tree 12 := .split 0 0x0 0 11 (89367793123183) box27034_8_gram157 box27034_8_gram160
private theorem box27034_8_gram156_checked : box27034_8_gram156.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram144_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram156_run box27034_8_gram156_left_eq box27034_8_gram156_right_eq box27034_8_gram157_checked box27034_8_gram160_checked

def box27034_8_gram144 : Tree 12 := .split 0 0x0 4 6 (-160892363325204) box27034_8_gram145 box27034_8_gram156
private theorem box27034_8_gram144_checked : box27034_8_gram144.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram143_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram144_run box27034_8_gram144_left_eq box27034_8_gram144_right_eq box27034_8_gram145_checked box27034_8_gram156_checked

private theorem box27034_8_gram165_run : box27034_8_gram143_right.bind (run row27034Orientation.signs 0 0x0) = box27034_8_gram143_right :=
  run_from_zero row27034Orientation.signs 0 box27034_8_gram143_right

private def box27034_8_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram143_right 0 0 4 6 (-160892363325204) false).map Grid.toRows)
private def box27034_8_gram165_left : Option (Grid 12) := box27034_8_gram165_leftRows.map Grid.ofRows
private theorem box27034_8_gram165_left_eq : splitChild? row27034Orientation.signs box27034_8_gram143_right 0 0 4 6 (-160892363325204) false = box27034_8_gram165_left := by decide +kernel

private def box27034_8_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram143_right 0 0 4 6 (-160892363325204) true).map Grid.toRows)
private def box27034_8_gram165_right : Option (Grid 12) := box27034_8_gram165_rightRows.map Grid.ofRows
private theorem box27034_8_gram165_right_eq : splitChild? row27034Orientation.signs box27034_8_gram143_right 0 0 4 6 (-160892363325204) true = box27034_8_gram165_right := by decide +kernel

private def box27034_8_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram165_left.bind (run row27034Orientation.signs 3 0xb49642966394))).map Grid.toRows)
private def box27034_8_gram166_run0 : Option (Grid 12) := box27034_8_gram166_run0Rows.map Grid.ofRows
private theorem box27034_8_gram166_run0_eq : (box27034_8_gram165_left.bind (run row27034Orientation.signs 3 0xb49642966394)) = box27034_8_gram166_run0 := by decide +kernel

private theorem box27034_8_gram166_run : box27034_8_gram165_left.bind (run row27034Orientation.signs 3 0xb49642966394) = box27034_8_gram166_run0 :=
  box27034_8_gram166_run0_eq

private def box27034_8_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram166_run0 0 0 0 11 (89367793123183) false).map Grid.toRows)
private def box27034_8_gram166_left : Option (Grid 12) := box27034_8_gram166_leftRows.map Grid.ofRows
private theorem box27034_8_gram166_left_eq : splitChild? row27034Orientation.signs box27034_8_gram166_run0 0 0 0 11 (89367793123183) false = box27034_8_gram166_left := by decide +kernel

private def box27034_8_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram166_run0 0 0 0 11 (89367793123183) true).map Grid.toRows)
private def box27034_8_gram166_right : Option (Grid 12) := box27034_8_gram166_rightRows.map Grid.ofRows
private theorem box27034_8_gram166_right_eq : splitChild? row27034Orientation.signs box27034_8_gram166_run0 0 0 0 11 (89367793123183) true = box27034_8_gram166_right := by decide +kernel

private def box27034_8_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram166_left.bind (run row27034Orientation.signs 3 0xb140b410b310))).map Grid.toRows)
private def box27034_8_gram167_run0 : Option (Grid 12) := box27034_8_gram167_run0Rows.map Grid.ofRows
private theorem box27034_8_gram167_run0_eq : (box27034_8_gram166_left.bind (run row27034Orientation.signs 3 0xb140b410b310)) = box27034_8_gram167_run0 := by decide +kernel

private theorem box27034_8_gram167_run : box27034_8_gram166_left.bind (run row27034Orientation.signs 3 0xb140b410b310) = box27034_8_gram167_run0 :=
  box27034_8_gram167_run0_eq

private def box27034_8_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram167_run0 0 0 0 6 (91561698861648) false).map Grid.toRows)
private def box27034_8_gram167_left : Option (Grid 12) := box27034_8_gram167_leftRows.map Grid.ofRows
private theorem box27034_8_gram167_left_eq : splitChild? row27034Orientation.signs box27034_8_gram167_run0 0 0 0 6 (91561698861648) false = box27034_8_gram167_left := by decide +kernel

private def box27034_8_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram167_run0 0 0 0 6 (91561698861648) true).map Grid.toRows)
private def box27034_8_gram167_right : Option (Grid 12) := box27034_8_gram167_rightRows.map Grid.ofRows
private theorem box27034_8_gram167_right_eq : splitChild? row27034Orientation.signs box27034_8_gram167_run0 0 0 0 6 (91561698861648) true = box27034_8_gram167_right := by decide +kernel

private def box27034_8_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram167_left.bind (run row27034Orientation.signs 3 0x904393646340))).map Grid.toRows)
private def box27034_8_gram168_run0 : Option (Grid 12) := box27034_8_gram168_run0Rows.map Grid.ofRows
private theorem box27034_8_gram168_run0_eq : (box27034_8_gram167_left.bind (run row27034Orientation.signs 3 0x904393646340)) = box27034_8_gram168_run0 := by decide +kernel

private theorem box27034_8_gram168_run : box27034_8_gram167_left.bind (run row27034Orientation.signs 3 0x904393646340) = box27034_8_gram168_run0 :=
  box27034_8_gram168_run0_eq

private def box27034_8_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram168_run0 0 0 4 6 (-184002584813056) false).map Grid.toRows)
private def box27034_8_gram168_left : Option (Grid 12) := box27034_8_gram168_leftRows.map Grid.ofRows
private theorem box27034_8_gram168_left_eq : splitChild? row27034Orientation.signs box27034_8_gram168_run0 0 0 4 6 (-184002584813056) false = box27034_8_gram168_left := by decide +kernel

private def box27034_8_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram168_run0 0 0 4 6 (-184002584813056) true).map Grid.toRows)
private def box27034_8_gram168_right : Option (Grid 12) := box27034_8_gram168_rightRows.map Grid.ofRows
private theorem box27034_8_gram168_right_eq : splitChild? row27034Orientation.signs box27034_8_gram168_run0 0 0 4 6 (-184002584813056) true = box27034_8_gram168_right := by decide +kernel

private def box27034_8_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram168_left.bind (run row27034Orientation.signs 11 0xb963b940b340634064b990b6b49693b46394b964b460))).map Grid.toRows)
private def box27034_8_gram169_run0 : Option (Grid 12) := box27034_8_gram169_run0Rows.map Grid.ofRows
private theorem box27034_8_gram169_run0_eq : (box27034_8_gram168_left.bind (run row27034Orientation.signs 11 0xb963b940b340634064b990b6b49693b46394b964b460)) = box27034_8_gram169_run0 := by decide +kernel

private theorem box27034_8_gram169_run : box27034_8_gram168_left.bind (run row27034Orientation.signs 11 0xb963b940b340634064b990b6b49693b46394b964b460) = box27034_8_gram169_run0 :=
  box27034_8_gram169_run0_eq

def box27034_8_gram169 : Tree 12 := .close 11 0xb963b940b340634064b990b6b49693b46394b964b460
private theorem box27034_8_gram169_checked : box27034_8_gram169.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram168_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram169_run (by decide +kernel)

private def box27034_8_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram168_right.bind (run row27034Orientation.signs 2 0xb064b460))).map Grid.toRows)
private def box27034_8_gram170_run0 : Option (Grid 12) := box27034_8_gram170_run0Rows.map Grid.ofRows
private theorem box27034_8_gram170_run0_eq : (box27034_8_gram168_right.bind (run row27034Orientation.signs 2 0xb064b460)) = box27034_8_gram170_run0 := by decide +kernel

private theorem box27034_8_gram170_run : box27034_8_gram168_right.bind (run row27034Orientation.signs 2 0xb064b460) = box27034_8_gram170_run0 :=
  box27034_8_gram170_run0_eq

def box27034_8_gram170 : Tree 12 := .close 2 0xb064b460
private theorem box27034_8_gram170_checked : box27034_8_gram170.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram168_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram170_run (by decide +kernel)

def box27034_8_gram168 : Tree 12 := .split 3 0x904393646340 4 6 (-184002584813056) box27034_8_gram169 box27034_8_gram170
private theorem box27034_8_gram168_checked : box27034_8_gram168.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram167_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram168_run box27034_8_gram168_left_eq box27034_8_gram168_right_eq box27034_8_gram169_checked box27034_8_gram170_checked

private def box27034_8_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram167_right.bind (run row27034Orientation.signs 6 0x321090b6936421b0b2606340))).map Grid.toRows)
private def box27034_8_gram171_run0 : Option (Grid 12) := box27034_8_gram171_run0Rows.map Grid.ofRows
private theorem box27034_8_gram171_run0_eq : (box27034_8_gram167_right.bind (run row27034Orientation.signs 6 0x321090b6936421b0b2606340)) = box27034_8_gram171_run0 := by decide +kernel

private theorem box27034_8_gram171_run : box27034_8_gram167_right.bind (run row27034Orientation.signs 6 0x321090b6936421b0b2606340) = box27034_8_gram171_run0 :=
  box27034_8_gram171_run0_eq

private def box27034_8_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram171_run0 0 0 4 6 (-184002584813056) false).map Grid.toRows)
private def box27034_8_gram171_left : Option (Grid 12) := box27034_8_gram171_leftRows.map Grid.ofRows
private theorem box27034_8_gram171_left_eq : splitChild? row27034Orientation.signs box27034_8_gram171_run0 0 0 4 6 (-184002584813056) false = box27034_8_gram171_left := by decide +kernel

private def box27034_8_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram171_run0 0 0 4 6 (-184002584813056) true).map Grid.toRows)
private def box27034_8_gram171_right : Option (Grid 12) := box27034_8_gram171_rightRows.map Grid.ofRows
private theorem box27034_8_gram171_right_eq : splitChild? row27034Orientation.signs box27034_8_gram171_run0 0 0 4 6 (-184002584813056) true = box27034_8_gram171_right := by decide +kernel

private def box27034_8_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram171_left.bind (run row27034Orientation.signs 14 0x62406420429692b3b96342609364423121b0b3406340b140b4966394))).map Grid.toRows)
private def box27034_8_gram172_run0 : Option (Grid 12) := box27034_8_gram172_run0Rows.map Grid.ofRows
private theorem box27034_8_gram172_run0_eq : (box27034_8_gram171_left.bind (run row27034Orientation.signs 14 0x62406420429692b3b96342609364423121b0b3406340b140b4966394)) = box27034_8_gram172_run0 := by decide +kernel

private theorem box27034_8_gram172_run : box27034_8_gram171_left.bind (run row27034Orientation.signs 14 0x62406420429692b3b96342609364423121b0b3406340b140b4966394) = box27034_8_gram172_run0 :=
  box27034_8_gram172_run0_eq

def box27034_8_gram172 : Tree 12 := .close 14 0x62406420429692b3b96342609364423121b0b3406340b140b4966394
private theorem box27034_8_gram172_checked : box27034_8_gram172.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram171_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram172_run (by decide +kernel)

private def box27034_8_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram171_right.bind (run row27034Orientation.signs 5 0xb094b9649063b4606340))).map Grid.toRows)
private def box27034_8_gram173_run0 : Option (Grid 12) := box27034_8_gram173_run0Rows.map Grid.ofRows
private theorem box27034_8_gram173_run0_eq : (box27034_8_gram171_right.bind (run row27034Orientation.signs 5 0xb094b9649063b4606340)) = box27034_8_gram173_run0 := by decide +kernel

private theorem box27034_8_gram173_run : box27034_8_gram171_right.bind (run row27034Orientation.signs 5 0xb094b9649063b4606340) = box27034_8_gram173_run0 :=
  box27034_8_gram173_run0_eq

def box27034_8_gram173 : Tree 12 := .close 5 0xb094b9649063b4606340
private theorem box27034_8_gram173_checked : box27034_8_gram173.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram171_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram173_run (by decide +kernel)

def box27034_8_gram171 : Tree 12 := .split 6 0x321090b6936421b0b2606340 4 6 (-184002584813056) box27034_8_gram172 box27034_8_gram173
private theorem box27034_8_gram171_checked : box27034_8_gram171.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram167_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram171_run box27034_8_gram171_left_eq box27034_8_gram171_right_eq box27034_8_gram172_checked box27034_8_gram173_checked

def box27034_8_gram167 : Tree 12 := .split 3 0xb140b410b310 0 6 (91561698861648) box27034_8_gram168 box27034_8_gram171
private theorem box27034_8_gram167_checked : box27034_8_gram167.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram166_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram167_run box27034_8_gram167_left_eq box27034_8_gram167_right_eq box27034_8_gram168_checked box27034_8_gram171_checked

private def box27034_8_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram166_right.bind (run row27034Orientation.signs 3 0xb140b410b310))).map Grid.toRows)
private def box27034_8_gram174_run0 : Option (Grid 12) := box27034_8_gram174_run0Rows.map Grid.ofRows
private theorem box27034_8_gram174_run0_eq : (box27034_8_gram166_right.bind (run row27034Orientation.signs 3 0xb140b410b310)) = box27034_8_gram174_run0 := by decide +kernel

private theorem box27034_8_gram174_run : box27034_8_gram166_right.bind (run row27034Orientation.signs 3 0xb140b410b310) = box27034_8_gram174_run0 :=
  box27034_8_gram174_run0_eq

private def box27034_8_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram174_run0 0 0 0 6 (91561698861648) false).map Grid.toRows)
private def box27034_8_gram174_left : Option (Grid 12) := box27034_8_gram174_leftRows.map Grid.ofRows
private theorem box27034_8_gram174_left_eq : splitChild? row27034Orientation.signs box27034_8_gram174_run0 0 0 0 6 (91561698861648) false = box27034_8_gram174_left := by decide +kernel

private def box27034_8_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram174_run0 0 0 0 6 (91561698861648) true).map Grid.toRows)
private def box27034_8_gram174_right : Option (Grid 12) := box27034_8_gram174_rightRows.map Grid.ofRows
private theorem box27034_8_gram174_right_eq : splitChild? row27034Orientation.signs box27034_8_gram174_run0 0 0 0 6 (91561698861648) true = box27034_8_gram174_right := by decide +kernel

private theorem box27034_8_gram175_run : box27034_8_gram174_left.bind (run row27034Orientation.signs 0 0x0) = box27034_8_gram174_left :=
  run_from_zero row27034Orientation.signs 0 box27034_8_gram174_left

private def box27034_8_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram174_left 0 0 4 6 (-184002584813056) false).map Grid.toRows)
private def box27034_8_gram175_left : Option (Grid 12) := box27034_8_gram175_leftRows.map Grid.ofRows
private theorem box27034_8_gram175_left_eq : splitChild? row27034Orientation.signs box27034_8_gram174_left 0 0 4 6 (-184002584813056) false = box27034_8_gram175_left := by decide +kernel

private def box27034_8_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram174_left 0 0 4 6 (-184002584813056) true).map Grid.toRows)
private def box27034_8_gram175_right : Option (Grid 12) := box27034_8_gram175_rightRows.map Grid.ofRows
private theorem box27034_8_gram175_right_eq : splitChild? row27034Orientation.signs box27034_8_gram174_left 0 0 4 6 (-184002584813056) true = box27034_8_gram175_right := by decide +kernel

private def box27034_8_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram175_left.bind (run row27034Orientation.signs 7 0x60949064904390b6936463406394))).map Grid.toRows)
private def box27034_8_gram176_run0 : Option (Grid 12) := box27034_8_gram176_run0Rows.map Grid.ofRows
private theorem box27034_8_gram176_run0_eq : (box27034_8_gram175_left.bind (run row27034Orientation.signs 7 0x60949064904390b6936463406394)) = box27034_8_gram176_run0 := by decide +kernel

private theorem box27034_8_gram176_run : box27034_8_gram175_left.bind (run row27034Orientation.signs 7 0x60949064904390b6936463406394) = box27034_8_gram176_run0 :=
  box27034_8_gram176_run0_eq

def box27034_8_gram176 : Tree 12 := .close 7 0x60949064904390b6936463406394
private theorem box27034_8_gram176_checked : box27034_8_gram176.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram175_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram176_run (by decide +kernel)

private def box27034_8_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram175_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_8_gram177_run0 : Option (Grid 12) := box27034_8_gram177_run0Rows.map Grid.ofRows
private theorem box27034_8_gram177_run0_eq : (box27034_8_gram175_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_8_gram177_run0 := by decide +kernel

private theorem box27034_8_gram177_run : box27034_8_gram175_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_8_gram177_run0 :=
  box27034_8_gram177_run0_eq

def box27034_8_gram177 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_8_gram177_checked : box27034_8_gram177.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram175_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram177_run (by decide +kernel)

def box27034_8_gram175 : Tree 12 := .split 0 0x0 4 6 (-184002584813056) box27034_8_gram176 box27034_8_gram177
private theorem box27034_8_gram175_checked : box27034_8_gram175.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram174_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram175_run box27034_8_gram175_left_eq box27034_8_gram175_right_eq box27034_8_gram176_checked box27034_8_gram177_checked

private def box27034_8_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram174_right.bind (run row27034Orientation.signs 3 0x321021b0b260))).map Grid.toRows)
private def box27034_8_gram178_run0 : Option (Grid 12) := box27034_8_gram178_run0Rows.map Grid.ofRows
private theorem box27034_8_gram178_run0_eq : (box27034_8_gram174_right.bind (run row27034Orientation.signs 3 0x321021b0b260)) = box27034_8_gram178_run0 := by decide +kernel

private theorem box27034_8_gram178_run : box27034_8_gram174_right.bind (run row27034Orientation.signs 3 0x321021b0b260) = box27034_8_gram178_run0 :=
  box27034_8_gram178_run0_eq

private def box27034_8_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram178_run0 0 0 4 6 (-184002584813056) false).map Grid.toRows)
private def box27034_8_gram178_left : Option (Grid 12) := box27034_8_gram178_leftRows.map Grid.ofRows
private theorem box27034_8_gram178_left_eq : splitChild? row27034Orientation.signs box27034_8_gram178_run0 0 0 4 6 (-184002584813056) false = box27034_8_gram178_left := by decide +kernel

private def box27034_8_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram178_run0 0 0 4 6 (-184002584813056) true).map Grid.toRows)
private def box27034_8_gram178_right : Option (Grid 12) := box27034_8_gram178_rightRows.map Grid.ofRows
private theorem box27034_8_gram178_right_eq : splitChild? row27034Orientation.signs box27034_8_gram178_run0 0 0 4 6 (-184002584813056) true = box27034_8_gram178_right := by decide +kernel

private def box27034_8_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram178_left.bind (run row27034Orientation.signs 13 0x62406420429692b3b96342609364423121b06340b140b4966394))).map Grid.toRows)
private def box27034_8_gram179_run0 : Option (Grid 12) := box27034_8_gram179_run0Rows.map Grid.ofRows
private theorem box27034_8_gram179_run0_eq : (box27034_8_gram178_left.bind (run row27034Orientation.signs 13 0x62406420429692b3b96342609364423121b06340b140b4966394)) = box27034_8_gram179_run0 := by decide +kernel

private theorem box27034_8_gram179_run : box27034_8_gram178_left.bind (run row27034Orientation.signs 13 0x62406420429692b3b96342609364423121b06340b140b4966394) = box27034_8_gram179_run0 :=
  box27034_8_gram179_run0_eq

def box27034_8_gram179 : Tree 12 := .close 13 0x62406420429692b3b96342609364423121b06340b140b4966394
private theorem box27034_8_gram179_checked : box27034_8_gram179.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram178_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram179_run (by decide +kernel)

private def box27034_8_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram178_right.bind (run row27034Orientation.signs 10 0x9064904364b0b46090b6b9649364b064b4636340))).map Grid.toRows)
private def box27034_8_gram180_run0 : Option (Grid 12) := box27034_8_gram180_run0Rows.map Grid.ofRows
private theorem box27034_8_gram180_run0_eq : (box27034_8_gram178_right.bind (run row27034Orientation.signs 10 0x9064904364b0b46090b6b9649364b064b4636340)) = box27034_8_gram180_run0 := by decide +kernel

private theorem box27034_8_gram180_run : box27034_8_gram178_right.bind (run row27034Orientation.signs 10 0x9064904364b0b46090b6b9649364b064b4636340) = box27034_8_gram180_run0 :=
  box27034_8_gram180_run0_eq

def box27034_8_gram180 : Tree 12 := .close 10 0x9064904364b0b46090b6b9649364b064b4636340
private theorem box27034_8_gram180_checked : box27034_8_gram180.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram178_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram180_run (by decide +kernel)

def box27034_8_gram178 : Tree 12 := .split 3 0x321021b0b260 4 6 (-184002584813056) box27034_8_gram179 box27034_8_gram180
private theorem box27034_8_gram178_checked : box27034_8_gram178.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram174_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram178_run box27034_8_gram178_left_eq box27034_8_gram178_right_eq box27034_8_gram179_checked box27034_8_gram180_checked

def box27034_8_gram174 : Tree 12 := .split 3 0xb140b410b310 0 6 (91561698861648) box27034_8_gram175 box27034_8_gram178
private theorem box27034_8_gram174_checked : box27034_8_gram174.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram166_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram174_run box27034_8_gram174_left_eq box27034_8_gram174_right_eq box27034_8_gram175_checked box27034_8_gram178_checked

def box27034_8_gram166 : Tree 12 := .split 3 0xb49642966394 0 11 (89367793123183) box27034_8_gram167 box27034_8_gram174
private theorem box27034_8_gram166_checked : box27034_8_gram166.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram165_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram166_run box27034_8_gram166_left_eq box27034_8_gram166_right_eq box27034_8_gram167_checked box27034_8_gram174_checked

private theorem box27034_8_gram181_run : box27034_8_gram165_right.bind (run row27034Orientation.signs 0 0x0) = box27034_8_gram165_right :=
  run_from_zero row27034Orientation.signs 0 box27034_8_gram165_right

private def box27034_8_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram165_right 0 0 0 11 (89367793123183) false).map Grid.toRows)
private def box27034_8_gram181_left : Option (Grid 12) := box27034_8_gram181_leftRows.map Grid.ofRows
private theorem box27034_8_gram181_left_eq : splitChild? row27034Orientation.signs box27034_8_gram165_right 0 0 0 11 (89367793123183) false = box27034_8_gram181_left := by decide +kernel

private def box27034_8_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram165_right 0 0 0 11 (89367793123183) true).map Grid.toRows)
private def box27034_8_gram181_right : Option (Grid 12) := box27034_8_gram181_rightRows.map Grid.ofRows
private theorem box27034_8_gram181_right_eq : splitChild? row27034Orientation.signs box27034_8_gram165_right 0 0 0 11 (89367793123183) true = box27034_8_gram181_right := by decide +kernel

private def box27034_8_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram181_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_8_gram182_run0 : Option (Grid 12) := box27034_8_gram182_run0Rows.map Grid.ofRows
private theorem box27034_8_gram182_run0_eq : (box27034_8_gram181_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_8_gram182_run0 := by decide +kernel

private theorem box27034_8_gram182_run : box27034_8_gram181_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_8_gram182_run0 :=
  box27034_8_gram182_run0_eq

private def box27034_8_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram182_run0 0 0 0 6 (91561698861648) false).map Grid.toRows)
private def box27034_8_gram182_left : Option (Grid 12) := box27034_8_gram182_leftRows.map Grid.ofRows
private theorem box27034_8_gram182_left_eq : splitChild? row27034Orientation.signs box27034_8_gram182_run0 0 0 0 6 (91561698861648) false = box27034_8_gram182_left := by decide +kernel

private def box27034_8_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram182_run0 0 0 0 6 (91561698861648) true).map Grid.toRows)
private def box27034_8_gram182_right : Option (Grid 12) := box27034_8_gram182_rightRows.map Grid.ofRows
private theorem box27034_8_gram182_right_eq : splitChild? row27034Orientation.signs box27034_8_gram182_run0 0 0 0 6 (91561698861648) true = box27034_8_gram182_right := by decide +kernel

private def box27034_8_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram182_left.bind (run row27034Orientation.signs 5 0xb46064b9b49664b0b460))).map Grid.toRows)
private def box27034_8_gram183_run0 : Option (Grid 12) := box27034_8_gram183_run0Rows.map Grid.ofRows
private theorem box27034_8_gram183_run0_eq : (box27034_8_gram182_left.bind (run row27034Orientation.signs 5 0xb46064b9b49664b0b460)) = box27034_8_gram183_run0 := by decide +kernel

private theorem box27034_8_gram183_run : box27034_8_gram182_left.bind (run row27034Orientation.signs 5 0xb46064b9b49664b0b460) = box27034_8_gram183_run0 :=
  box27034_8_gram183_run0_eq

def box27034_8_gram183 : Tree 12 := .close 5 0xb46064b9b49664b0b460
private theorem box27034_8_gram183_checked : box27034_8_gram183.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram182_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram183_run (by decide +kernel)

private def box27034_8_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram182_right.bind (run row27034Orientation.signs 11 0x429692b3b340324064b9b964936442b0b460b2606340))).map Grid.toRows)
private def box27034_8_gram184_run0 : Option (Grid 12) := box27034_8_gram184_run0Rows.map Grid.ofRows
private theorem box27034_8_gram184_run0_eq : (box27034_8_gram182_right.bind (run row27034Orientation.signs 11 0x429692b3b340324064b9b964936442b0b460b2606340)) = box27034_8_gram184_run0 := by decide +kernel

private theorem box27034_8_gram184_run : box27034_8_gram182_right.bind (run row27034Orientation.signs 11 0x429692b3b340324064b9b964936442b0b460b2606340) = box27034_8_gram184_run0 :=
  box27034_8_gram184_run0_eq

def box27034_8_gram184 : Tree 12 := .close 11 0x429692b3b340324064b9b964936442b0b460b2606340
private theorem box27034_8_gram184_checked : box27034_8_gram184.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram182_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram184_run (by decide +kernel)

def box27034_8_gram182 : Tree 12 := .split 1 0xb410 0 6 (91561698861648) box27034_8_gram183 box27034_8_gram184
private theorem box27034_8_gram182_checked : box27034_8_gram182.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram181_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram182_run box27034_8_gram182_left_eq box27034_8_gram182_right_eq box27034_8_gram183_checked box27034_8_gram184_checked

private def box27034_8_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram181_right.bind (run row27034Orientation.signs 6 0x321021b0b260b130b410b310))).map Grid.toRows)
private def box27034_8_gram185_run0 : Option (Grid 12) := box27034_8_gram185_run0Rows.map Grid.ofRows
private theorem box27034_8_gram185_run0_eq : (box27034_8_gram181_right.bind (run row27034Orientation.signs 6 0x321021b0b260b130b410b310)) = box27034_8_gram185_run0 := by decide +kernel

private theorem box27034_8_gram185_run : box27034_8_gram181_right.bind (run row27034Orientation.signs 6 0x321021b0b260b130b410b310) = box27034_8_gram185_run0 :=
  box27034_8_gram185_run0_eq

private def box27034_8_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram185_run0 0 0 0 6 (91561698861648) false).map Grid.toRows)
private def box27034_8_gram185_left : Option (Grid 12) := box27034_8_gram185_leftRows.map Grid.ofRows
private theorem box27034_8_gram185_left_eq : splitChild? row27034Orientation.signs box27034_8_gram185_run0 0 0 0 6 (91561698861648) false = box27034_8_gram185_left := by decide +kernel

private def box27034_8_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram185_run0 0 0 0 6 (91561698861648) true).map Grid.toRows)
private def box27034_8_gram185_right : Option (Grid 12) := box27034_8_gram185_rightRows.map Grid.ofRows
private theorem box27034_8_gram185_right_eq : splitChild? row27034Orientation.signs box27034_8_gram185_run0 0 0 0 6 (91561698861648) true = box27034_8_gram185_right := by decide +kernel

private def box27034_8_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram185_left.bind (run row27034Orientation.signs 5 0x42b0423161b0b2604260))).map Grid.toRows)
private def box27034_8_gram186_run0 : Option (Grid 12) := box27034_8_gram186_run0Rows.map Grid.ofRows
private theorem box27034_8_gram186_run0_eq : (box27034_8_gram185_left.bind (run row27034Orientation.signs 5 0x42b0423161b0b2604260)) = box27034_8_gram186_run0 := by decide +kernel

private theorem box27034_8_gram186_run : box27034_8_gram185_left.bind (run row27034Orientation.signs 5 0x42b0423161b0b2604260) = box27034_8_gram186_run0 :=
  box27034_8_gram186_run0_eq

private def box27034_8_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram186_run0 0 0 4 6 (-137782141837352) false).map Grid.toRows)
private def box27034_8_gram186_left : Option (Grid 12) := box27034_8_gram186_leftRows.map Grid.ofRows
private theorem box27034_8_gram186_left_eq : splitChild? row27034Orientation.signs box27034_8_gram186_run0 0 0 4 6 (-137782141837352) false = box27034_8_gram186_left := by decide +kernel

private def box27034_8_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram186_run0 0 0 4 6 (-137782141837352) true).map Grid.toRows)
private def box27034_8_gram186_right : Option (Grid 12) := box27034_8_gram186_rightRows.map Grid.ofRows
private theorem box27034_8_gram186_right_eq : splitChild? row27034Orientation.signs box27034_8_gram186_run0 0 0 4 6 (-137782141837352) true = box27034_8_gram186_right := by decide +kernel

private def box27034_8_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram186_left.bind (run row27034Orientation.signs 5 0xb460642042b6b4964260))).map Grid.toRows)
private def box27034_8_gram187_run0 : Option (Grid 12) := box27034_8_gram187_run0Rows.map Grid.ofRows
private theorem box27034_8_gram187_run0_eq : (box27034_8_gram186_left.bind (run row27034Orientation.signs 5 0xb460642042b6b4964260)) = box27034_8_gram187_run0 := by decide +kernel

private theorem box27034_8_gram187_run : box27034_8_gram186_left.bind (run row27034Orientation.signs 5 0xb460642042b6b4964260) = box27034_8_gram187_run0 :=
  box27034_8_gram187_run0_eq

def box27034_8_gram187 : Tree 12 := .close 5 0xb460642042b6b4964260
private theorem box27034_8_gram187_checked : box27034_8_gram187.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram186_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram187_run (by decide +kernel)

private def box27034_8_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram186_right.bind (run row27034Orientation.signs 6 0xb064b4636340631061436340))).map Grid.toRows)
private def box27034_8_gram188_run0 : Option (Grid 12) := box27034_8_gram188_run0Rows.map Grid.ofRows
private theorem box27034_8_gram188_run0_eq : (box27034_8_gram186_right.bind (run row27034Orientation.signs 6 0xb064b4636340631061436340)) = box27034_8_gram188_run0 := by decide +kernel

private theorem box27034_8_gram188_run : box27034_8_gram186_right.bind (run row27034Orientation.signs 6 0xb064b4636340631061436340) = box27034_8_gram188_run0 :=
  box27034_8_gram188_run0_eq

def box27034_8_gram188 : Tree 12 := .close 6 0xb064b4636340631061436340
private theorem box27034_8_gram188_checked : box27034_8_gram188.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram186_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram188_run (by decide +kernel)

def box27034_8_gram186 : Tree 12 := .split 5 0x42b0423161b0b2604260 4 6 (-137782141837352) box27034_8_gram187 box27034_8_gram188
private theorem box27034_8_gram186_checked : box27034_8_gram186.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram185_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram186_run box27034_8_gram186_left_eq box27034_8_gram186_right_eq box27034_8_gram187_checked box27034_8_gram188_checked

private def box27034_8_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram185_right.bind (run row27034Orientation.signs 7 0x6310423121b0b260426061406120))).map Grid.toRows)
private def box27034_8_gram189_run0 : Option (Grid 12) := box27034_8_gram189_run0Rows.map Grid.ofRows
private theorem box27034_8_gram189_run0_eq : (box27034_8_gram185_right.bind (run row27034Orientation.signs 7 0x6310423121b0b260426061406120)) = box27034_8_gram189_run0 := by decide +kernel

private theorem box27034_8_gram189_run : box27034_8_gram185_right.bind (run row27034Orientation.signs 7 0x6310423121b0b260426061406120) = box27034_8_gram189_run0 :=
  box27034_8_gram189_run0_eq

private def box27034_8_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram189_run0 0 0 4 6 (-137782141837352) false).map Grid.toRows)
private def box27034_8_gram189_left : Option (Grid 12) := box27034_8_gram189_leftRows.map Grid.ofRows
private theorem box27034_8_gram189_left_eq : splitChild? row27034Orientation.signs box27034_8_gram189_run0 0 0 4 6 (-137782141837352) false = box27034_8_gram189_left := by decide +kernel

private def box27034_8_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram189_run0 0 0 4 6 (-137782141837352) true).map Grid.toRows)
private def box27034_8_gram189_right : Option (Grid 12) := box27034_8_gram189_rightRows.map Grid.ofRows
private theorem box27034_8_gram189_right_eq : splitChild? row27034Orientation.signs box27034_8_gram189_run0 0 0 4 6 (-137782141837352) true = box27034_8_gram189_right := by decide +kernel

private def box27034_8_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram189_left.bind (run row27034Orientation.signs 14 0xb460b4204296b06492b3b963b46363403240b4966394936442606340))).map Grid.toRows)
private def box27034_8_gram190_run0 : Option (Grid 12) := box27034_8_gram190_run0Rows.map Grid.ofRows
private theorem box27034_8_gram190_run0_eq : (box27034_8_gram189_left.bind (run row27034Orientation.signs 14 0xb460b4204296b06492b3b963b46363403240b4966394936442606340)) = box27034_8_gram190_run0 := by decide +kernel

private theorem box27034_8_gram190_run : box27034_8_gram189_left.bind (run row27034Orientation.signs 14 0xb460b4204296b06492b3b963b46363403240b4966394936442606340) = box27034_8_gram190_run0 :=
  box27034_8_gram190_run0_eq

def box27034_8_gram190 : Tree 12 := .close 14 0xb460b4204296b06492b3b963b46363403240b4966394936442606340
private theorem box27034_8_gram190_checked : box27034_8_gram190.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram189_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram190_run (by decide +kernel)

private def box27034_8_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram189_right.bind (run row27034Orientation.signs 15 0x90649053904350b19541b160b140614090b6b9649364b064b46361436340))).map Grid.toRows)
private def box27034_8_gram191_run0 : Option (Grid 12) := box27034_8_gram191_run0Rows.map Grid.ofRows
private theorem box27034_8_gram191_run0_eq : (box27034_8_gram189_right.bind (run row27034Orientation.signs 15 0x90649053904350b19541b160b140614090b6b9649364b064b46361436340)) = box27034_8_gram191_run0 := by decide +kernel

private theorem box27034_8_gram191_run : box27034_8_gram189_right.bind (run row27034Orientation.signs 15 0x90649053904350b19541b160b140614090b6b9649364b064b46361436340) = box27034_8_gram191_run0 :=
  box27034_8_gram191_run0_eq

def box27034_8_gram191 : Tree 12 := .close 15 0x90649053904350b19541b160b140614090b6b9649364b064b46361436340
private theorem box27034_8_gram191_checked : box27034_8_gram191.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram189_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram191_run (by decide +kernel)

def box27034_8_gram189 : Tree 12 := .split 7 0x6310423121b0b260426061406120 4 6 (-137782141837352) box27034_8_gram190 box27034_8_gram191
private theorem box27034_8_gram189_checked : box27034_8_gram189.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram185_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram189_run box27034_8_gram189_left_eq box27034_8_gram189_right_eq box27034_8_gram190_checked box27034_8_gram191_checked

def box27034_8_gram185 : Tree 12 := .split 6 0x321021b0b260b130b410b310 0 6 (91561698861648) box27034_8_gram186 box27034_8_gram189
private theorem box27034_8_gram185_checked : box27034_8_gram185.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram181_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram185_run box27034_8_gram185_left_eq box27034_8_gram185_right_eq box27034_8_gram186_checked box27034_8_gram189_checked

def box27034_8_gram181 : Tree 12 := .split 0 0x0 0 11 (89367793123183) box27034_8_gram182 box27034_8_gram185
private theorem box27034_8_gram181_checked : box27034_8_gram181.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram165_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram181_run box27034_8_gram181_left_eq box27034_8_gram181_right_eq box27034_8_gram182_checked box27034_8_gram185_checked

def box27034_8_gram165 : Tree 12 := .split 0 0x0 4 6 (-160892363325204) box27034_8_gram166 box27034_8_gram181
private theorem box27034_8_gram165_checked : box27034_8_gram165.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram143_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram165_run box27034_8_gram165_left_eq box27034_8_gram165_right_eq box27034_8_gram166_checked box27034_8_gram181_checked

def box27034_8_gram143 : Tree 12 := .split 0 0x0 0 6 (68451477373796) box27034_8_gram144 box27034_8_gram165
private theorem box27034_8_gram143_checked : box27034_8_gram143.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram121_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram143_run box27034_8_gram143_left_eq box27034_8_gram143_right_eq box27034_8_gram144_checked box27034_8_gram165_checked

def box27034_8_gram121 : Tree 12 := .split 2 0xb4966394 0 11 (65818790487638) box27034_8_gram122 box27034_8_gram143
private theorem box27034_8_gram121_checked : box27034_8_gram121.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram120_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram121_run box27034_8_gram121_left_eq box27034_8_gram121_right_eq box27034_8_gram122_checked box27034_8_gram143_checked

private theorem box27034_8_gram192_run : box27034_8_gram120_right.bind (run row27034Orientation.signs 0 0x0) = box27034_8_gram120_right :=
  run_from_zero row27034Orientation.signs 0 box27034_8_gram120_right

private def box27034_8_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram120_right 0 0 0 11 (65818790487638) false).map Grid.toRows)
private def box27034_8_gram192_left : Option (Grid 12) := box27034_8_gram192_leftRows.map Grid.ofRows
private theorem box27034_8_gram192_left_eq : splitChild? row27034Orientation.signs box27034_8_gram120_right 0 0 0 11 (65818790487638) false = box27034_8_gram192_left := by decide +kernel

private def box27034_8_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram120_right 0 0 0 11 (65818790487638) true).map Grid.toRows)
private def box27034_8_gram192_right : Option (Grid 12) := box27034_8_gram192_rightRows.map Grid.ofRows
private theorem box27034_8_gram192_right_eq : splitChild? row27034Orientation.signs box27034_8_gram120_right 0 0 0 11 (65818790487638) true = box27034_8_gram192_right := by decide +kernel

private def box27034_8_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram192_left.bind (run row27034Orientation.signs 1 0xb430))).map Grid.toRows)
private def box27034_8_gram193_run0 : Option (Grid 12) := box27034_8_gram193_run0Rows.map Grid.ofRows
private theorem box27034_8_gram193_run0_eq : (box27034_8_gram192_left.bind (run row27034Orientation.signs 1 0xb430)) = box27034_8_gram193_run0 := by decide +kernel

private theorem box27034_8_gram193_run : box27034_8_gram192_left.bind (run row27034Orientation.signs 1 0xb430) = box27034_8_gram193_run0 :=
  box27034_8_gram193_run0_eq

private def box27034_8_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram193_run0 0 0 0 6 (68451477373796) false).map Grid.toRows)
private def box27034_8_gram193_left : Option (Grid 12) := box27034_8_gram193_leftRows.map Grid.ofRows
private theorem box27034_8_gram193_left_eq : splitChild? row27034Orientation.signs box27034_8_gram193_run0 0 0 0 6 (68451477373796) false = box27034_8_gram193_left := by decide +kernel

private def box27034_8_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram193_run0 0 0 0 6 (68451477373796) true).map Grid.toRows)
private def box27034_8_gram193_right : Option (Grid 12) := box27034_8_gram193_rightRows.map Grid.ofRows
private theorem box27034_8_gram193_right_eq : splitChild? row27034Orientation.signs box27034_8_gram193_run0 0 0 0 6 (68451477373796) true = box27034_8_gram193_right := by decide +kernel

private def box27034_8_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram193_left.bind (run row27034Orientation.signs 15 0x40b5504154b0b460b41050b1b16061406143634063106143634061406320))).map Grid.toRows)
private def box27034_8_gram194_run0 : Option (Grid 12) := box27034_8_gram194_run0Rows.map Grid.ofRows
private theorem box27034_8_gram194_run0_eq : (box27034_8_gram193_left.bind (run row27034Orientation.signs 15 0x40b5504154b0b460b41050b1b16061406143634063106143634061406320)) = box27034_8_gram194_run0 := by decide +kernel

private theorem box27034_8_gram194_run : box27034_8_gram193_left.bind (run row27034Orientation.signs 15 0x40b5504154b0b460b41050b1b16061406143634063106143634061406320) = box27034_8_gram194_run0 :=
  box27034_8_gram194_run0_eq

def box27034_8_gram194 : Tree 12 := .close 15 0x40b5504154b0b460b41050b1b16061406143634063106143634061406320
private theorem box27034_8_gram194_checked : box27034_8_gram194.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram193_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram194_run (by decide +kernel)

private def box27034_8_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram193_right.bind (run row27034Orientation.signs 1 0x6320))).map Grid.toRows)
private def box27034_8_gram195_run0 : Option (Grid 12) := box27034_8_gram195_run0Rows.map Grid.ofRows
private theorem box27034_8_gram195_run0_eq : (box27034_8_gram193_right.bind (run row27034Orientation.signs 1 0x6320)) = box27034_8_gram195_run0 := by decide +kernel

private theorem box27034_8_gram195_run : box27034_8_gram193_right.bind (run row27034Orientation.signs 1 0x6320) = box27034_8_gram195_run0 :=
  box27034_8_gram195_run0_eq

private def box27034_8_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram195_run0 0 0 4 6 (-68451477373796) false).map Grid.toRows)
private def box27034_8_gram195_left : Option (Grid 12) := box27034_8_gram195_leftRows.map Grid.ofRows
private theorem box27034_8_gram195_left_eq : splitChild? row27034Orientation.signs box27034_8_gram195_run0 0 0 4 6 (-68451477373796) false = box27034_8_gram195_left := by decide +kernel

private def box27034_8_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram195_run0 0 0 4 6 (-68451477373796) true).map Grid.toRows)
private def box27034_8_gram195_right : Option (Grid 12) := box27034_8_gram195_rightRows.map Grid.ofRows
private theorem box27034_8_gram195_right_eq : splitChild? row27034Orientation.signs box27034_8_gram195_run0 0 0 4 6 (-68451477373796) true = box27034_8_gram195_right := by decide +kernel

private def box27034_8_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram195_left.bind (run row27034Orientation.signs 2 0x93646340))).map Grid.toRows)
private def box27034_8_gram196_run0 : Option (Grid 12) := box27034_8_gram196_run0Rows.map Grid.ofRows
private theorem box27034_8_gram196_run0_eq : (box27034_8_gram195_left.bind (run row27034Orientation.signs 2 0x93646340)) = box27034_8_gram196_run0 := by decide +kernel

private theorem box27034_8_gram196_run : box27034_8_gram195_left.bind (run row27034Orientation.signs 2 0x93646340) = box27034_8_gram196_run0 :=
  box27034_8_gram196_run0_eq

private def box27034_8_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram196_run0 0 0 0 11 (42269787852093) false).map Grid.toRows)
private def box27034_8_gram196_left : Option (Grid 12) := box27034_8_gram196_leftRows.map Grid.ofRows
private theorem box27034_8_gram196_left_eq : splitChild? row27034Orientation.signs box27034_8_gram196_run0 0 0 0 11 (42269787852093) false = box27034_8_gram196_left := by decide +kernel

private def box27034_8_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram196_run0 0 0 0 11 (42269787852093) true).map Grid.toRows)
private def box27034_8_gram196_right : Option (Grid 12) := box27034_8_gram196_rightRows.map Grid.ofRows
private theorem box27034_8_gram196_right_eq : splitChild? row27034Orientation.signs box27034_8_gram196_run0 0 0 0 11 (42269787852093) true = box27034_8_gram196_right := by decide +kernel

private def box27034_8_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram196_left.bind (run row27034Orientation.signs 12 0x6420429692b342b0936432b0b34063b4b964b460b260b410))).map Grid.toRows)
private def box27034_8_gram197_run0 : Option (Grid 12) := box27034_8_gram197_run0Rows.map Grid.ofRows
private theorem box27034_8_gram197_run0_eq : (box27034_8_gram196_left.bind (run row27034Orientation.signs 12 0x6420429692b342b0936432b0b34063b4b964b460b260b410)) = box27034_8_gram197_run0 := by decide +kernel

private theorem box27034_8_gram197_run : box27034_8_gram196_left.bind (run row27034Orientation.signs 12 0x6420429692b342b0936432b0b34063b4b964b460b260b410) = box27034_8_gram197_run0 :=
  box27034_8_gram197_run0_eq

def box27034_8_gram197 : Tree 12 := .close 12 0x6420429692b342b0936432b0b34063b4b964b460b260b410
private theorem box27034_8_gram197_checked : box27034_8_gram197.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram196_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram197_run (by decide +kernel)

private def box27034_8_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram196_right.bind (run row27034Orientation.signs 11 0x6420429692b332b0b340b96442b0b460b260b430b410))).map Grid.toRows)
private def box27034_8_gram198_run0 : Option (Grid 12) := box27034_8_gram198_run0Rows.map Grid.ofRows
private theorem box27034_8_gram198_run0_eq : (box27034_8_gram196_right.bind (run row27034Orientation.signs 11 0x6420429692b332b0b340b96442b0b460b260b430b410)) = box27034_8_gram198_run0 := by decide +kernel

private theorem box27034_8_gram198_run : box27034_8_gram196_right.bind (run row27034Orientation.signs 11 0x6420429692b332b0b340b96442b0b460b260b430b410) = box27034_8_gram198_run0 :=
  box27034_8_gram198_run0_eq

def box27034_8_gram198 : Tree 12 := .close 11 0x6420429692b332b0b340b96442b0b460b260b430b410
private theorem box27034_8_gram198_checked : box27034_8_gram198.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram196_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram198_run (by decide +kernel)

def box27034_8_gram196 : Tree 12 := .split 2 0x93646340 0 11 (42269787852093) box27034_8_gram197 box27034_8_gram198
private theorem box27034_8_gram196_checked : box27034_8_gram196.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram195_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram196_run box27034_8_gram196_left_eq box27034_8_gram196_right_eq box27034_8_gram197_checked box27034_8_gram198_checked

private def box27034_8_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram195_right.bind (run row27034Orientation.signs 10 0xb054504154b0b460b41050b1b160614061436340))).map Grid.toRows)
private def box27034_8_gram199_run0 : Option (Grid 12) := box27034_8_gram199_run0Rows.map Grid.ofRows
private theorem box27034_8_gram199_run0_eq : (box27034_8_gram195_right.bind (run row27034Orientation.signs 10 0xb054504154b0b460b41050b1b160614061436340)) = box27034_8_gram199_run0 := by decide +kernel

private theorem box27034_8_gram199_run : box27034_8_gram195_right.bind (run row27034Orientation.signs 10 0xb054504154b0b460b41050b1b160614061436340) = box27034_8_gram199_run0 :=
  box27034_8_gram199_run0_eq

def box27034_8_gram199 : Tree 12 := .close 10 0xb054504154b0b460b41050b1b160614061436340
private theorem box27034_8_gram199_checked : box27034_8_gram199.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram195_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram199_run (by decide +kernel)

def box27034_8_gram195 : Tree 12 := .split 1 0x6320 4 6 (-68451477373796) box27034_8_gram196 box27034_8_gram199
private theorem box27034_8_gram195_checked : box27034_8_gram195.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram193_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram195_run box27034_8_gram195_left_eq box27034_8_gram195_right_eq box27034_8_gram196_checked box27034_8_gram199_checked

def box27034_8_gram193 : Tree 12 := .split 1 0xb430 0 6 (68451477373796) box27034_8_gram194 box27034_8_gram195
private theorem box27034_8_gram193_checked : box27034_8_gram193.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram192_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram193_run box27034_8_gram193_left_eq box27034_8_gram193_right_eq box27034_8_gram194_checked box27034_8_gram195_checked

private def box27034_8_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram192_right.bind (run row27034Orientation.signs 1 0xb430))).map Grid.toRows)
private def box27034_8_gram200_run0 : Option (Grid 12) := box27034_8_gram200_run0Rows.map Grid.ofRows
private theorem box27034_8_gram200_run0_eq : (box27034_8_gram192_right.bind (run row27034Orientation.signs 1 0xb430)) = box27034_8_gram200_run0 := by decide +kernel

private theorem box27034_8_gram200_run : box27034_8_gram192_right.bind (run row27034Orientation.signs 1 0xb430) = box27034_8_gram200_run0 :=
  box27034_8_gram200_run0_eq

private def box27034_8_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram200_run0 0 0 0 6 (68451477373796) false).map Grid.toRows)
private def box27034_8_gram200_left : Option (Grid 12) := box27034_8_gram200_leftRows.map Grid.ofRows
private theorem box27034_8_gram200_left_eq : splitChild? row27034Orientation.signs box27034_8_gram200_run0 0 0 0 6 (68451477373796) false = box27034_8_gram200_left := by decide +kernel

private def box27034_8_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram200_run0 0 0 0 6 (68451477373796) true).map Grid.toRows)
private def box27034_8_gram200_right : Option (Grid 12) := box27034_8_gram200_rightRows.map Grid.ofRows
private theorem box27034_8_gram200_right_eq : splitChild? row27034Orientation.signs box27034_8_gram200_run0 0 0 0 6 (68451477373796) true = box27034_8_gram200_right := by decide +kernel

private def box27034_8_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram200_left.bind (run row27034Orientation.signs 13 0xb064b043b460b410b1606140614363406310614361b063406320))).map Grid.toRows)
private def box27034_8_gram201_run0 : Option (Grid 12) := box27034_8_gram201_run0Rows.map Grid.ofRows
private theorem box27034_8_gram201_run0_eq : (box27034_8_gram200_left.bind (run row27034Orientation.signs 13 0xb064b043b460b410b1606140614363406310614361b063406320)) = box27034_8_gram201_run0 := by decide +kernel

private theorem box27034_8_gram201_run : box27034_8_gram200_left.bind (run row27034Orientation.signs 13 0xb064b043b460b410b1606140614363406310614361b063406320) = box27034_8_gram201_run0 :=
  box27034_8_gram201_run0_eq

def box27034_8_gram201 : Tree 12 := .close 13 0xb064b043b460b410b1606140614363406310614361b063406320
private theorem box27034_8_gram201_checked : box27034_8_gram201.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram200_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram201_run (by decide +kernel)

private def box27034_8_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram200_right.bind (run row27034Orientation.signs 2 0x63206120))).map Grid.toRows)
private def box27034_8_gram202_run0 : Option (Grid 12) := box27034_8_gram202_run0Rows.map Grid.ofRows
private theorem box27034_8_gram202_run0_eq : (box27034_8_gram200_right.bind (run row27034Orientation.signs 2 0x63206120)) = box27034_8_gram202_run0 := by decide +kernel

private theorem box27034_8_gram202_run : box27034_8_gram200_right.bind (run row27034Orientation.signs 2 0x63206120) = box27034_8_gram202_run0 :=
  box27034_8_gram202_run0_eq

private def box27034_8_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram202_run0 0 0 4 6 (-68451477373796) false).map Grid.toRows)
private def box27034_8_gram202_left : Option (Grid 12) := box27034_8_gram202_leftRows.map Grid.ofRows
private theorem box27034_8_gram202_left_eq : splitChild? row27034Orientation.signs box27034_8_gram202_run0 0 0 4 6 (-68451477373796) false = box27034_8_gram202_left := by decide +kernel

private def box27034_8_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram202_run0 0 0 4 6 (-68451477373796) true).map Grid.toRows)
private def box27034_8_gram202_right : Option (Grid 12) := box27034_8_gram202_rightRows.map Grid.ofRows
private theorem box27034_8_gram202_right_eq : splitChild? row27034Orientation.signs box27034_8_gram202_run0 0 0 4 6 (-68451477373796) true = box27034_8_gram202_right := by decide +kernel

private theorem box27034_8_gram203_run : box27034_8_gram202_left.bind (run row27034Orientation.signs 0 0x0) = box27034_8_gram202_left :=
  run_from_zero row27034Orientation.signs 0 box27034_8_gram202_left

private def box27034_8_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram202_left 0 0 0 11 (89367793123183) false).map Grid.toRows)
private def box27034_8_gram203_left : Option (Grid 12) := box27034_8_gram203_leftRows.map Grid.ofRows
private theorem box27034_8_gram203_left_eq : splitChild? row27034Orientation.signs box27034_8_gram202_left 0 0 0 11 (89367793123183) false = box27034_8_gram203_left := by decide +kernel

private def box27034_8_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram202_left 0 0 0 11 (89367793123183) true).map Grid.toRows)
private def box27034_8_gram203_right : Option (Grid 12) := box27034_8_gram203_rightRows.map Grid.ofRows
private theorem box27034_8_gram203_right_eq : splitChild? row27034Orientation.signs box27034_8_gram202_left 0 0 0 11 (89367793123183) true = box27034_8_gram203_right := by decide +kernel

private def box27034_8_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram203_left.bind (run row27034Orientation.signs 3 0x61b0b430b310))).map Grid.toRows)
private def box27034_8_gram204_run0 : Option (Grid 12) := box27034_8_gram204_run0Rows.map Grid.ofRows
private theorem box27034_8_gram204_run0_eq : (box27034_8_gram203_left.bind (run row27034Orientation.signs 3 0x61b0b430b310)) = box27034_8_gram204_run0 := by decide +kernel

private theorem box27034_8_gram204_run : box27034_8_gram203_left.bind (run row27034Orientation.signs 3 0x61b0b430b310) = box27034_8_gram204_run0 :=
  box27034_8_gram204_run0_eq

private def box27034_8_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram204_run0 0 0 0 6 (91561698861648) false).map Grid.toRows)
private def box27034_8_gram204_left : Option (Grid 12) := box27034_8_gram204_leftRows.map Grid.ofRows
private theorem box27034_8_gram204_left_eq : splitChild? row27034Orientation.signs box27034_8_gram204_run0 0 0 0 6 (91561698861648) false = box27034_8_gram204_left := by decide +kernel

private def box27034_8_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram204_run0 0 0 0 6 (91561698861648) true).map Grid.toRows)
private def box27034_8_gram204_right : Option (Grid 12) := box27034_8_gram204_rightRows.map Grid.ofRows
private theorem box27034_8_gram204_right_eq : splitChild? row27034Orientation.signs box27034_8_gram204_run0 0 0 0 6 (91561698861648) true = box27034_8_gram204_right := by decide +kernel

private def box27034_8_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram204_left.bind (run row27034Orientation.signs 7 0xb064b46363406310614363406310))).map Grid.toRows)
private def box27034_8_gram205_run0 : Option (Grid 12) := box27034_8_gram205_run0Rows.map Grid.ofRows
private theorem box27034_8_gram205_run0_eq : (box27034_8_gram204_left.bind (run row27034Orientation.signs 7 0xb064b46363406310614363406310)) = box27034_8_gram205_run0 := by decide +kernel

private theorem box27034_8_gram205_run : box27034_8_gram204_left.bind (run row27034Orientation.signs 7 0xb064b46363406310614363406310) = box27034_8_gram205_run0 :=
  box27034_8_gram205_run0_eq

def box27034_8_gram205 : Tree 12 := .close 7 0xb064b46363406310614363406310
private theorem box27034_8_gram205_checked : box27034_8_gram205.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram204_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram205_run (by decide +kernel)

private def box27034_8_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram204_right.bind (run row27034Orientation.signs 13 0x40b550b4b04350b154b0b460b1606140b4636143634063106120))).map Grid.toRows)
private def box27034_8_gram206_run0 : Option (Grid 12) := box27034_8_gram206_run0Rows.map Grid.ofRows
private theorem box27034_8_gram206_run0_eq : (box27034_8_gram204_right.bind (run row27034Orientation.signs 13 0x40b550b4b04350b154b0b460b1606140b4636143634063106120)) = box27034_8_gram206_run0 := by decide +kernel

private theorem box27034_8_gram206_run : box27034_8_gram204_right.bind (run row27034Orientation.signs 13 0x40b550b4b04350b154b0b460b1606140b4636143634063106120) = box27034_8_gram206_run0 :=
  box27034_8_gram206_run0_eq

def box27034_8_gram206 : Tree 12 := .close 13 0x40b550b4b04350b154b0b460b1606140b4636143634063106120
private theorem box27034_8_gram206_checked : box27034_8_gram206.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram204_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram206_run (by decide +kernel)

def box27034_8_gram204 : Tree 12 := .split 3 0x61b0b430b310 0 6 (91561698861648) box27034_8_gram205 box27034_8_gram206
private theorem box27034_8_gram204_checked : box27034_8_gram204.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram203_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram204_run box27034_8_gram204_left_eq box27034_8_gram204_right_eq box27034_8_gram205_checked box27034_8_gram206_checked

private def box27034_8_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram203_right.bind (run row27034Orientation.signs 9 0x60b46054504165b064b054b0b460b430b410))).map Grid.toRows)
private def box27034_8_gram207_run0 : Option (Grid 12) := box27034_8_gram207_run0Rows.map Grid.ofRows
private theorem box27034_8_gram207_run0_eq : (box27034_8_gram203_right.bind (run row27034Orientation.signs 9 0x60b46054504165b064b054b0b460b430b410)) = box27034_8_gram207_run0 := by decide +kernel

private theorem box27034_8_gram207_run : box27034_8_gram203_right.bind (run row27034Orientation.signs 9 0x60b46054504165b064b054b0b460b430b410) = box27034_8_gram207_run0 :=
  box27034_8_gram207_run0_eq

def box27034_8_gram207 : Tree 12 := .close 9 0x60b46054504165b064b054b0b460b430b410
private theorem box27034_8_gram207_checked : box27034_8_gram207.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram203_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram207_run (by decide +kernel)

def box27034_8_gram203 : Tree 12 := .split 0 0x0 0 11 (89367793123183) box27034_8_gram204 box27034_8_gram207
private theorem box27034_8_gram203_checked : box27034_8_gram203.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram202_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram203_run box27034_8_gram203_left_eq box27034_8_gram203_right_eq box27034_8_gram204_checked box27034_8_gram207_checked

private def box27034_8_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram202_right.bind (run row27034Orientation.signs 6 0xb160b14061406143b4606340))).map Grid.toRows)
private def box27034_8_gram208_run0 : Option (Grid 12) := box27034_8_gram208_run0Rows.map Grid.ofRows
private theorem box27034_8_gram208_run0_eq : (box27034_8_gram202_right.bind (run row27034Orientation.signs 6 0xb160b14061406143b4606340)) = box27034_8_gram208_run0 := by decide +kernel

private theorem box27034_8_gram208_run : box27034_8_gram202_right.bind (run row27034Orientation.signs 6 0xb160b14061406143b4606340) = box27034_8_gram208_run0 :=
  box27034_8_gram208_run0_eq

def box27034_8_gram208 : Tree 12 := .close 6 0xb160b14061406143b4606340
private theorem box27034_8_gram208_checked : box27034_8_gram208.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram202_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram208_run (by decide +kernel)

def box27034_8_gram202 : Tree 12 := .split 2 0x63206120 4 6 (-68451477373796) box27034_8_gram203 box27034_8_gram208
private theorem box27034_8_gram202_checked : box27034_8_gram202.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram200_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram202_run box27034_8_gram202_left_eq box27034_8_gram202_right_eq box27034_8_gram203_checked box27034_8_gram208_checked

def box27034_8_gram200 : Tree 12 := .split 1 0xb430 0 6 (68451477373796) box27034_8_gram201 box27034_8_gram202
private theorem box27034_8_gram200_checked : box27034_8_gram200.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram192_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram200_run box27034_8_gram200_left_eq box27034_8_gram200_right_eq box27034_8_gram201_checked box27034_8_gram202_checked

def box27034_8_gram192 : Tree 12 := .split 0 0x0 0 11 (65818790487638) box27034_8_gram193 box27034_8_gram200
private theorem box27034_8_gram192_checked : box27034_8_gram192.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram120_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram192_run box27034_8_gram192_left_eq box27034_8_gram192_right_eq box27034_8_gram193_checked box27034_8_gram200_checked

def box27034_8_gram120 : Tree 12 := .split 1 0x9062 4 6 (-114671920349500) box27034_8_gram121 box27034_8_gram192
theorem box27034_8_gram120_checked : box27034_8_gram120.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram119_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram120_run box27034_8_gram120_left_eq box27034_8_gram120_right_eq box27034_8_gram121_checked box27034_8_gram192_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
