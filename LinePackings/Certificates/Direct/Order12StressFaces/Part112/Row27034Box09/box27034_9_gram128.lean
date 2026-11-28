module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box09.Bounds

/-! # Gram checks for row 27034 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27034_9_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram127_left.bind (run row27034Orientation.signs 2 0x90626320))).map Grid.toRows)
private def box27034_9_gram128_run0 : Option (Grid 12) := box27034_9_gram128_run0Rows.map Grid.ofRows
private theorem box27034_9_gram128_run0_eq : (box27034_9_gram127_left.bind (run row27034Orientation.signs 2 0x90626320)) = box27034_9_gram128_run0 := by decide +kernel

private theorem box27034_9_gram128_run : box27034_9_gram127_left.bind (run row27034Orientation.signs 2 0x90626320) = box27034_9_gram128_run0 :=
  box27034_9_gram128_run0_eq

private def box27034_9_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram128_run0 0 0 4 6 (-115399824534878) false).map Grid.toRows)
private def box27034_9_gram128_left : Option (Grid 12) := box27034_9_gram128_leftRows.map Grid.ofRows
private theorem box27034_9_gram128_left_eq : splitChild? row27034Orientation.signs box27034_9_gram128_run0 0 0 4 6 (-115399824534878) false = box27034_9_gram128_left := by decide +kernel

private def box27034_9_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram128_run0 0 0 4 6 (-115399824534878) true).map Grid.toRows)
private def box27034_9_gram128_right : Option (Grid 12) := box27034_9_gram128_rightRows.map Grid.ofRows
private theorem box27034_9_gram128_right_eq : splitChild? row27034Orientation.signs box27034_9_gram128_run0 0 0 4 6 (-115399824534878) true = box27034_9_gram128_right := by decide +kernel

private def box27034_9_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram128_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_9_gram129_run0 : Option (Grid 12) := box27034_9_gram129_run0Rows.map Grid.ofRows
private theorem box27034_9_gram129_run0_eq : (box27034_9_gram128_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_9_gram129_run0 := by decide +kernel

private theorem box27034_9_gram129_run : box27034_9_gram128_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_9_gram129_run0 :=
  box27034_9_gram129_run0_eq

private def box27034_9_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram129_run0 0 0 0 11 (66498250251276) false).map Grid.toRows)
private def box27034_9_gram129_left : Option (Grid 12) := box27034_9_gram129_leftRows.map Grid.ofRows
private theorem box27034_9_gram129_left_eq : splitChild? row27034Orientation.signs box27034_9_gram129_run0 0 0 0 11 (66498250251276) false = box27034_9_gram129_left := by decide +kernel

private def box27034_9_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram129_run0 0 0 0 11 (66498250251276) true).map Grid.toRows)
private def box27034_9_gram129_right : Option (Grid 12) := box27034_9_gram129_rightRows.map Grid.ofRows
private theorem box27034_9_gram129_right_eq : splitChild? row27034Orientation.signs box27034_9_gram129_run0 0 0 0 11 (66498250251276) true = box27034_9_gram129_right := by decide +kernel

private def box27034_9_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram129_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_9_gram130_run0 : Option (Grid 12) := box27034_9_gram130_run0Rows.map Grid.ofRows
private theorem box27034_9_gram130_run0_eq : (box27034_9_gram129_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_9_gram130_run0 := by decide +kernel

private theorem box27034_9_gram130_run : box27034_9_gram129_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_9_gram130_run0 :=
  box27034_9_gram130_run0_eq

private def box27034_9_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram130_run0 0 0 0 6 (69358615698395) false).map Grid.toRows)
private def box27034_9_gram130_left : Option (Grid 12) := box27034_9_gram130_leftRows.map Grid.ofRows
private theorem box27034_9_gram130_left_eq : splitChild? row27034Orientation.signs box27034_9_gram130_run0 0 0 0 6 (69358615698395) false = box27034_9_gram130_left := by decide +kernel

private def box27034_9_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram130_run0 0 0 0 6 (69358615698395) true).map Grid.toRows)
private def box27034_9_gram130_right : Option (Grid 12) := box27034_9_gram130_rightRows.map Grid.ofRows
private theorem box27034_9_gram130_right_eq : splitChild? row27034Orientation.signs box27034_9_gram130_run0 0 0 0 6 (69358615698395) true = box27034_9_gram130_right := by decide +kernel

private def box27034_9_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram130_left.bind (run row27034Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box27034_9_gram131_run0 : Option (Grid 12) := box27034_9_gram131_run0Rows.map Grid.ofRows
private theorem box27034_9_gram131_run0_eq : (box27034_9_gram130_left.bind (run row27034Orientation.signs 1 0x90b6)) = box27034_9_gram131_run0 := by decide +kernel

private theorem box27034_9_gram131_run : box27034_9_gram130_left.bind (run row27034Orientation.signs 1 0x90b6) = box27034_9_gram131_run0 :=
  box27034_9_gram131_run0_eq

private def box27034_9_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram131_run0 0 0 4 6 (-161441033371360) false).map Grid.toRows)
private def box27034_9_gram131_left : Option (Grid 12) := box27034_9_gram131_leftRows.map Grid.ofRows
private theorem box27034_9_gram131_left_eq : splitChild? row27034Orientation.signs box27034_9_gram131_run0 0 0 4 6 (-161441033371360) false = box27034_9_gram131_left := by decide +kernel

private def box27034_9_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram131_run0 0 0 4 6 (-161441033371360) true).map Grid.toRows)
private def box27034_9_gram131_right : Option (Grid 12) := box27034_9_gram131_rightRows.map Grid.ofRows
private theorem box27034_9_gram131_right_eq : splitChild? row27034Orientation.signs box27034_9_gram131_run0 0 0 4 6 (-161441033371360) true = box27034_9_gram131_right := by decide +kernel

private def box27034_9_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram131_left.bind (run row27034Orientation.signs 4 0xb496b940b496b460))).map Grid.toRows)
private def box27034_9_gram132_run0 : Option (Grid 12) := box27034_9_gram132_run0Rows.map Grid.ofRows
private theorem box27034_9_gram132_run0_eq : (box27034_9_gram131_left.bind (run row27034Orientation.signs 4 0xb496b940b496b460)) = box27034_9_gram132_run0 := by decide +kernel

private theorem box27034_9_gram132_run : box27034_9_gram131_left.bind (run row27034Orientation.signs 4 0xb496b940b496b460) = box27034_9_gram132_run0 :=
  box27034_9_gram132_run0_eq

def box27034_9_gram132 : Tree 12 := .close 4 0xb496b940b496b460
private theorem box27034_9_gram132_checked : box27034_9_gram132.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram131_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram132_run (by decide +kernel)

private def box27034_9_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram131_right.bind (run row27034Orientation.signs 9 0xb094b964b064906464b064b9b49664b0b460))).map Grid.toRows)
private def box27034_9_gram133_run0 : Option (Grid 12) := box27034_9_gram133_run0Rows.map Grid.ofRows
private theorem box27034_9_gram133_run0_eq : (box27034_9_gram131_right.bind (run row27034Orientation.signs 9 0xb094b964b064906464b064b9b49664b0b460)) = box27034_9_gram133_run0 := by decide +kernel

private theorem box27034_9_gram133_run : box27034_9_gram131_right.bind (run row27034Orientation.signs 9 0xb094b964b064906464b064b9b49664b0b460) = box27034_9_gram133_run0 :=
  box27034_9_gram133_run0_eq

def box27034_9_gram133 : Tree 12 := .close 9 0xb094b964b064906464b064b9b49664b0b460
private theorem box27034_9_gram133_checked : box27034_9_gram133.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram131_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram133_run (by decide +kernel)

def box27034_9_gram131 : Tree 12 := .split 1 0x90b6 4 6 (-161441033371360) box27034_9_gram132 box27034_9_gram133
private theorem box27034_9_gram131_checked : box27034_9_gram131.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram130_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram131_run box27034_9_gram131_left_eq box27034_9_gram131_right_eq box27034_9_gram132_checked box27034_9_gram133_checked

private def box27034_9_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram130_right.bind (run row27034Orientation.signs 1 0x6140))).map Grid.toRows)
private def box27034_9_gram134_run0 : Option (Grid 12) := box27034_9_gram134_run0Rows.map Grid.ofRows
private theorem box27034_9_gram134_run0_eq : (box27034_9_gram130_right.bind (run row27034Orientation.signs 1 0x6140)) = box27034_9_gram134_run0 := by decide +kernel

private theorem box27034_9_gram134_run : box27034_9_gram130_right.bind (run row27034Orientation.signs 1 0x6140) = box27034_9_gram134_run0 :=
  box27034_9_gram134_run0_eq

private def box27034_9_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram134_run0 0 0 4 6 (-161441033371360) false).map Grid.toRows)
private def box27034_9_gram134_left : Option (Grid 12) := box27034_9_gram134_leftRows.map Grid.ofRows
private theorem box27034_9_gram134_left_eq : splitChild? row27034Orientation.signs box27034_9_gram134_run0 0 0 4 6 (-161441033371360) false = box27034_9_gram134_left := by decide +kernel

private def box27034_9_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram134_run0 0 0 4 6 (-161441033371360) true).map Grid.toRows)
private def box27034_9_gram134_right : Option (Grid 12) := box27034_9_gram134_rightRows.map Grid.ofRows
private theorem box27034_9_gram134_right_eq : splitChild? row27034Orientation.signs box27034_9_gram134_run0 0 0 4 6 (-161441033371360) true = box27034_9_gram134_right := by decide +kernel

private def box27034_9_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram134_left.bind (run row27034Orientation.signs 1 0xb496))).map Grid.toRows)
private def box27034_9_gram135_run0 : Option (Grid 12) := box27034_9_gram135_run0Rows.map Grid.ofRows
private theorem box27034_9_gram135_run0_eq : (box27034_9_gram134_left.bind (run row27034Orientation.signs 1 0xb496)) = box27034_9_gram135_run0 := by decide +kernel

private theorem box27034_9_gram135_run : box27034_9_gram134_left.bind (run row27034Orientation.signs 1 0xb496) = box27034_9_gram135_run0 :=
  box27034_9_gram135_run0_eq

private def box27034_9_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram135_run0 0 0 0 11 (43000918258515) false).map Grid.toRows)
private def box27034_9_gram135_left : Option (Grid 12) := box27034_9_gram135_leftRows.map Grid.ofRows
private theorem box27034_9_gram135_left_eq : splitChild? row27034Orientation.signs box27034_9_gram135_run0 0 0 0 11 (43000918258515) false = box27034_9_gram135_left := by decide +kernel

private def box27034_9_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram135_run0 0 0 0 11 (43000918258515) true).map Grid.toRows)
private def box27034_9_gram135_right : Option (Grid 12) := box27034_9_gram135_rightRows.map Grid.ofRows
private theorem box27034_9_gram135_right_eq : splitChild? row27034Orientation.signs box27034_9_gram135_run0 0 0 0 11 (43000918258515) true = box27034_9_gram135_right := by decide +kernel

private theorem box27034_9_gram136_run : box27034_9_gram135_left.bind (run row27034Orientation.signs 0 0x0) = box27034_9_gram135_left :=
  run_from_zero row27034Orientation.signs 0 box27034_9_gram135_left

private def box27034_9_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram135_left 0 0 0 6 (92379220116636) false).map Grid.toRows)
private def box27034_9_gram136_left : Option (Grid 12) := box27034_9_gram136_leftRows.map Grid.ofRows
private theorem box27034_9_gram136_left_eq : splitChild? row27034Orientation.signs box27034_9_gram135_left 0 0 0 6 (92379220116636) false = box27034_9_gram136_left := by decide +kernel

private def box27034_9_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram135_left 0 0 0 6 (92379220116636) true).map Grid.toRows)
private def box27034_9_gram136_right : Option (Grid 12) := box27034_9_gram136_rightRows.map Grid.ofRows
private theorem box27034_9_gram136_right_eq : splitChild? row27034Orientation.signs box27034_9_gram135_left 0 0 0 6 (92379220116636) true = box27034_9_gram136_right := by decide +kernel

private def box27034_9_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram136_left.bind (run row27034Orientation.signs 8 0x93646310614061b0b14090b6b460b260))).map Grid.toRows)
private def box27034_9_gram137_run0 : Option (Grid 12) := box27034_9_gram137_run0Rows.map Grid.ofRows
private theorem box27034_9_gram137_run0_eq : (box27034_9_gram136_left.bind (run row27034Orientation.signs 8 0x93646310614061b0b14090b6b460b260)) = box27034_9_gram137_run0 := by decide +kernel

private theorem box27034_9_gram137_run : box27034_9_gram136_left.bind (run row27034Orientation.signs 8 0x93646310614061b0b14090b6b460b260) = box27034_9_gram137_run0 :=
  box27034_9_gram137_run0_eq

private def box27034_9_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram137_run0 0 0 4 6 (-184461637789601) false).map Grid.toRows)
private def box27034_9_gram137_left : Option (Grid 12) := box27034_9_gram137_leftRows.map Grid.ofRows
private theorem box27034_9_gram137_left_eq : splitChild? row27034Orientation.signs box27034_9_gram137_run0 0 0 4 6 (-184461637789601) false = box27034_9_gram137_left := by decide +kernel

private def box27034_9_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram137_run0 0 0 4 6 (-184461637789601) true).map Grid.toRows)
private def box27034_9_gram137_right : Option (Grid 12) := box27034_9_gram137_rightRows.map Grid.ofRows
private theorem box27034_9_gram137_right_eq : splitChild? row27034Orientation.signs box27034_9_gram137_run0 0 0 4 6 (-184461637789601) true = box27034_9_gram137_right := by decide +kernel

private def box27034_9_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram137_left.bind (run row27034Orientation.signs 6 0x906292b090b4b96490636340))).map Grid.toRows)
private def box27034_9_gram138_run0 : Option (Grid 12) := box27034_9_gram138_run0Rows.map Grid.ofRows
private theorem box27034_9_gram138_run0_eq : (box27034_9_gram137_left.bind (run row27034Orientation.signs 6 0x906292b090b4b96490636340)) = box27034_9_gram138_run0 := by decide +kernel

private theorem box27034_9_gram138_run : box27034_9_gram137_left.bind (run row27034Orientation.signs 6 0x906292b090b4b96490636340) = box27034_9_gram138_run0 :=
  box27034_9_gram138_run0_eq

def box27034_9_gram138 : Tree 12 := .close 6 0x906292b090b4b96490636340
private theorem box27034_9_gram138_checked : box27034_9_gram138.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram137_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram138_run (by decide +kernel)

private def box27034_9_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram137_right.bind (run row27034Orientation.signs 5 0xb094b9649063b4606340))).map Grid.toRows)
private def box27034_9_gram139_run0 : Option (Grid 12) := box27034_9_gram139_run0Rows.map Grid.ofRows
private theorem box27034_9_gram139_run0_eq : (box27034_9_gram137_right.bind (run row27034Orientation.signs 5 0xb094b9649063b4606340)) = box27034_9_gram139_run0 := by decide +kernel

private theorem box27034_9_gram139_run : box27034_9_gram137_right.bind (run row27034Orientation.signs 5 0xb094b9649063b4606340) = box27034_9_gram139_run0 :=
  box27034_9_gram139_run0_eq

def box27034_9_gram139 : Tree 12 := .close 5 0xb094b9649063b4606340
private theorem box27034_9_gram139_checked : box27034_9_gram139.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram137_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram139_run (by decide +kernel)

def box27034_9_gram137 : Tree 12 := .split 8 0x93646310614061b0b14090b6b460b260 4 6 (-184461637789601) box27034_9_gram138 box27034_9_gram139
private theorem box27034_9_gram137_checked : box27034_9_gram137.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram136_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram137_run box27034_9_gram137_left_eq box27034_9_gram137_right_eq box27034_9_gram138_checked box27034_9_gram139_checked

private def box27034_9_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram136_right.bind (run row27034Orientation.signs 2 0x90b6b260))).map Grid.toRows)
private def box27034_9_gram140_run0 : Option (Grid 12) := box27034_9_gram140_run0Rows.map Grid.ofRows
private theorem box27034_9_gram140_run0_eq : (box27034_9_gram136_right.bind (run row27034Orientation.signs 2 0x90b6b260)) = box27034_9_gram140_run0 := by decide +kernel

private theorem box27034_9_gram140_run : box27034_9_gram136_right.bind (run row27034Orientation.signs 2 0x90b6b260) = box27034_9_gram140_run0 :=
  box27034_9_gram140_run0_eq

private def box27034_9_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram140_run0 0 0 4 6 (-184461637789601) false).map Grid.toRows)
private def box27034_9_gram140_left : Option (Grid 12) := box27034_9_gram140_leftRows.map Grid.ofRows
private theorem box27034_9_gram140_left_eq : splitChild? row27034Orientation.signs box27034_9_gram140_run0 0 0 4 6 (-184461637789601) false = box27034_9_gram140_left := by decide +kernel

private def box27034_9_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram140_run0 0 0 4 6 (-184461637789601) true).map Grid.toRows)
private def box27034_9_gram140_right : Option (Grid 12) := box27034_9_gram140_rightRows.map Grid.ofRows
private theorem box27034_9_gram140_right_eq : splitChild? row27034Orientation.signs box27034_9_gram140_run0 0 0 4 6 (-184461637789601) true = box27034_9_gram140_right := by decide +kernel

private def box27034_9_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram140_left.bind (run row27034Orientation.signs 6 0x906292b090b4b964b496b460))).map Grid.toRows)
private def box27034_9_gram141_run0 : Option (Grid 12) := box27034_9_gram141_run0Rows.map Grid.ofRows
private theorem box27034_9_gram141_run0_eq : (box27034_9_gram140_left.bind (run row27034Orientation.signs 6 0x906292b090b4b964b496b460)) = box27034_9_gram141_run0 := by decide +kernel

private theorem box27034_9_gram141_run : box27034_9_gram140_left.bind (run row27034Orientation.signs 6 0x906292b090b4b964b496b460) = box27034_9_gram141_run0 :=
  box27034_9_gram141_run0_eq

def box27034_9_gram141 : Tree 12 := .close 6 0x906292b090b4b964b496b460
private theorem box27034_9_gram141_checked : box27034_9_gram141.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram140_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram141_run (by decide +kernel)

private def box27034_9_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram140_right.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b460))).map Grid.toRows)
private def box27034_9_gram142_run0 : Option (Grid 12) := box27034_9_gram142_run0Rows.map Grid.ofRows
private theorem box27034_9_gram142_run0_eq : (box27034_9_gram140_right.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b460)) = box27034_9_gram142_run0 := by decide +kernel

private theorem box27034_9_gram142_run : box27034_9_gram140_right.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b460) = box27034_9_gram142_run0 :=
  box27034_9_gram142_run0_eq

def box27034_9_gram142 : Tree 12 := .close 6 0x209692b490b4b96442b0b460
private theorem box27034_9_gram142_checked : box27034_9_gram142.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram140_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram142_run (by decide +kernel)

def box27034_9_gram140 : Tree 12 := .split 2 0x90b6b260 4 6 (-184461637789601) box27034_9_gram141 box27034_9_gram142
private theorem box27034_9_gram140_checked : box27034_9_gram140.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram136_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram140_run box27034_9_gram140_left_eq box27034_9_gram140_right_eq box27034_9_gram141_checked box27034_9_gram142_checked

def box27034_9_gram136 : Tree 12 := .split 0 0x0 0 6 (92379220116636) box27034_9_gram137 box27034_9_gram140
private theorem box27034_9_gram136_checked : box27034_9_gram136.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram135_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram136_run box27034_9_gram136_left_eq box27034_9_gram136_right_eq box27034_9_gram137_checked box27034_9_gram140_checked

private theorem box27034_9_gram143_run : box27034_9_gram135_right.bind (run row27034Orientation.signs 0 0x0) = box27034_9_gram135_right :=
  run_from_zero row27034Orientation.signs 0 box27034_9_gram135_right

private def box27034_9_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram135_right 0 0 0 6 (92379220116636) false).map Grid.toRows)
private def box27034_9_gram143_left : Option (Grid 12) := box27034_9_gram143_leftRows.map Grid.ofRows
private theorem box27034_9_gram143_left_eq : splitChild? row27034Orientation.signs box27034_9_gram135_right 0 0 0 6 (92379220116636) false = box27034_9_gram143_left := by decide +kernel

private def box27034_9_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram135_right 0 0 0 6 (92379220116636) true).map Grid.toRows)
private def box27034_9_gram143_right : Option (Grid 12) := box27034_9_gram143_rightRows.map Grid.ofRows
private theorem box27034_9_gram143_right_eq : splitChild? row27034Orientation.signs box27034_9_gram135_right 0 0 0 6 (92379220116636) true = box27034_9_gram143_right := by decide +kernel

private def box27034_9_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram143_left.bind (run row27034Orientation.signs 4 0xb496b94090b6b460))).map Grid.toRows)
private def box27034_9_gram144_run0 : Option (Grid 12) := box27034_9_gram144_run0Rows.map Grid.ofRows
private theorem box27034_9_gram144_run0_eq : (box27034_9_gram143_left.bind (run row27034Orientation.signs 4 0xb496b94090b6b460)) = box27034_9_gram144_run0 := by decide +kernel

private theorem box27034_9_gram144_run : box27034_9_gram143_left.bind (run row27034Orientation.signs 4 0xb496b94090b6b460) = box27034_9_gram144_run0 :=
  box27034_9_gram144_run0_eq

def box27034_9_gram144 : Tree 12 := .close 4 0xb496b94090b6b460
private theorem box27034_9_gram144_checked : box27034_9_gram144.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram143_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram144_run (by decide +kernel)

private def box27034_9_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram143_right.bind (run row27034Orientation.signs 2 0x90b6b260))).map Grid.toRows)
private def box27034_9_gram145_run0 : Option (Grid 12) := box27034_9_gram145_run0Rows.map Grid.ofRows
private theorem box27034_9_gram145_run0_eq : (box27034_9_gram143_right.bind (run row27034Orientation.signs 2 0x90b6b260)) = box27034_9_gram145_run0 := by decide +kernel

private theorem box27034_9_gram145_run : box27034_9_gram143_right.bind (run row27034Orientation.signs 2 0x90b6b260) = box27034_9_gram145_run0 :=
  box27034_9_gram145_run0_eq

private def box27034_9_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram145_run0 0 0 4 6 (-184461637789601) false).map Grid.toRows)
private def box27034_9_gram145_left : Option (Grid 12) := box27034_9_gram145_leftRows.map Grid.ofRows
private theorem box27034_9_gram145_left_eq : splitChild? row27034Orientation.signs box27034_9_gram145_run0 0 0 4 6 (-184461637789601) false = box27034_9_gram145_left := by decide +kernel

private def box27034_9_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram145_run0 0 0 4 6 (-184461637789601) true).map Grid.toRows)
private def box27034_9_gram145_right : Option (Grid 12) := box27034_9_gram145_rightRows.map Grid.ofRows
private theorem box27034_9_gram145_right_eq : splitChild? row27034Orientation.signs box27034_9_gram145_run0 0 0 4 6 (-184461637789601) true = box27034_9_gram145_right := by decide +kernel

private def box27034_9_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram145_left.bind (run row27034Orientation.signs 7 0xb960b92092b690b4b964b496b460))).map Grid.toRows)
private def box27034_9_gram146_run0 : Option (Grid 12) := box27034_9_gram146_run0Rows.map Grid.ofRows
private theorem box27034_9_gram146_run0_eq : (box27034_9_gram145_left.bind (run row27034Orientation.signs 7 0xb960b92092b690b4b964b496b460)) = box27034_9_gram146_run0 := by decide +kernel

private theorem box27034_9_gram146_run : box27034_9_gram145_left.bind (run row27034Orientation.signs 7 0xb960b92092b690b4b964b496b460) = box27034_9_gram146_run0 :=
  box27034_9_gram146_run0_eq

def box27034_9_gram146 : Tree 12 := .close 7 0xb960b92092b690b4b964b496b460
private theorem box27034_9_gram146_checked : box27034_9_gram146.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram145_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram146_run (by decide +kernel)

private def box27034_9_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram145_right.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b460))).map Grid.toRows)
private def box27034_9_gram147_run0 : Option (Grid 12) := box27034_9_gram147_run0Rows.map Grid.ofRows
private theorem box27034_9_gram147_run0_eq : (box27034_9_gram145_right.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b460)) = box27034_9_gram147_run0 := by decide +kernel

private theorem box27034_9_gram147_run : box27034_9_gram145_right.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b460) = box27034_9_gram147_run0 :=
  box27034_9_gram147_run0_eq

def box27034_9_gram147 : Tree 12 := .close 6 0x209692b490b4b96442b0b460
private theorem box27034_9_gram147_checked : box27034_9_gram147.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram145_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram147_run (by decide +kernel)

def box27034_9_gram145 : Tree 12 := .split 2 0x90b6b260 4 6 (-184461637789601) box27034_9_gram146 box27034_9_gram147
private theorem box27034_9_gram145_checked : box27034_9_gram145.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram143_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram145_run box27034_9_gram145_left_eq box27034_9_gram145_right_eq box27034_9_gram146_checked box27034_9_gram147_checked

def box27034_9_gram143 : Tree 12 := .split 0 0x0 0 6 (92379220116636) box27034_9_gram144 box27034_9_gram145
private theorem box27034_9_gram143_checked : box27034_9_gram143.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram135_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram143_run box27034_9_gram143_left_eq box27034_9_gram143_right_eq box27034_9_gram144_checked box27034_9_gram145_checked

def box27034_9_gram135 : Tree 12 := .split 1 0xb496 0 11 (43000918258515) box27034_9_gram136 box27034_9_gram143
private theorem box27034_9_gram135_checked : box27034_9_gram135.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram134_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram135_run box27034_9_gram135_left_eq box27034_9_gram135_right_eq box27034_9_gram136_checked box27034_9_gram143_checked

private def box27034_9_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram134_right.bind (run row27034Orientation.signs 1 0x6340))).map Grid.toRows)
private def box27034_9_gram148_run0 : Option (Grid 12) := box27034_9_gram148_run0Rows.map Grid.ofRows
private theorem box27034_9_gram148_run0_eq : (box27034_9_gram134_right.bind (run row27034Orientation.signs 1 0x6340)) = box27034_9_gram148_run0 := by decide +kernel

private theorem box27034_9_gram148_run : box27034_9_gram134_right.bind (run row27034Orientation.signs 1 0x6340) = box27034_9_gram148_run0 :=
  box27034_9_gram148_run0_eq

private def box27034_9_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram148_run0 0 0 0 11 (43000918258515) false).map Grid.toRows)
private def box27034_9_gram148_left : Option (Grid 12) := box27034_9_gram148_leftRows.map Grid.ofRows
private theorem box27034_9_gram148_left_eq : splitChild? row27034Orientation.signs box27034_9_gram148_run0 0 0 0 11 (43000918258515) false = box27034_9_gram148_left := by decide +kernel

private def box27034_9_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram148_run0 0 0 0 11 (43000918258515) true).map Grid.toRows)
private def box27034_9_gram148_right : Option (Grid 12) := box27034_9_gram148_rightRows.map Grid.ofRows
private theorem box27034_9_gram148_right_eq : splitChild? row27034Orientation.signs box27034_9_gram148_run0 0 0 0 11 (43000918258515) true = box27034_9_gram148_right := by decide +kernel

private def box27034_9_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram148_left.bind (run row27034Orientation.signs 20 0x6420429692b332b0b240429692b3b963936463406310614032b061b0b3403240b14042b0b460b260))).map Grid.toRows)
private def box27034_9_gram149_run0 : Option (Grid 12) := box27034_9_gram149_run0Rows.map Grid.ofRows
private theorem box27034_9_gram149_run0_eq : (box27034_9_gram148_left.bind (run row27034Orientation.signs 20 0x6420429692b332b0b240429692b3b963936463406310614032b061b0b3403240b14042b0b460b260)) = box27034_9_gram149_run0 := by decide +kernel

private theorem box27034_9_gram149_run : box27034_9_gram148_left.bind (run row27034Orientation.signs 20 0x6420429692b332b0b240429692b3b963936463406310614032b061b0b3403240b14042b0b460b260) = box27034_9_gram149_run0 :=
  box27034_9_gram149_run0_eq

def box27034_9_gram149 : Tree 12 := .close 20 0x6420429692b332b0b240429692b3b963936463406310614032b061b0b3403240b14042b0b460b260
private theorem box27034_9_gram149_checked : box27034_9_gram149.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram148_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram149_run (by decide +kernel)

private def box27034_9_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram148_right.bind (run row27034Orientation.signs 15 0xb062b240429692b3b9636340936463b0631032b061b0b340b140b460b260))).map Grid.toRows)
private def box27034_9_gram150_run0 : Option (Grid 12) := box27034_9_gram150_run0Rows.map Grid.ofRows
private theorem box27034_9_gram150_run0_eq : (box27034_9_gram148_right.bind (run row27034Orientation.signs 15 0xb062b240429692b3b9636340936463b0631032b061b0b340b140b460b260)) = box27034_9_gram150_run0 := by decide +kernel

private theorem box27034_9_gram150_run : box27034_9_gram148_right.bind (run row27034Orientation.signs 15 0xb062b240429692b3b9636340936463b0631032b061b0b340b140b460b260) = box27034_9_gram150_run0 :=
  box27034_9_gram150_run0_eq

def box27034_9_gram150 : Tree 12 := .close 15 0xb062b240429692b3b9636340936463b0631032b061b0b340b140b460b260
private theorem box27034_9_gram150_checked : box27034_9_gram150.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram148_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram150_run (by decide +kernel)

def box27034_9_gram148 : Tree 12 := .split 1 0x6340 0 11 (43000918258515) box27034_9_gram149 box27034_9_gram150
private theorem box27034_9_gram148_checked : box27034_9_gram148.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram134_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram148_run box27034_9_gram148_left_eq box27034_9_gram148_right_eq box27034_9_gram149_checked box27034_9_gram150_checked

def box27034_9_gram134 : Tree 12 := .split 1 0x6140 4 6 (-161441033371360) box27034_9_gram135 box27034_9_gram148
private theorem box27034_9_gram134_checked : box27034_9_gram134.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram130_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram134_run box27034_9_gram134_left_eq box27034_9_gram134_right_eq box27034_9_gram135_checked box27034_9_gram148_checked

def box27034_9_gram130 : Tree 12 := .split 1 0xb410 0 6 (69358615698395) box27034_9_gram131 box27034_9_gram134
private theorem box27034_9_gram130_checked : box27034_9_gram130.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram129_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram130_run box27034_9_gram130_left_eq box27034_9_gram130_right_eq box27034_9_gram131_checked box27034_9_gram134_checked

private theorem box27034_9_gram151_run : box27034_9_gram129_right.bind (run row27034Orientation.signs 0 0x0) = box27034_9_gram129_right :=
  run_from_zero row27034Orientation.signs 0 box27034_9_gram129_right

private def box27034_9_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram129_right 0 0 0 6 (69358615698395) false).map Grid.toRows)
private def box27034_9_gram151_left : Option (Grid 12) := box27034_9_gram151_leftRows.map Grid.ofRows
private theorem box27034_9_gram151_left_eq : splitChild? row27034Orientation.signs box27034_9_gram129_right 0 0 0 6 (69358615698395) false = box27034_9_gram151_left := by decide +kernel

private def box27034_9_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram129_right 0 0 0 6 (69358615698395) true).map Grid.toRows)
private def box27034_9_gram151_right : Option (Grid 12) := box27034_9_gram151_rightRows.map Grid.ofRows
private theorem box27034_9_gram151_right_eq : splitChild? row27034Orientation.signs box27034_9_gram129_right 0 0 0 6 (69358615698395) true = box27034_9_gram151_right := by decide +kernel

private theorem box27034_9_gram152_run : box27034_9_gram151_left.bind (run row27034Orientation.signs 0 0x0) = box27034_9_gram151_left :=
  run_from_zero row27034Orientation.signs 0 box27034_9_gram151_left

private def box27034_9_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram151_left 0 0 4 6 (-161441033371360) false).map Grid.toRows)
private def box27034_9_gram152_left : Option (Grid 12) := box27034_9_gram152_leftRows.map Grid.ofRows
private theorem box27034_9_gram152_left_eq : splitChild? row27034Orientation.signs box27034_9_gram151_left 0 0 4 6 (-161441033371360) false = box27034_9_gram152_left := by decide +kernel

private def box27034_9_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram151_left 0 0 4 6 (-161441033371360) true).map Grid.toRows)
private def box27034_9_gram152_right : Option (Grid 12) := box27034_9_gram152_rightRows.map Grid.ofRows
private theorem box27034_9_gram152_right_eq : splitChild? row27034Orientation.signs box27034_9_gram151_left 0 0 4 6 (-161441033371360) true = box27034_9_gram152_right := by decide +kernel

private def box27034_9_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram152_left.bind (run row27034Orientation.signs 1 0xb496))).map Grid.toRows)
private def box27034_9_gram153_run0 : Option (Grid 12) := box27034_9_gram153_run0Rows.map Grid.ofRows
private theorem box27034_9_gram153_run0_eq : (box27034_9_gram152_left.bind (run row27034Orientation.signs 1 0xb496)) = box27034_9_gram153_run0 := by decide +kernel

private theorem box27034_9_gram153_run : box27034_9_gram152_left.bind (run row27034Orientation.signs 1 0xb496) = box27034_9_gram153_run0 :=
  box27034_9_gram153_run0_eq

private def box27034_9_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram153_run0 0 0 0 11 (89995582244037) false).map Grid.toRows)
private def box27034_9_gram153_left : Option (Grid 12) := box27034_9_gram153_leftRows.map Grid.ofRows
private theorem box27034_9_gram153_left_eq : splitChild? row27034Orientation.signs box27034_9_gram153_run0 0 0 0 11 (89995582244037) false = box27034_9_gram153_left := by decide +kernel

private def box27034_9_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram153_run0 0 0 0 11 (89995582244037) true).map Grid.toRows)
private def box27034_9_gram153_right : Option (Grid 12) := box27034_9_gram153_rightRows.map Grid.ofRows
private theorem box27034_9_gram153_right_eq : splitChild? row27034Orientation.signs box27034_9_gram153_run0 0 0 0 11 (89995582244037) true = box27034_9_gram153_right := by decide +kernel

private def box27034_9_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram153_left.bind (run row27034Orientation.signs 3 0xb31090b6b410))).map Grid.toRows)
private def box27034_9_gram154_run0 : Option (Grid 12) := box27034_9_gram154_run0Rows.map Grid.ofRows
private theorem box27034_9_gram154_run0_eq : (box27034_9_gram153_left.bind (run row27034Orientation.signs 3 0xb31090b6b410)) = box27034_9_gram154_run0 := by decide +kernel

private theorem box27034_9_gram154_run : box27034_9_gram153_left.bind (run row27034Orientation.signs 3 0xb31090b6b410) = box27034_9_gram154_run0 :=
  box27034_9_gram154_run0_eq

private def box27034_9_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram154_run0 0 0 0 6 (46338011280154) false).map Grid.toRows)
private def box27034_9_gram154_left : Option (Grid 12) := box27034_9_gram154_leftRows.map Grid.ofRows
private theorem box27034_9_gram154_left_eq : splitChild? row27034Orientation.signs box27034_9_gram154_run0 0 0 0 6 (46338011280154) false = box27034_9_gram154_left := by decide +kernel

private def box27034_9_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram154_run0 0 0 0 6 (46338011280154) true).map Grid.toRows)
private def box27034_9_gram154_right : Option (Grid 12) := box27034_9_gram154_rightRows.map Grid.ofRows
private theorem box27034_9_gram154_right_eq : splitChild? row27034Orientation.signs box27034_9_gram154_run0 0 0 0 6 (46338011280154) true = box27034_9_gram154_right := by decide +kernel

private def box27034_9_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram154_left.bind (run row27034Orientation.signs 7 0x309693b490b46394b96464b0b460))).map Grid.toRows)
private def box27034_9_gram155_run0 : Option (Grid 12) := box27034_9_gram155_run0Rows.map Grid.ofRows
private theorem box27034_9_gram155_run0_eq : (box27034_9_gram154_left.bind (run row27034Orientation.signs 7 0x309693b490b46394b96464b0b460)) = box27034_9_gram155_run0 := by decide +kernel

private theorem box27034_9_gram155_run : box27034_9_gram154_left.bind (run row27034Orientation.signs 7 0x309693b490b46394b96464b0b460) = box27034_9_gram155_run0 :=
  box27034_9_gram155_run0_eq

def box27034_9_gram155 : Tree 12 := .close 7 0x309693b490b46394b96464b0b460
private theorem box27034_9_gram155_checked : box27034_9_gram155.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram154_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram155_run (by decide +kernel)

private def box27034_9_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram154_right.bind (run row27034Orientation.signs 4 0x40b6b49664b0b460))).map Grid.toRows)
private def box27034_9_gram156_run0 : Option (Grid 12) := box27034_9_gram156_run0Rows.map Grid.ofRows
private theorem box27034_9_gram156_run0_eq : (box27034_9_gram154_right.bind (run row27034Orientation.signs 4 0x40b6b49664b0b460)) = box27034_9_gram156_run0 := by decide +kernel

private theorem box27034_9_gram156_run : box27034_9_gram154_right.bind (run row27034Orientation.signs 4 0x40b6b49664b0b460) = box27034_9_gram156_run0 :=
  box27034_9_gram156_run0_eq

def box27034_9_gram156 : Tree 12 := .close 4 0x40b6b49664b0b460
private theorem box27034_9_gram156_checked : box27034_9_gram156.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram154_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram156_run (by decide +kernel)

def box27034_9_gram154 : Tree 12 := .split 3 0xb31090b6b410 0 6 (46338011280154) box27034_9_gram155 box27034_9_gram156
private theorem box27034_9_gram154_checked : box27034_9_gram154.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram153_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram154_run box27034_9_gram154_left_eq box27034_9_gram154_right_eq box27034_9_gram155_checked box27034_9_gram156_checked

private def box27034_9_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram153_right.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_9_gram157_run0 : Option (Grid 12) := box27034_9_gram157_run0Rows.map Grid.ofRows
private theorem box27034_9_gram157_run0_eq : (box27034_9_gram153_right.bind (run row27034Orientation.signs 1 0xb410)) = box27034_9_gram157_run0 := by decide +kernel

private theorem box27034_9_gram157_run : box27034_9_gram153_right.bind (run row27034Orientation.signs 1 0xb410) = box27034_9_gram157_run0 :=
  box27034_9_gram157_run0_eq

private def box27034_9_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram157_run0 0 0 0 6 (46338011280154) false).map Grid.toRows)
private def box27034_9_gram157_left : Option (Grid 12) := box27034_9_gram157_leftRows.map Grid.ofRows
private theorem box27034_9_gram157_left_eq : splitChild? row27034Orientation.signs box27034_9_gram157_run0 0 0 0 6 (46338011280154) false = box27034_9_gram157_left := by decide +kernel

private def box27034_9_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram157_run0 0 0 0 6 (46338011280154) true).map Grid.toRows)
private def box27034_9_gram157_right : Option (Grid 12) := box27034_9_gram157_rightRows.map Grid.ofRows
private theorem box27034_9_gram157_right_eq : splitChild? row27034Orientation.signs box27034_9_gram157_run0 0 0 0 6 (46338011280154) true = box27034_9_gram157_right := by decide +kernel

private theorem box27034_9_gram158_run : box27034_9_gram157_left.bind (run row27034Orientation.signs 0 0x0) = box27034_9_gram157_left :=
  run_from_zero row27034Orientation.signs 0 box27034_9_gram157_left

private def box27034_9_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram157_left 0 0 4 6 (-184461637789601) false).map Grid.toRows)
private def box27034_9_gram158_left : Option (Grid 12) := box27034_9_gram158_leftRows.map Grid.ofRows
private theorem box27034_9_gram158_left_eq : splitChild? row27034Orientation.signs box27034_9_gram157_left 0 0 4 6 (-184461637789601) false = box27034_9_gram158_left := by decide +kernel

private def box27034_9_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram157_left 0 0 4 6 (-184461637789601) true).map Grid.toRows)
private def box27034_9_gram158_right : Option (Grid 12) := box27034_9_gram158_rightRows.map Grid.ofRows
private theorem box27034_9_gram158_right_eq : splitChild? row27034Orientation.signs box27034_9_gram157_left 0 0 4 6 (-184461637789601) true = box27034_9_gram158_right := by decide +kernel

private def box27034_9_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram158_left.bind (run row27034Orientation.signs 3 0x64b0b460b496))).map Grid.toRows)
private def box27034_9_gram159_run0 : Option (Grid 12) := box27034_9_gram159_run0Rows.map Grid.ofRows
private theorem box27034_9_gram159_run0_eq : (box27034_9_gram158_left.bind (run row27034Orientation.signs 3 0x64b0b460b496)) = box27034_9_gram159_run0 := by decide +kernel

private theorem box27034_9_gram159_run : box27034_9_gram158_left.bind (run row27034Orientation.signs 3 0x64b0b460b496) = box27034_9_gram159_run0 :=
  box27034_9_gram159_run0_eq

def box27034_9_gram159 : Tree 12 := .close 3 0x64b0b460b496
private theorem box27034_9_gram159_checked : box27034_9_gram159.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram158_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram159_run (by decide +kernel)

private def box27034_9_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram158_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_9_gram160_run0 : Option (Grid 12) := box27034_9_gram160_run0Rows.map Grid.ofRows
private theorem box27034_9_gram160_run0_eq : (box27034_9_gram158_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_9_gram160_run0 := by decide +kernel

private theorem box27034_9_gram160_run : box27034_9_gram158_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_9_gram160_run0 :=
  box27034_9_gram160_run0_eq

def box27034_9_gram160 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_9_gram160_checked : box27034_9_gram160.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram158_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram160_run (by decide +kernel)

def box27034_9_gram158 : Tree 12 := .split 0 0x0 4 6 (-184461637789601) box27034_9_gram159 box27034_9_gram160
private theorem box27034_9_gram158_checked : box27034_9_gram158.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram157_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram158_run box27034_9_gram158_left_eq box27034_9_gram158_right_eq box27034_9_gram159_checked box27034_9_gram160_checked

private theorem box27034_9_gram161_run : box27034_9_gram157_right.bind (run row27034Orientation.signs 0 0x0) = box27034_9_gram157_right :=
  run_from_zero row27034Orientation.signs 0 box27034_9_gram157_right

private def box27034_9_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram157_right 0 0 4 6 (-184461637789601) false).map Grid.toRows)
private def box27034_9_gram161_left : Option (Grid 12) := box27034_9_gram161_leftRows.map Grid.ofRows
private theorem box27034_9_gram161_left_eq : splitChild? row27034Orientation.signs box27034_9_gram157_right 0 0 4 6 (-184461637789601) false = box27034_9_gram161_left := by decide +kernel

private def box27034_9_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram157_right 0 0 4 6 (-184461637789601) true).map Grid.toRows)
private def box27034_9_gram161_right : Option (Grid 12) := box27034_9_gram161_rightRows.map Grid.ofRows
private theorem box27034_9_gram161_right_eq : splitChild? row27034Orientation.signs box27034_9_gram157_right 0 0 4 6 (-184461637789601) true = box27034_9_gram161_right := by decide +kernel

private def box27034_9_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram161_left.bind (run row27034Orientation.signs 3 0x64b0b460b496))).map Grid.toRows)
private def box27034_9_gram162_run0 : Option (Grid 12) := box27034_9_gram162_run0Rows.map Grid.ofRows
private theorem box27034_9_gram162_run0_eq : (box27034_9_gram161_left.bind (run row27034Orientation.signs 3 0x64b0b460b496)) = box27034_9_gram162_run0 := by decide +kernel

private theorem box27034_9_gram162_run : box27034_9_gram161_left.bind (run row27034Orientation.signs 3 0x64b0b460b496) = box27034_9_gram162_run0 :=
  box27034_9_gram162_run0_eq

def box27034_9_gram162 : Tree 12 := .close 3 0x64b0b460b496
private theorem box27034_9_gram162_checked : box27034_9_gram162.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram161_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram162_run (by decide +kernel)

private def box27034_9_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram161_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_9_gram163_run0 : Option (Grid 12) := box27034_9_gram163_run0Rows.map Grid.ofRows
private theorem box27034_9_gram163_run0_eq : (box27034_9_gram161_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_9_gram163_run0 := by decide +kernel

private theorem box27034_9_gram163_run : box27034_9_gram161_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_9_gram163_run0 :=
  box27034_9_gram163_run0_eq

def box27034_9_gram163 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_9_gram163_checked : box27034_9_gram163.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram161_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram163_run (by decide +kernel)

def box27034_9_gram161 : Tree 12 := .split 0 0x0 4 6 (-184461637789601) box27034_9_gram162 box27034_9_gram163
private theorem box27034_9_gram161_checked : box27034_9_gram161.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram157_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram161_run box27034_9_gram161_left_eq box27034_9_gram161_right_eq box27034_9_gram162_checked box27034_9_gram163_checked

def box27034_9_gram157 : Tree 12 := .split 1 0xb410 0 6 (46338011280154) box27034_9_gram158 box27034_9_gram161
private theorem box27034_9_gram157_checked : box27034_9_gram157.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram153_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram157_run box27034_9_gram157_left_eq box27034_9_gram157_right_eq box27034_9_gram158_checked box27034_9_gram161_checked

def box27034_9_gram153 : Tree 12 := .split 1 0xb496 0 11 (89995582244037) box27034_9_gram154 box27034_9_gram157
private theorem box27034_9_gram153_checked : box27034_9_gram153.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram152_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram153_run box27034_9_gram153_left_eq box27034_9_gram153_right_eq box27034_9_gram154_checked box27034_9_gram157_checked

private theorem box27034_9_gram164_run : box27034_9_gram152_right.bind (run row27034Orientation.signs 0 0x0) = box27034_9_gram152_right :=
  run_from_zero row27034Orientation.signs 0 box27034_9_gram152_right

private def box27034_9_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram152_right 0 0 0 11 (89995582244037) false).map Grid.toRows)
private def box27034_9_gram164_left : Option (Grid 12) := box27034_9_gram164_leftRows.map Grid.ofRows
private theorem box27034_9_gram164_left_eq : splitChild? row27034Orientation.signs box27034_9_gram152_right 0 0 0 11 (89995582244037) false = box27034_9_gram164_left := by decide +kernel

private def box27034_9_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram152_right 0 0 0 11 (89995582244037) true).map Grid.toRows)
private def box27034_9_gram164_right : Option (Grid 12) := box27034_9_gram164_rightRows.map Grid.ofRows
private theorem box27034_9_gram164_right_eq : splitChild? row27034Orientation.signs box27034_9_gram152_right 0 0 0 11 (89995582244037) true = box27034_9_gram164_right := by decide +kernel

private def box27034_9_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram164_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_9_gram165_run0 : Option (Grid 12) := box27034_9_gram165_run0Rows.map Grid.ofRows
private theorem box27034_9_gram165_run0_eq : (box27034_9_gram164_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_9_gram165_run0 := by decide +kernel

private theorem box27034_9_gram165_run : box27034_9_gram164_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_9_gram165_run0 :=
  box27034_9_gram165_run0_eq

private def box27034_9_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram165_run0 0 0 4 6 (-138420428953119) false).map Grid.toRows)
private def box27034_9_gram165_left : Option (Grid 12) := box27034_9_gram165_leftRows.map Grid.ofRows
private theorem box27034_9_gram165_left_eq : splitChild? row27034Orientation.signs box27034_9_gram165_run0 0 0 4 6 (-138420428953119) false = box27034_9_gram165_left := by decide +kernel

private def box27034_9_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram165_run0 0 0 4 6 (-138420428953119) true).map Grid.toRows)
private def box27034_9_gram165_right : Option (Grid 12) := box27034_9_gram165_rightRows.map Grid.ofRows
private theorem box27034_9_gram165_right_eq : splitChild? row27034Orientation.signs box27034_9_gram165_run0 0 0 4 6 (-138420428953119) true = box27034_9_gram165_right := by decide +kernel

private def box27034_9_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram165_left.bind (run row27034Orientation.signs 3 0x40b6b496b460))).map Grid.toRows)
private def box27034_9_gram166_run0 : Option (Grid 12) := box27034_9_gram166_run0Rows.map Grid.ofRows
private theorem box27034_9_gram166_run0_eq : (box27034_9_gram165_left.bind (run row27034Orientation.signs 3 0x40b6b496b460)) = box27034_9_gram166_run0 := by decide +kernel

private theorem box27034_9_gram166_run : box27034_9_gram165_left.bind (run row27034Orientation.signs 3 0x40b6b496b460) = box27034_9_gram166_run0 :=
  box27034_9_gram166_run0_eq

def box27034_9_gram166 : Tree 12 := .close 3 0x40b6b496b460
private theorem box27034_9_gram166_checked : box27034_9_gram166.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram165_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram166_run (by decide +kernel)

private def box27034_9_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram165_right.bind (run row27034Orientation.signs 2 0xb064b460))).map Grid.toRows)
private def box27034_9_gram167_run0 : Option (Grid 12) := box27034_9_gram167_run0Rows.map Grid.ofRows
private theorem box27034_9_gram167_run0_eq : (box27034_9_gram165_right.bind (run row27034Orientation.signs 2 0xb064b460)) = box27034_9_gram167_run0 := by decide +kernel

private theorem box27034_9_gram167_run : box27034_9_gram165_right.bind (run row27034Orientation.signs 2 0xb064b460) = box27034_9_gram167_run0 :=
  box27034_9_gram167_run0_eq

def box27034_9_gram167 : Tree 12 := .close 2 0xb064b460
private theorem box27034_9_gram167_checked : box27034_9_gram167.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram165_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram167_run (by decide +kernel)

def box27034_9_gram165 : Tree 12 := .split 1 0xb410 4 6 (-138420428953119) box27034_9_gram166 box27034_9_gram167
private theorem box27034_9_gram165_checked : box27034_9_gram165.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram164_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram165_run box27034_9_gram165_left_eq box27034_9_gram165_right_eq box27034_9_gram166_checked box27034_9_gram167_checked

private def box27034_9_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram164_right.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_9_gram168_run0 : Option (Grid 12) := box27034_9_gram168_run0Rows.map Grid.ofRows
private theorem box27034_9_gram168_run0_eq : (box27034_9_gram164_right.bind (run row27034Orientation.signs 1 0xb310)) = box27034_9_gram168_run0 := by decide +kernel

private theorem box27034_9_gram168_run : box27034_9_gram164_right.bind (run row27034Orientation.signs 1 0xb310) = box27034_9_gram168_run0 :=
  box27034_9_gram168_run0_eq

private def box27034_9_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram168_run0 0 0 4 6 (-138420428953119) false).map Grid.toRows)
private def box27034_9_gram168_left : Option (Grid 12) := box27034_9_gram168_leftRows.map Grid.ofRows
private theorem box27034_9_gram168_left_eq : splitChild? row27034Orientation.signs box27034_9_gram168_run0 0 0 4 6 (-138420428953119) false = box27034_9_gram168_left := by decide +kernel

private def box27034_9_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram168_run0 0 0 4 6 (-138420428953119) true).map Grid.toRows)
private def box27034_9_gram168_right : Option (Grid 12) := box27034_9_gram168_rightRows.map Grid.ofRows
private theorem box27034_9_gram168_right_eq : splitChild? row27034Orientation.signs box27034_9_gram168_run0 0 0 4 6 (-138420428953119) true = box27034_9_gram168_right := by decide +kernel

private def box27034_9_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram168_left.bind (run row27034Orientation.signs 15 0xb460b430b364b064b4636340631061436310614361b0b140b49663946340))).map Grid.toRows)
private def box27034_9_gram169_run0 : Option (Grid 12) := box27034_9_gram169_run0Rows.map Grid.ofRows
private theorem box27034_9_gram169_run0_eq : (box27034_9_gram168_left.bind (run row27034Orientation.signs 15 0xb460b430b364b064b4636340631061436310614361b0b140b49663946340)) = box27034_9_gram169_run0 := by decide +kernel

private theorem box27034_9_gram169_run : box27034_9_gram168_left.bind (run row27034Orientation.signs 15 0xb460b430b364b064b4636340631061436310614361b0b140b49663946340) = box27034_9_gram169_run0 :=
  box27034_9_gram169_run0_eq

def box27034_9_gram169 : Tree 12 := .close 15 0xb460b430b364b064b4636340631061436310614361b0b140b49663946340
private theorem box27034_9_gram169_checked : box27034_9_gram169.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram168_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram169_run (by decide +kernel)

private def box27034_9_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram168_right.bind (run row27034Orientation.signs 12 0x60b4b463b351b16063406140631061436310614363406140))).map Grid.toRows)
private def box27034_9_gram170_run0 : Option (Grid 12) := box27034_9_gram170_run0Rows.map Grid.ofRows
private theorem box27034_9_gram170_run0_eq : (box27034_9_gram168_right.bind (run row27034Orientation.signs 12 0x60b4b463b351b16063406140631061436310614363406140)) = box27034_9_gram170_run0 := by decide +kernel

private theorem box27034_9_gram170_run : box27034_9_gram168_right.bind (run row27034Orientation.signs 12 0x60b4b463b351b16063406140631061436310614363406140) = box27034_9_gram170_run0 :=
  box27034_9_gram170_run0_eq

def box27034_9_gram170 : Tree 12 := .close 12 0x60b4b463b351b16063406140631061436310614363406140
private theorem box27034_9_gram170_checked : box27034_9_gram170.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram168_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram170_run (by decide +kernel)

def box27034_9_gram168 : Tree 12 := .split 1 0xb310 4 6 (-138420428953119) box27034_9_gram169 box27034_9_gram170
private theorem box27034_9_gram168_checked : box27034_9_gram168.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram164_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram168_run box27034_9_gram168_left_eq box27034_9_gram168_right_eq box27034_9_gram169_checked box27034_9_gram170_checked

def box27034_9_gram164 : Tree 12 := .split 0 0x0 0 11 (89995582244037) box27034_9_gram165 box27034_9_gram168
private theorem box27034_9_gram164_checked : box27034_9_gram164.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram152_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram164_run box27034_9_gram164_left_eq box27034_9_gram164_right_eq box27034_9_gram165_checked box27034_9_gram168_checked

def box27034_9_gram152 : Tree 12 := .split 0 0x0 4 6 (-161441033371360) box27034_9_gram153 box27034_9_gram164
private theorem box27034_9_gram152_checked : box27034_9_gram152.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram151_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram152_run box27034_9_gram152_left_eq box27034_9_gram152_right_eq box27034_9_gram153_checked box27034_9_gram164_checked

private theorem box27034_9_gram171_run : box27034_9_gram151_right.bind (run row27034Orientation.signs 0 0x0) = box27034_9_gram151_right :=
  run_from_zero row27034Orientation.signs 0 box27034_9_gram151_right

private def box27034_9_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram151_right 0 0 4 6 (-161441033371360) false).map Grid.toRows)
private def box27034_9_gram171_left : Option (Grid 12) := box27034_9_gram171_leftRows.map Grid.ofRows
private theorem box27034_9_gram171_left_eq : splitChild? row27034Orientation.signs box27034_9_gram151_right 0 0 4 6 (-161441033371360) false = box27034_9_gram171_left := by decide +kernel

private def box27034_9_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram151_right 0 0 4 6 (-161441033371360) true).map Grid.toRows)
private def box27034_9_gram171_right : Option (Grid 12) := box27034_9_gram171_rightRows.map Grid.ofRows
private theorem box27034_9_gram171_right_eq : splitChild? row27034Orientation.signs box27034_9_gram151_right 0 0 4 6 (-161441033371360) true = box27034_9_gram171_right := by decide +kernel

private def box27034_9_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram171_left.bind (run row27034Orientation.signs 3 0xb49642966394))).map Grid.toRows)
private def box27034_9_gram172_run0 : Option (Grid 12) := box27034_9_gram172_run0Rows.map Grid.ofRows
private theorem box27034_9_gram172_run0_eq : (box27034_9_gram171_left.bind (run row27034Orientation.signs 3 0xb49642966394)) = box27034_9_gram172_run0 := by decide +kernel

private theorem box27034_9_gram172_run : box27034_9_gram171_left.bind (run row27034Orientation.signs 3 0xb49642966394) = box27034_9_gram172_run0 :=
  box27034_9_gram172_run0_eq

private def box27034_9_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram172_run0 0 0 0 11 (89995582244037) false).map Grid.toRows)
private def box27034_9_gram172_left : Option (Grid 12) := box27034_9_gram172_leftRows.map Grid.ofRows
private theorem box27034_9_gram172_left_eq : splitChild? row27034Orientation.signs box27034_9_gram172_run0 0 0 0 11 (89995582244037) false = box27034_9_gram172_left := by decide +kernel

private def box27034_9_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram172_run0 0 0 0 11 (89995582244037) true).map Grid.toRows)
private def box27034_9_gram172_right : Option (Grid 12) := box27034_9_gram172_rightRows.map Grid.ofRows
private theorem box27034_9_gram172_right_eq : splitChild? row27034Orientation.signs box27034_9_gram172_run0 0 0 0 11 (89995582244037) true = box27034_9_gram172_right := by decide +kernel

private def box27034_9_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram172_left.bind (run row27034Orientation.signs 2 0xb140b410))).map Grid.toRows)
private def box27034_9_gram173_run0 : Option (Grid 12) := box27034_9_gram173_run0Rows.map Grid.ofRows
private theorem box27034_9_gram173_run0_eq : (box27034_9_gram172_left.bind (run row27034Orientation.signs 2 0xb140b410)) = box27034_9_gram173_run0 := by decide +kernel

private theorem box27034_9_gram173_run : box27034_9_gram172_left.bind (run row27034Orientation.signs 2 0xb140b410) = box27034_9_gram173_run0 :=
  box27034_9_gram173_run0_eq

private def box27034_9_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram173_run0 0 0 0 6 (92379220116636) false).map Grid.toRows)
private def box27034_9_gram173_left : Option (Grid 12) := box27034_9_gram173_leftRows.map Grid.ofRows
private theorem box27034_9_gram173_left_eq : splitChild? row27034Orientation.signs box27034_9_gram173_run0 0 0 0 6 (92379220116636) false = box27034_9_gram173_left := by decide +kernel

private def box27034_9_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram173_run0 0 0 0 6 (92379220116636) true).map Grid.toRows)
private def box27034_9_gram173_right : Option (Grid 12) := box27034_9_gram173_rightRows.map Grid.ofRows
private theorem box27034_9_gram173_right_eq : splitChild? row27034Orientation.signs box27034_9_gram173_run0 0 0 0 6 (92379220116636) true = box27034_9_gram173_right := by decide +kernel

private theorem box27034_9_gram174_run : box27034_9_gram173_left.bind (run row27034Orientation.signs 0 0x0) = box27034_9_gram173_left :=
  run_from_zero row27034Orientation.signs 0 box27034_9_gram173_left

private def box27034_9_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram173_left 0 0 4 6 (-184461637789601) false).map Grid.toRows)
private def box27034_9_gram174_left : Option (Grid 12) := box27034_9_gram174_leftRows.map Grid.ofRows
private theorem box27034_9_gram174_left_eq : splitChild? row27034Orientation.signs box27034_9_gram173_left 0 0 4 6 (-184461637789601) false = box27034_9_gram174_left := by decide +kernel

private def box27034_9_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram173_left 0 0 4 6 (-184461637789601) true).map Grid.toRows)
private def box27034_9_gram174_right : Option (Grid 12) := box27034_9_gram174_rightRows.map Grid.ofRows
private theorem box27034_9_gram174_right_eq : splitChild? row27034Orientation.signs box27034_9_gram173_left 0 0 4 6 (-184461637789601) true = box27034_9_gram174_right := by decide +kernel

private def box27034_9_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram174_left.bind (run row27034Orientation.signs 5 0xb964b94090b6b496b460))).map Grid.toRows)
private def box27034_9_gram175_run0 : Option (Grid 12) := box27034_9_gram175_run0Rows.map Grid.ofRows
private theorem box27034_9_gram175_run0_eq : (box27034_9_gram174_left.bind (run row27034Orientation.signs 5 0xb964b94090b6b496b460)) = box27034_9_gram175_run0 := by decide +kernel

private theorem box27034_9_gram175_run : box27034_9_gram174_left.bind (run row27034Orientation.signs 5 0xb964b94090b6b496b460) = box27034_9_gram175_run0 :=
  box27034_9_gram175_run0_eq

def box27034_9_gram175 : Tree 12 := .close 5 0xb964b94090b6b496b460
private theorem box27034_9_gram175_checked : box27034_9_gram175.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram174_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram175_run (by decide +kernel)

private def box27034_9_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram174_right.bind (run row27034Orientation.signs 2 0xb064b460))).map Grid.toRows)
private def box27034_9_gram176_run0 : Option (Grid 12) := box27034_9_gram176_run0Rows.map Grid.ofRows
private theorem box27034_9_gram176_run0_eq : (box27034_9_gram174_right.bind (run row27034Orientation.signs 2 0xb064b460)) = box27034_9_gram176_run0 := by decide +kernel

private theorem box27034_9_gram176_run : box27034_9_gram174_right.bind (run row27034Orientation.signs 2 0xb064b460) = box27034_9_gram176_run0 :=
  box27034_9_gram176_run0_eq

def box27034_9_gram176 : Tree 12 := .close 2 0xb064b460
private theorem box27034_9_gram176_checked : box27034_9_gram176.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram174_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram176_run (by decide +kernel)

def box27034_9_gram174 : Tree 12 := .split 0 0x0 4 6 (-184461637789601) box27034_9_gram175 box27034_9_gram176
private theorem box27034_9_gram174_checked : box27034_9_gram174.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram173_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram174_run box27034_9_gram174_left_eq box27034_9_gram174_right_eq box27034_9_gram175_checked box27034_9_gram176_checked

private def box27034_9_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram173_right.bind (run row27034Orientation.signs 6 0x321090b6936421b0b2606340))).map Grid.toRows)
private def box27034_9_gram177_run0 : Option (Grid 12) := box27034_9_gram177_run0Rows.map Grid.ofRows
private theorem box27034_9_gram177_run0_eq : (box27034_9_gram173_right.bind (run row27034Orientation.signs 6 0x321090b6936421b0b2606340)) = box27034_9_gram177_run0 := by decide +kernel

private theorem box27034_9_gram177_run : box27034_9_gram173_right.bind (run row27034Orientation.signs 6 0x321090b6936421b0b2606340) = box27034_9_gram177_run0 :=
  box27034_9_gram177_run0_eq

private def box27034_9_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram177_run0 0 0 4 6 (-184461637789601) false).map Grid.toRows)
private def box27034_9_gram177_left : Option (Grid 12) := box27034_9_gram177_leftRows.map Grid.ofRows
private theorem box27034_9_gram177_left_eq : splitChild? row27034Orientation.signs box27034_9_gram177_run0 0 0 4 6 (-184461637789601) false = box27034_9_gram177_left := by decide +kernel

private def box27034_9_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram177_run0 0 0 4 6 (-184461637789601) true).map Grid.toRows)
private def box27034_9_gram177_right : Option (Grid 12) := box27034_9_gram177_rightRows.map Grid.ofRows
private theorem box27034_9_gram177_right_eq : splitChild? row27034Orientation.signs box27034_9_gram177_run0 0 0 4 6 (-184461637789601) true = box27034_9_gram177_right := by decide +kernel

private def box27034_9_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram177_left.bind (run row27034Orientation.signs 15 0x62406420429692b3b9634260b31032109364423121b06340b140b4966394))).map Grid.toRows)
private def box27034_9_gram178_run0 : Option (Grid 12) := box27034_9_gram178_run0Rows.map Grid.ofRows
private theorem box27034_9_gram178_run0_eq : (box27034_9_gram177_left.bind (run row27034Orientation.signs 15 0x62406420429692b3b9634260b31032109364423121b06340b140b4966394)) = box27034_9_gram178_run0 := by decide +kernel

private theorem box27034_9_gram178_run : box27034_9_gram177_left.bind (run row27034Orientation.signs 15 0x62406420429692b3b9634260b31032109364423121b06340b140b4966394) = box27034_9_gram178_run0 :=
  box27034_9_gram178_run0_eq

def box27034_9_gram178 : Tree 12 := .close 15 0x62406420429692b3b9634260b31032109364423121b06340b140b4966394
private theorem box27034_9_gram178_checked : box27034_9_gram178.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram177_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram178_run (by decide +kernel)

private def box27034_9_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram177_right.bind (run row27034Orientation.signs 5 0xb094b9649063b4606340))).map Grid.toRows)
private def box27034_9_gram179_run0 : Option (Grid 12) := box27034_9_gram179_run0Rows.map Grid.ofRows
private theorem box27034_9_gram179_run0_eq : (box27034_9_gram177_right.bind (run row27034Orientation.signs 5 0xb094b9649063b4606340)) = box27034_9_gram179_run0 := by decide +kernel

private theorem box27034_9_gram179_run : box27034_9_gram177_right.bind (run row27034Orientation.signs 5 0xb094b9649063b4606340) = box27034_9_gram179_run0 :=
  box27034_9_gram179_run0_eq

def box27034_9_gram179 : Tree 12 := .close 5 0xb094b9649063b4606340
private theorem box27034_9_gram179_checked : box27034_9_gram179.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram177_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram179_run (by decide +kernel)

def box27034_9_gram177 : Tree 12 := .split 6 0x321090b6936421b0b2606340 4 6 (-184461637789601) box27034_9_gram178 box27034_9_gram179
private theorem box27034_9_gram177_checked : box27034_9_gram177.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram173_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram177_run box27034_9_gram177_left_eq box27034_9_gram177_right_eq box27034_9_gram178_checked box27034_9_gram179_checked

def box27034_9_gram173 : Tree 12 := .split 2 0xb140b410 0 6 (92379220116636) box27034_9_gram174 box27034_9_gram177
private theorem box27034_9_gram173_checked : box27034_9_gram173.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram172_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram173_run box27034_9_gram173_left_eq box27034_9_gram173_right_eq box27034_9_gram174_checked box27034_9_gram177_checked

private def box27034_9_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram172_right.bind (run row27034Orientation.signs 2 0xb140b410))).map Grid.toRows)
private def box27034_9_gram180_run0 : Option (Grid 12) := box27034_9_gram180_run0Rows.map Grid.ofRows
private theorem box27034_9_gram180_run0_eq : (box27034_9_gram172_right.bind (run row27034Orientation.signs 2 0xb140b410)) = box27034_9_gram180_run0 := by decide +kernel

private theorem box27034_9_gram180_run : box27034_9_gram172_right.bind (run row27034Orientation.signs 2 0xb140b410) = box27034_9_gram180_run0 :=
  box27034_9_gram180_run0_eq

private def box27034_9_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram180_run0 0 0 0 6 (92379220116636) false).map Grid.toRows)
private def box27034_9_gram180_left : Option (Grid 12) := box27034_9_gram180_leftRows.map Grid.ofRows
private theorem box27034_9_gram180_left_eq : splitChild? row27034Orientation.signs box27034_9_gram180_run0 0 0 0 6 (92379220116636) false = box27034_9_gram180_left := by decide +kernel

private def box27034_9_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram180_run0 0 0 0 6 (92379220116636) true).map Grid.toRows)
private def box27034_9_gram180_right : Option (Grid 12) := box27034_9_gram180_rightRows.map Grid.ofRows
private theorem box27034_9_gram180_right_eq : splitChild? row27034Orientation.signs box27034_9_gram180_run0 0 0 0 6 (92379220116636) true = box27034_9_gram180_right := by decide +kernel

private theorem box27034_9_gram181_run : box27034_9_gram180_left.bind (run row27034Orientation.signs 0 0x0) = box27034_9_gram180_left :=
  run_from_zero row27034Orientation.signs 0 box27034_9_gram180_left

private def box27034_9_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram180_left 0 0 4 6 (-184461637789601) false).map Grid.toRows)
private def box27034_9_gram181_left : Option (Grid 12) := box27034_9_gram181_leftRows.map Grid.ofRows
private theorem box27034_9_gram181_left_eq : splitChild? row27034Orientation.signs box27034_9_gram180_left 0 0 4 6 (-184461637789601) false = box27034_9_gram181_left := by decide +kernel

private def box27034_9_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram180_left 0 0 4 6 (-184461637789601) true).map Grid.toRows)
private def box27034_9_gram181_right : Option (Grid 12) := box27034_9_gram181_rightRows.map Grid.ofRows
private theorem box27034_9_gram181_right_eq : splitChild? row27034Orientation.signs box27034_9_gram180_left 0 0 4 6 (-184461637789601) true = box27034_9_gram181_right := by decide +kernel

private def box27034_9_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram181_left.bind (run row27034Orientation.signs 7 0x60949064904390b6936463406394))).map Grid.toRows)
private def box27034_9_gram182_run0 : Option (Grid 12) := box27034_9_gram182_run0Rows.map Grid.ofRows
private theorem box27034_9_gram182_run0_eq : (box27034_9_gram181_left.bind (run row27034Orientation.signs 7 0x60949064904390b6936463406394)) = box27034_9_gram182_run0 := by decide +kernel

private theorem box27034_9_gram182_run : box27034_9_gram181_left.bind (run row27034Orientation.signs 7 0x60949064904390b6936463406394) = box27034_9_gram182_run0 :=
  box27034_9_gram182_run0_eq

def box27034_9_gram182 : Tree 12 := .close 7 0x60949064904390b6936463406394
private theorem box27034_9_gram182_checked : box27034_9_gram182.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram181_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram182_run (by decide +kernel)

private def box27034_9_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram181_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_9_gram183_run0 : Option (Grid 12) := box27034_9_gram183_run0Rows.map Grid.ofRows
private theorem box27034_9_gram183_run0_eq : (box27034_9_gram181_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_9_gram183_run0 := by decide +kernel

private theorem box27034_9_gram183_run : box27034_9_gram181_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_9_gram183_run0 :=
  box27034_9_gram183_run0_eq

def box27034_9_gram183 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_9_gram183_checked : box27034_9_gram183.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram181_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram183_run (by decide +kernel)

def box27034_9_gram181 : Tree 12 := .split 0 0x0 4 6 (-184461637789601) box27034_9_gram182 box27034_9_gram183
private theorem box27034_9_gram181_checked : box27034_9_gram181.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram180_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram181_run box27034_9_gram181_left_eq box27034_9_gram181_right_eq box27034_9_gram182_checked box27034_9_gram183_checked

private def box27034_9_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram180_right.bind (run row27034Orientation.signs 3 0x321021b0b260))).map Grid.toRows)
private def box27034_9_gram184_run0 : Option (Grid 12) := box27034_9_gram184_run0Rows.map Grid.ofRows
private theorem box27034_9_gram184_run0_eq : (box27034_9_gram180_right.bind (run row27034Orientation.signs 3 0x321021b0b260)) = box27034_9_gram184_run0 := by decide +kernel

private theorem box27034_9_gram184_run : box27034_9_gram180_right.bind (run row27034Orientation.signs 3 0x321021b0b260) = box27034_9_gram184_run0 :=
  box27034_9_gram184_run0_eq

private def box27034_9_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram184_run0 0 0 4 6 (-184461637789601) false).map Grid.toRows)
private def box27034_9_gram184_left : Option (Grid 12) := box27034_9_gram184_leftRows.map Grid.ofRows
private theorem box27034_9_gram184_left_eq : splitChild? row27034Orientation.signs box27034_9_gram184_run0 0 0 4 6 (-184461637789601) false = box27034_9_gram184_left := by decide +kernel

private def box27034_9_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram184_run0 0 0 4 6 (-184461637789601) true).map Grid.toRows)
private def box27034_9_gram184_right : Option (Grid 12) := box27034_9_gram184_rightRows.map Grid.ofRows
private theorem box27034_9_gram184_right_eq : splitChild? row27034Orientation.signs box27034_9_gram184_run0 0 0 4 6 (-184461637789601) true = box27034_9_gram184_right := by decide +kernel

private def box27034_9_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram184_left.bind (run row27034Orientation.signs 14 0x62406420429692b3b9634260b3109364423121b06340b140b4966394))).map Grid.toRows)
private def box27034_9_gram185_run0 : Option (Grid 12) := box27034_9_gram185_run0Rows.map Grid.ofRows
private theorem box27034_9_gram185_run0_eq : (box27034_9_gram184_left.bind (run row27034Orientation.signs 14 0x62406420429692b3b9634260b3109364423121b06340b140b4966394)) = box27034_9_gram185_run0 := by decide +kernel

private theorem box27034_9_gram185_run : box27034_9_gram184_left.bind (run row27034Orientation.signs 14 0x62406420429692b3b9634260b3109364423121b06340b140b4966394) = box27034_9_gram185_run0 :=
  box27034_9_gram185_run0_eq

def box27034_9_gram185 : Tree 12 := .close 14 0x62406420429692b3b9634260b3109364423121b06340b140b4966394
private theorem box27034_9_gram185_checked : box27034_9_gram185.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram184_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram185_run (by decide +kernel)

private def box27034_9_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram184_right.bind (run row27034Orientation.signs 6 0x60949064906390b693646340))).map Grid.toRows)
private def box27034_9_gram186_run0 : Option (Grid 12) := box27034_9_gram186_run0Rows.map Grid.ofRows
private theorem box27034_9_gram186_run0_eq : (box27034_9_gram184_right.bind (run row27034Orientation.signs 6 0x60949064906390b693646340)) = box27034_9_gram186_run0 := by decide +kernel

private theorem box27034_9_gram186_run : box27034_9_gram184_right.bind (run row27034Orientation.signs 6 0x60949064906390b693646340) = box27034_9_gram186_run0 :=
  box27034_9_gram186_run0_eq

def box27034_9_gram186 : Tree 12 := .close 6 0x60949064906390b693646340
private theorem box27034_9_gram186_checked : box27034_9_gram186.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram184_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram186_run (by decide +kernel)

def box27034_9_gram184 : Tree 12 := .split 3 0x321021b0b260 4 6 (-184461637789601) box27034_9_gram185 box27034_9_gram186
private theorem box27034_9_gram184_checked : box27034_9_gram184.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram180_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram184_run box27034_9_gram184_left_eq box27034_9_gram184_right_eq box27034_9_gram185_checked box27034_9_gram186_checked

def box27034_9_gram180 : Tree 12 := .split 2 0xb140b410 0 6 (92379220116636) box27034_9_gram181 box27034_9_gram184
private theorem box27034_9_gram180_checked : box27034_9_gram180.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram172_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram180_run box27034_9_gram180_left_eq box27034_9_gram180_right_eq box27034_9_gram181_checked box27034_9_gram184_checked

def box27034_9_gram172 : Tree 12 := .split 3 0xb49642966394 0 11 (89995582244037) box27034_9_gram173 box27034_9_gram180
private theorem box27034_9_gram172_checked : box27034_9_gram172.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram171_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram172_run box27034_9_gram172_left_eq box27034_9_gram172_right_eq box27034_9_gram173_checked box27034_9_gram180_checked

private theorem box27034_9_gram187_run : box27034_9_gram171_right.bind (run row27034Orientation.signs 0 0x0) = box27034_9_gram171_right :=
  run_from_zero row27034Orientation.signs 0 box27034_9_gram171_right

private def box27034_9_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram171_right 0 0 0 11 (89995582244037) false).map Grid.toRows)
private def box27034_9_gram187_left : Option (Grid 12) := box27034_9_gram187_leftRows.map Grid.ofRows
private theorem box27034_9_gram187_left_eq : splitChild? row27034Orientation.signs box27034_9_gram171_right 0 0 0 11 (89995582244037) false = box27034_9_gram187_left := by decide +kernel

private def box27034_9_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram171_right 0 0 0 11 (89995582244037) true).map Grid.toRows)
private def box27034_9_gram187_right : Option (Grid 12) := box27034_9_gram187_rightRows.map Grid.ofRows
private theorem box27034_9_gram187_right_eq : splitChild? row27034Orientation.signs box27034_9_gram171_right 0 0 0 11 (89995582244037) true = box27034_9_gram187_right := by decide +kernel

private def box27034_9_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram187_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_9_gram188_run0 : Option (Grid 12) := box27034_9_gram188_run0Rows.map Grid.ofRows
private theorem box27034_9_gram188_run0_eq : (box27034_9_gram187_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_9_gram188_run0 := by decide +kernel

private theorem box27034_9_gram188_run : box27034_9_gram187_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_9_gram188_run0 :=
  box27034_9_gram188_run0_eq

private def box27034_9_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram188_run0 0 0 0 6 (92379220116636) false).map Grid.toRows)
private def box27034_9_gram188_left : Option (Grid 12) := box27034_9_gram188_leftRows.map Grid.ofRows
private theorem box27034_9_gram188_left_eq : splitChild? row27034Orientation.signs box27034_9_gram188_run0 0 0 0 6 (92379220116636) false = box27034_9_gram188_left := by decide +kernel

private def box27034_9_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram188_run0 0 0 0 6 (92379220116636) true).map Grid.toRows)
private def box27034_9_gram188_right : Option (Grid 12) := box27034_9_gram188_rightRows.map Grid.ofRows
private theorem box27034_9_gram188_right_eq : splitChild? row27034Orientation.signs box27034_9_gram188_run0 0 0 0 6 (92379220116636) true = box27034_9_gram188_right := by decide +kernel

private def box27034_9_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram188_left.bind (run row27034Orientation.signs 5 0xb46064b9b49664b0b460))).map Grid.toRows)
private def box27034_9_gram189_run0 : Option (Grid 12) := box27034_9_gram189_run0Rows.map Grid.ofRows
private theorem box27034_9_gram189_run0_eq : (box27034_9_gram188_left.bind (run row27034Orientation.signs 5 0xb46064b9b49664b0b460)) = box27034_9_gram189_run0 := by decide +kernel

private theorem box27034_9_gram189_run : box27034_9_gram188_left.bind (run row27034Orientation.signs 5 0xb46064b9b49664b0b460) = box27034_9_gram189_run0 :=
  box27034_9_gram189_run0_eq

def box27034_9_gram189 : Tree 12 := .close 5 0xb46064b9b49664b0b460
private theorem box27034_9_gram189_checked : box27034_9_gram189.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram188_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram189_run (by decide +kernel)

private def box27034_9_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram188_right.bind (run row27034Orientation.signs 14 0x429692b3b940b340324064b990b6b964936464b042b0b460b2606340))).map Grid.toRows)
private def box27034_9_gram190_run0 : Option (Grid 12) := box27034_9_gram190_run0Rows.map Grid.ofRows
private theorem box27034_9_gram190_run0_eq : (box27034_9_gram188_right.bind (run row27034Orientation.signs 14 0x429692b3b940b340324064b990b6b964936464b042b0b460b2606340)) = box27034_9_gram190_run0 := by decide +kernel

private theorem box27034_9_gram190_run : box27034_9_gram188_right.bind (run row27034Orientation.signs 14 0x429692b3b940b340324064b990b6b964936464b042b0b460b2606340) = box27034_9_gram190_run0 :=
  box27034_9_gram190_run0_eq

def box27034_9_gram190 : Tree 12 := .close 14 0x429692b3b940b340324064b990b6b964936464b042b0b460b2606340
private theorem box27034_9_gram190_checked : box27034_9_gram190.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram188_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram190_run (by decide +kernel)

def box27034_9_gram188 : Tree 12 := .split 1 0xb410 0 6 (92379220116636) box27034_9_gram189 box27034_9_gram190
private theorem box27034_9_gram188_checked : box27034_9_gram188.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram187_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram188_run box27034_9_gram188_left_eq box27034_9_gram188_right_eq box27034_9_gram189_checked box27034_9_gram190_checked

private def box27034_9_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram187_right.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_9_gram191_run0 : Option (Grid 12) := box27034_9_gram191_run0Rows.map Grid.ofRows
private theorem box27034_9_gram191_run0_eq : (box27034_9_gram187_right.bind (run row27034Orientation.signs 1 0xb310)) = box27034_9_gram191_run0 := by decide +kernel

private theorem box27034_9_gram191_run : box27034_9_gram187_right.bind (run row27034Orientation.signs 1 0xb310) = box27034_9_gram191_run0 :=
  box27034_9_gram191_run0_eq

private def box27034_9_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram191_run0 0 0 0 6 (92379220116636) false).map Grid.toRows)
private def box27034_9_gram191_left : Option (Grid 12) := box27034_9_gram191_leftRows.map Grid.ofRows
private theorem box27034_9_gram191_left_eq : splitChild? row27034Orientation.signs box27034_9_gram191_run0 0 0 0 6 (92379220116636) false = box27034_9_gram191_left := by decide +kernel

private def box27034_9_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram191_run0 0 0 0 6 (92379220116636) true).map Grid.toRows)
private def box27034_9_gram191_right : Option (Grid 12) := box27034_9_gram191_rightRows.map Grid.ofRows
private theorem box27034_9_gram191_right_eq : splitChild? row27034Orientation.signs box27034_9_gram191_run0 0 0 0 6 (92379220116636) true = box27034_9_gram191_right := by decide +kernel

private def box27034_9_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram191_left.bind (run row27034Orientation.signs 1 0x61b0))).map Grid.toRows)
private def box27034_9_gram192_run0 : Option (Grid 12) := box27034_9_gram192_run0Rows.map Grid.ofRows
private theorem box27034_9_gram192_run0_eq : (box27034_9_gram191_left.bind (run row27034Orientation.signs 1 0x61b0)) = box27034_9_gram192_run0 := by decide +kernel

private theorem box27034_9_gram192_run : box27034_9_gram191_left.bind (run row27034Orientation.signs 1 0x61b0) = box27034_9_gram192_run0 :=
  box27034_9_gram192_run0_eq

private def box27034_9_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram192_run0 0 0 4 6 (-138420428953119) false).map Grid.toRows)
private def box27034_9_gram192_left : Option (Grid 12) := box27034_9_gram192_leftRows.map Grid.ofRows
private theorem box27034_9_gram192_left_eq : splitChild? row27034Orientation.signs box27034_9_gram192_run0 0 0 4 6 (-138420428953119) false = box27034_9_gram192_left := by decide +kernel

private def box27034_9_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram192_run0 0 0 4 6 (-138420428953119) true).map Grid.toRows)
private def box27034_9_gram192_right : Option (Grid 12) := box27034_9_gram192_rightRows.map Grid.ofRows
private theorem box27034_9_gram192_right_eq : splitChild? row27034Orientation.signs box27034_9_gram192_run0 0 0 4 6 (-138420428953119) true = box27034_9_gram192_right := by decide +kernel

private def box27034_9_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram192_left.bind (run row27034Orientation.signs 3 0x64b0b460b496))).map Grid.toRows)
private def box27034_9_gram193_run0 : Option (Grid 12) := box27034_9_gram193_run0Rows.map Grid.ofRows
private theorem box27034_9_gram193_run0_eq : (box27034_9_gram192_left.bind (run row27034Orientation.signs 3 0x64b0b460b496)) = box27034_9_gram193_run0 := by decide +kernel

private theorem box27034_9_gram193_run : box27034_9_gram192_left.bind (run row27034Orientation.signs 3 0x64b0b460b496) = box27034_9_gram193_run0 :=
  box27034_9_gram193_run0_eq

def box27034_9_gram193 : Tree 12 := .close 3 0x64b0b460b496
private theorem box27034_9_gram193_checked : box27034_9_gram193.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram192_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram193_run (by decide +kernel)

private def box27034_9_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram192_right.bind (run row27034Orientation.signs 6 0xb064b4636340631061436340))).map Grid.toRows)
private def box27034_9_gram194_run0 : Option (Grid 12) := box27034_9_gram194_run0Rows.map Grid.ofRows
private theorem box27034_9_gram194_run0_eq : (box27034_9_gram192_right.bind (run row27034Orientation.signs 6 0xb064b4636340631061436340)) = box27034_9_gram194_run0 := by decide +kernel

private theorem box27034_9_gram194_run : box27034_9_gram192_right.bind (run row27034Orientation.signs 6 0xb064b4636340631061436340) = box27034_9_gram194_run0 :=
  box27034_9_gram194_run0_eq

def box27034_9_gram194 : Tree 12 := .close 6 0xb064b4636340631061436340
private theorem box27034_9_gram194_checked : box27034_9_gram194.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram192_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram194_run (by decide +kernel)

def box27034_9_gram192 : Tree 12 := .split 1 0x61b0 4 6 (-138420428953119) box27034_9_gram193 box27034_9_gram194
private theorem box27034_9_gram192_checked : box27034_9_gram192.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram191_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram192_run box27034_9_gram192_left_eq box27034_9_gram192_right_eq box27034_9_gram193_checked box27034_9_gram194_checked

private def box27034_9_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram191_right.bind (run row27034Orientation.signs 3 0x631061406120))).map Grid.toRows)
private def box27034_9_gram195_run0 : Option (Grid 12) := box27034_9_gram195_run0Rows.map Grid.ofRows
private theorem box27034_9_gram195_run0_eq : (box27034_9_gram191_right.bind (run row27034Orientation.signs 3 0x631061406120)) = box27034_9_gram195_run0 := by decide +kernel

private theorem box27034_9_gram195_run : box27034_9_gram191_right.bind (run row27034Orientation.signs 3 0x631061406120) = box27034_9_gram195_run0 :=
  box27034_9_gram195_run0_eq

private def box27034_9_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram195_run0 0 0 4 6 (-138420428953119) false).map Grid.toRows)
private def box27034_9_gram195_left : Option (Grid 12) := box27034_9_gram195_leftRows.map Grid.ofRows
private theorem box27034_9_gram195_left_eq : splitChild? row27034Orientation.signs box27034_9_gram195_run0 0 0 4 6 (-138420428953119) false = box27034_9_gram195_left := by decide +kernel

private def box27034_9_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram195_run0 0 0 4 6 (-138420428953119) true).map Grid.toRows)
private def box27034_9_gram195_right : Option (Grid 12) := box27034_9_gram195_rightRows.map Grid.ofRows
private theorem box27034_9_gram195_right_eq : splitChild? row27034Orientation.signs box27034_9_gram195_run0 0 0 4 6 (-138420428953119) true = box27034_9_gram195_right := by decide +kernel

private def box27034_9_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram195_left.bind (run row27034Orientation.signs 9 0x9064904390b6b9649364b4636340b4966394))).map Grid.toRows)
private def box27034_9_gram196_run0 : Option (Grid 12) := box27034_9_gram196_run0Rows.map Grid.ofRows
private theorem box27034_9_gram196_run0_eq : (box27034_9_gram195_left.bind (run row27034Orientation.signs 9 0x9064904390b6b9649364b4636340b4966394)) = box27034_9_gram196_run0 := by decide +kernel

private theorem box27034_9_gram196_run : box27034_9_gram195_left.bind (run row27034Orientation.signs 9 0x9064904390b6b9649364b4636340b4966394) = box27034_9_gram196_run0 :=
  box27034_9_gram196_run0_eq

def box27034_9_gram196 : Tree 12 := .close 9 0x9064904390b6b9649364b4636340b4966394
private theorem box27034_9_gram196_checked : box27034_9_gram196.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram195_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram196_run (by decide +kernel)

private def box27034_9_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram195_right.bind (run row27034Orientation.signs 9 0x9064904364b0b46090b6b9649364b4636340))).map Grid.toRows)
private def box27034_9_gram197_run0 : Option (Grid 12) := box27034_9_gram197_run0Rows.map Grid.ofRows
private theorem box27034_9_gram197_run0_eq : (box27034_9_gram195_right.bind (run row27034Orientation.signs 9 0x9064904364b0b46090b6b9649364b4636340)) = box27034_9_gram197_run0 := by decide +kernel

private theorem box27034_9_gram197_run : box27034_9_gram195_right.bind (run row27034Orientation.signs 9 0x9064904364b0b46090b6b9649364b4636340) = box27034_9_gram197_run0 :=
  box27034_9_gram197_run0_eq

def box27034_9_gram197 : Tree 12 := .close 9 0x9064904364b0b46090b6b9649364b4636340
private theorem box27034_9_gram197_checked : box27034_9_gram197.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram195_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram197_run (by decide +kernel)

def box27034_9_gram195 : Tree 12 := .split 3 0x631061406120 4 6 (-138420428953119) box27034_9_gram196 box27034_9_gram197
private theorem box27034_9_gram195_checked : box27034_9_gram195.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram191_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram195_run box27034_9_gram195_left_eq box27034_9_gram195_right_eq box27034_9_gram196_checked box27034_9_gram197_checked

def box27034_9_gram191 : Tree 12 := .split 1 0xb310 0 6 (92379220116636) box27034_9_gram192 box27034_9_gram195
private theorem box27034_9_gram191_checked : box27034_9_gram191.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram187_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram191_run box27034_9_gram191_left_eq box27034_9_gram191_right_eq box27034_9_gram192_checked box27034_9_gram195_checked

def box27034_9_gram187 : Tree 12 := .split 0 0x0 0 11 (89995582244037) box27034_9_gram188 box27034_9_gram191
private theorem box27034_9_gram187_checked : box27034_9_gram187.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram171_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram187_run box27034_9_gram187_left_eq box27034_9_gram187_right_eq box27034_9_gram188_checked box27034_9_gram191_checked

def box27034_9_gram171 : Tree 12 := .split 0 0x0 4 6 (-161441033371360) box27034_9_gram172 box27034_9_gram187
private theorem box27034_9_gram171_checked : box27034_9_gram171.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram151_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram171_run box27034_9_gram171_left_eq box27034_9_gram171_right_eq box27034_9_gram172_checked box27034_9_gram187_checked

def box27034_9_gram151 : Tree 12 := .split 0 0x0 0 6 (69358615698395) box27034_9_gram152 box27034_9_gram171
private theorem box27034_9_gram151_checked : box27034_9_gram151.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram129_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram151_run box27034_9_gram151_left_eq box27034_9_gram151_right_eq box27034_9_gram152_checked box27034_9_gram171_checked

def box27034_9_gram129 : Tree 12 := .split 2 0xb4966394 0 11 (66498250251276) box27034_9_gram130 box27034_9_gram151
private theorem box27034_9_gram129_checked : box27034_9_gram129.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram128_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram129_run box27034_9_gram129_left_eq box27034_9_gram129_right_eq box27034_9_gram130_checked box27034_9_gram151_checked

private def box27034_9_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram128_right.bind (run row27034Orientation.signs 1 0x6140))).map Grid.toRows)
private def box27034_9_gram198_run0 : Option (Grid 12) := box27034_9_gram198_run0Rows.map Grid.ofRows
private theorem box27034_9_gram198_run0_eq : (box27034_9_gram128_right.bind (run row27034Orientation.signs 1 0x6140)) = box27034_9_gram198_run0 := by decide +kernel

private theorem box27034_9_gram198_run : box27034_9_gram128_right.bind (run row27034Orientation.signs 1 0x6140) = box27034_9_gram198_run0 :=
  box27034_9_gram198_run0_eq

private def box27034_9_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram198_run0 0 0 0 11 (66498250251276) false).map Grid.toRows)
private def box27034_9_gram198_left : Option (Grid 12) := box27034_9_gram198_leftRows.map Grid.ofRows
private theorem box27034_9_gram198_left_eq : splitChild? row27034Orientation.signs box27034_9_gram198_run0 0 0 0 11 (66498250251276) false = box27034_9_gram198_left := by decide +kernel

private def box27034_9_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram198_run0 0 0 0 11 (66498250251276) true).map Grid.toRows)
private def box27034_9_gram198_right : Option (Grid 12) := box27034_9_gram198_rightRows.map Grid.ofRows
private theorem box27034_9_gram198_right_eq : splitChild? row27034Orientation.signs box27034_9_gram198_run0 0 0 0 11 (66498250251276) true = box27034_9_gram198_right := by decide +kernel

private def box27034_9_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram198_left.bind (run row27034Orientation.signs 3 0xb430b410b310))).map Grid.toRows)
private def box27034_9_gram199_run0 : Option (Grid 12) := box27034_9_gram199_run0Rows.map Grid.ofRows
private theorem box27034_9_gram199_run0_eq : (box27034_9_gram198_left.bind (run row27034Orientation.signs 3 0xb430b410b310)) = box27034_9_gram199_run0 := by decide +kernel

private theorem box27034_9_gram199_run : box27034_9_gram198_left.bind (run row27034Orientation.signs 3 0xb430b410b310) = box27034_9_gram199_run0 :=
  box27034_9_gram199_run0_eq

private def box27034_9_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram199_run0 0 0 4 6 (-69358615698396) false).map Grid.toRows)
private def box27034_9_gram199_left : Option (Grid 12) := box27034_9_gram199_leftRows.map Grid.ofRows
private theorem box27034_9_gram199_left_eq : splitChild? row27034Orientation.signs box27034_9_gram199_run0 0 0 4 6 (-69358615698396) false = box27034_9_gram199_left := by decide +kernel

private def box27034_9_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram199_run0 0 0 4 6 (-69358615698396) true).map Grid.toRows)
private def box27034_9_gram199_right : Option (Grid 12) := box27034_9_gram199_rightRows.map Grid.ofRows
private theorem box27034_9_gram199_right_eq : splitChild? row27034Orientation.signs box27034_9_gram199_run0 0 0 4 6 (-69358615698396) true = box27034_9_gram199_right := by decide +kernel

private def box27034_9_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram199_left.bind (run row27034Orientation.signs 1 0xb496))).map Grid.toRows)
private def box27034_9_gram200_run0 : Option (Grid 12) := box27034_9_gram200_run0Rows.map Grid.ofRows
private theorem box27034_9_gram200_run0_eq : (box27034_9_gram199_left.bind (run row27034Orientation.signs 1 0xb496)) = box27034_9_gram200_run0 := by decide +kernel

private theorem box27034_9_gram200_run : box27034_9_gram199_left.bind (run row27034Orientation.signs 1 0xb496) = box27034_9_gram200_run0 :=
  box27034_9_gram200_run0_eq

private def box27034_9_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram200_run0 0 0 0 6 (69358615698395) false).map Grid.toRows)
private def box27034_9_gram200_left : Option (Grid 12) := box27034_9_gram200_leftRows.map Grid.ofRows
private theorem box27034_9_gram200_left_eq : splitChild? row27034Orientation.signs box27034_9_gram200_run0 0 0 0 6 (69358615698395) false = box27034_9_gram200_left := by decide +kernel

private def box27034_9_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram200_run0 0 0 0 6 (69358615698395) true).map Grid.toRows)
private def box27034_9_gram200_right : Option (Grid 12) := box27034_9_gram200_rightRows.map Grid.ofRows
private theorem box27034_9_gram200_right_eq : splitChild? row27034Orientation.signs box27034_9_gram200_run0 0 0 0 6 (69358615698395) true = box27034_9_gram200_right := by decide +kernel

private def box27034_9_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram200_left.bind (run row27034Orientation.signs 6 0x40b5504154b050b1b140b460))).map Grid.toRows)
private def box27034_9_gram201_run0 : Option (Grid 12) := box27034_9_gram201_run0Rows.map Grid.ofRows
private theorem box27034_9_gram201_run0_eq : (box27034_9_gram200_left.bind (run row27034Orientation.signs 6 0x40b5504154b050b1b140b460)) = box27034_9_gram201_run0 := by decide +kernel

private theorem box27034_9_gram201_run : box27034_9_gram200_left.bind (run row27034Orientation.signs 6 0x40b5504154b050b1b140b460) = box27034_9_gram201_run0 :=
  box27034_9_gram201_run0_eq

def box27034_9_gram201 : Tree 12 := .close 6 0x40b5504154b050b1b140b460
private theorem box27034_9_gram201_checked : box27034_9_gram201.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram200_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram201_run (by decide +kernel)

private def box27034_9_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram200_right.bind (run row27034Orientation.signs 3 0x936463406320))).map Grid.toRows)
private def box27034_9_gram202_run0 : Option (Grid 12) := box27034_9_gram202_run0Rows.map Grid.ofRows
private theorem box27034_9_gram202_run0_eq : (box27034_9_gram200_right.bind (run row27034Orientation.signs 3 0x936463406320)) = box27034_9_gram202_run0 := by decide +kernel

private theorem box27034_9_gram202_run : box27034_9_gram200_right.bind (run row27034Orientation.signs 3 0x936463406320) = box27034_9_gram202_run0 :=
  box27034_9_gram202_run0_eq

private def box27034_9_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram202_run0 0 0 0 11 (43000918258515) false).map Grid.toRows)
private def box27034_9_gram202_left : Option (Grid 12) := box27034_9_gram202_leftRows.map Grid.ofRows
private theorem box27034_9_gram202_left_eq : splitChild? row27034Orientation.signs box27034_9_gram202_run0 0 0 0 11 (43000918258515) false = box27034_9_gram202_left := by decide +kernel

private def box27034_9_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram202_run0 0 0 0 11 (43000918258515) true).map Grid.toRows)
private def box27034_9_gram202_right : Option (Grid 12) := box27034_9_gram202_rightRows.map Grid.ofRows
private theorem box27034_9_gram202_right_eq : splitChild? row27034Orientation.signs box27034_9_gram202_run0 0 0 0 11 (43000918258515) true = box27034_9_gram202_right := by decide +kernel

private def box27034_9_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram202_left.bind (run row27034Orientation.signs 11 0x6420429692b342b0936432b0b34063b4b964b460b260))).map Grid.toRows)
private def box27034_9_gram203_run0 : Option (Grid 12) := box27034_9_gram203_run0Rows.map Grid.ofRows
private theorem box27034_9_gram203_run0_eq : (box27034_9_gram202_left.bind (run row27034Orientation.signs 11 0x6420429692b342b0936432b0b34063b4b964b460b260)) = box27034_9_gram203_run0 := by decide +kernel

private theorem box27034_9_gram203_run : box27034_9_gram202_left.bind (run row27034Orientation.signs 11 0x6420429692b342b0936432b0b34063b4b964b460b260) = box27034_9_gram203_run0 :=
  box27034_9_gram203_run0_eq

def box27034_9_gram203 : Tree 12 := .close 11 0x6420429692b342b0936432b0b34063b4b964b460b260
private theorem box27034_9_gram203_checked : box27034_9_gram203.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram202_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram203_run (by decide +kernel)

private def box27034_9_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram202_right.bind (run row27034Orientation.signs 16 0xb460b4506420429692b350b350b132b0b340b140b96442b0b460b260b430b410))).map Grid.toRows)
private def box27034_9_gram204_run0 : Option (Grid 12) := box27034_9_gram204_run0Rows.map Grid.ofRows
private theorem box27034_9_gram204_run0_eq : (box27034_9_gram202_right.bind (run row27034Orientation.signs 16 0xb460b4506420429692b350b350b132b0b340b140b96442b0b460b260b430b410)) = box27034_9_gram204_run0 := by decide +kernel

private theorem box27034_9_gram204_run : box27034_9_gram202_right.bind (run row27034Orientation.signs 16 0xb460b4506420429692b350b350b132b0b340b140b96442b0b460b260b430b410) = box27034_9_gram204_run0 :=
  box27034_9_gram204_run0_eq

def box27034_9_gram204 : Tree 12 := .close 16 0xb460b4506420429692b350b350b132b0b340b140b96442b0b460b260b430b410
private theorem box27034_9_gram204_checked : box27034_9_gram204.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram202_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram204_run (by decide +kernel)

def box27034_9_gram202 : Tree 12 := .split 3 0x936463406320 0 11 (43000918258515) box27034_9_gram203 box27034_9_gram204
private theorem box27034_9_gram202_checked : box27034_9_gram202.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram200_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram202_run box27034_9_gram202_left_eq box27034_9_gram202_right_eq box27034_9_gram203_checked box27034_9_gram204_checked

def box27034_9_gram200 : Tree 12 := .split 1 0xb496 0 6 (69358615698395) box27034_9_gram201 box27034_9_gram202
private theorem box27034_9_gram200_checked : box27034_9_gram200.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram199_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram200_run box27034_9_gram200_left_eq box27034_9_gram200_right_eq box27034_9_gram201_checked box27034_9_gram202_checked

private def box27034_9_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram199_right.bind (run row27034Orientation.signs 2 0x61436340))).map Grid.toRows)
private def box27034_9_gram205_run0 : Option (Grid 12) := box27034_9_gram205_run0Rows.map Grid.ofRows
private theorem box27034_9_gram205_run0_eq : (box27034_9_gram199_right.bind (run row27034Orientation.signs 2 0x61436340)) = box27034_9_gram205_run0 := by decide +kernel

private theorem box27034_9_gram205_run : box27034_9_gram199_right.bind (run row27034Orientation.signs 2 0x61436340) = box27034_9_gram205_run0 :=
  box27034_9_gram205_run0_eq

private def box27034_9_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram205_run0 0 0 0 6 (69358615698395) false).map Grid.toRows)
private def box27034_9_gram205_left : Option (Grid 12) := box27034_9_gram205_leftRows.map Grid.ofRows
private theorem box27034_9_gram205_left_eq : splitChild? row27034Orientation.signs box27034_9_gram205_run0 0 0 0 6 (69358615698395) false = box27034_9_gram205_left := by decide +kernel

private def box27034_9_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram205_run0 0 0 0 6 (69358615698395) true).map Grid.toRows)
private def box27034_9_gram205_right : Option (Grid 12) := box27034_9_gram205_rightRows.map Grid.ofRows
private theorem box27034_9_gram205_right_eq : splitChild? row27034Orientation.signs box27034_9_gram205_run0 0 0 0 6 (69358615698395) true = box27034_9_gram205_right := by decide +kernel

private def box27034_9_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram205_left.bind (run row27034Orientation.signs 13 0xb54154b0b460b1606140b13060b4b064b4635061634061406310))).map Grid.toRows)
private def box27034_9_gram206_run0 : Option (Grid 12) := box27034_9_gram206_run0Rows.map Grid.ofRows
private theorem box27034_9_gram206_run0_eq : (box27034_9_gram205_left.bind (run row27034Orientation.signs 13 0xb54154b0b460b1606140b13060b4b064b4635061634061406310)) = box27034_9_gram206_run0 := by decide +kernel

private theorem box27034_9_gram206_run : box27034_9_gram205_left.bind (run row27034Orientation.signs 13 0xb54154b0b460b1606140b13060b4b064b4635061634061406310) = box27034_9_gram206_run0 :=
  box27034_9_gram206_run0_eq

def box27034_9_gram206 : Tree 12 := .close 13 0xb54154b0b460b1606140b13060b4b064b4635061634061406310
private theorem box27034_9_gram206_checked : box27034_9_gram206.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram205_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram206_run (by decide +kernel)

private def box27034_9_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram205_right.bind (run row27034Orientation.signs 13 0x503153b0b34050b4b04350b1b460b1606140b463614363406310))).map Grid.toRows)
private def box27034_9_gram207_run0 : Option (Grid 12) := box27034_9_gram207_run0Rows.map Grid.ofRows
private theorem box27034_9_gram207_run0_eq : (box27034_9_gram205_right.bind (run row27034Orientation.signs 13 0x503153b0b34050b4b04350b1b460b1606140b463614363406310)) = box27034_9_gram207_run0 := by decide +kernel

private theorem box27034_9_gram207_run : box27034_9_gram205_right.bind (run row27034Orientation.signs 13 0x503153b0b34050b4b04350b1b460b1606140b463614363406310) = box27034_9_gram207_run0 :=
  box27034_9_gram207_run0_eq

def box27034_9_gram207 : Tree 12 := .close 13 0x503153b0b34050b4b04350b1b460b1606140b463614363406310
private theorem box27034_9_gram207_checked : box27034_9_gram207.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram205_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram207_run (by decide +kernel)

def box27034_9_gram205 : Tree 12 := .split 2 0x61436340 0 6 (69358615698395) box27034_9_gram206 box27034_9_gram207
private theorem box27034_9_gram205_checked : box27034_9_gram205.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram199_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram205_run box27034_9_gram205_left_eq box27034_9_gram205_right_eq box27034_9_gram206_checked box27034_9_gram207_checked

def box27034_9_gram199 : Tree 12 := .split 3 0xb430b410b310 4 6 (-69358615698396) box27034_9_gram200 box27034_9_gram205
private theorem box27034_9_gram199_checked : box27034_9_gram199.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram198_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram199_run box27034_9_gram199_left_eq box27034_9_gram199_right_eq box27034_9_gram200_checked box27034_9_gram205_checked

private def box27034_9_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram198_right.bind (run row27034Orientation.signs 2 0xb430b310))).map Grid.toRows)
private def box27034_9_gram208_run0 : Option (Grid 12) := box27034_9_gram208_run0Rows.map Grid.ofRows
private theorem box27034_9_gram208_run0_eq : (box27034_9_gram198_right.bind (run row27034Orientation.signs 2 0xb430b310)) = box27034_9_gram208_run0 := by decide +kernel

private theorem box27034_9_gram208_run : box27034_9_gram198_right.bind (run row27034Orientation.signs 2 0xb430b310) = box27034_9_gram208_run0 :=
  box27034_9_gram208_run0_eq

private def box27034_9_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram208_run0 0 0 4 6 (-69358615698396) false).map Grid.toRows)
private def box27034_9_gram208_left : Option (Grid 12) := box27034_9_gram208_leftRows.map Grid.ofRows
private theorem box27034_9_gram208_left_eq : splitChild? row27034Orientation.signs box27034_9_gram208_run0 0 0 4 6 (-69358615698396) false = box27034_9_gram208_left := by decide +kernel

private def box27034_9_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram208_run0 0 0 4 6 (-69358615698396) true).map Grid.toRows)
private def box27034_9_gram208_right : Option (Grid 12) := box27034_9_gram208_rightRows.map Grid.ofRows
private theorem box27034_9_gram208_right_eq : splitChild? row27034Orientation.signs box27034_9_gram208_run0 0 0 4 6 (-69358615698396) true = box27034_9_gram208_right := by decide +kernel

private theorem box27034_9_gram209_run : box27034_9_gram208_left.bind (run row27034Orientation.signs 0 0x0) = box27034_9_gram208_left :=
  run_from_zero row27034Orientation.signs 0 box27034_9_gram208_left

private def box27034_9_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram208_left 0 0 0 6 (69358615698395) false).map Grid.toRows)
private def box27034_9_gram209_left : Option (Grid 12) := box27034_9_gram209_leftRows.map Grid.ofRows
private theorem box27034_9_gram209_left_eq : splitChild? row27034Orientation.signs box27034_9_gram208_left 0 0 0 6 (69358615698395) false = box27034_9_gram209_left := by decide +kernel

private def box27034_9_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram208_left 0 0 0 6 (69358615698395) true).map Grid.toRows)
private def box27034_9_gram209_right : Option (Grid 12) := box27034_9_gram209_rightRows.map Grid.ofRows
private theorem box27034_9_gram209_right_eq : splitChild? row27034Orientation.signs box27034_9_gram208_left 0 0 0 6 (69358615698395) true = box27034_9_gram209_right := by decide +kernel

private def box27034_9_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram209_left.bind (run row27034Orientation.signs 10 0xb064b043b460b463634063106143634061406320))).map Grid.toRows)
private def box27034_9_gram210_run0 : Option (Grid 12) := box27034_9_gram210_run0Rows.map Grid.ofRows
private theorem box27034_9_gram210_run0_eq : (box27034_9_gram209_left.bind (run row27034Orientation.signs 10 0xb064b043b460b463634063106143634061406320)) = box27034_9_gram210_run0 := by decide +kernel

private theorem box27034_9_gram210_run : box27034_9_gram209_left.bind (run row27034Orientation.signs 10 0xb064b043b460b463634063106143634061406320) = box27034_9_gram210_run0 :=
  box27034_9_gram210_run0_eq

def box27034_9_gram210 : Tree 12 := .close 10 0xb064b043b460b463634063106143634061406320
private theorem box27034_9_gram210_checked : box27034_9_gram210.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram209_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram210_run (by decide +kernel)

private def box27034_9_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram209_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_9_gram211_run0 : Option (Grid 12) := box27034_9_gram211_run0Rows.map Grid.ofRows
private theorem box27034_9_gram211_run0_eq : (box27034_9_gram209_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_9_gram211_run0 := by decide +kernel

private theorem box27034_9_gram211_run : box27034_9_gram209_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_9_gram211_run0 :=
  box27034_9_gram211_run0_eq

private def box27034_9_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram211_run0 0 0 0 11 (89995582244037) false).map Grid.toRows)
private def box27034_9_gram211_left : Option (Grid 12) := box27034_9_gram211_leftRows.map Grid.ofRows
private theorem box27034_9_gram211_left_eq : splitChild? row27034Orientation.signs box27034_9_gram211_run0 0 0 0 11 (89995582244037) false = box27034_9_gram211_left := by decide +kernel

private def box27034_9_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram211_run0 0 0 0 11 (89995582244037) true).map Grid.toRows)
private def box27034_9_gram211_right : Option (Grid 12) := box27034_9_gram211_rightRows.map Grid.ofRows
private theorem box27034_9_gram211_right_eq : splitChild? row27034Orientation.signs box27034_9_gram211_run0 0 0 0 11 (89995582244037) true = box27034_9_gram211_right := by decide +kernel

private def box27034_9_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram211_left.bind (run row27034Orientation.signs 3 0x61b0b430b130))).map Grid.toRows)
private def box27034_9_gram212_run0 : Option (Grid 12) := box27034_9_gram212_run0Rows.map Grid.ofRows
private theorem box27034_9_gram212_run0_eq : (box27034_9_gram211_left.bind (run row27034Orientation.signs 3 0x61b0b430b130)) = box27034_9_gram212_run0 := by decide +kernel

private theorem box27034_9_gram212_run : box27034_9_gram211_left.bind (run row27034Orientation.signs 3 0x61b0b430b130) = box27034_9_gram212_run0 :=
  box27034_9_gram212_run0_eq

private def box27034_9_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram212_run0 0 0 0 6 (92379220116636) false).map Grid.toRows)
private def box27034_9_gram212_left : Option (Grid 12) := box27034_9_gram212_leftRows.map Grid.ofRows
private theorem box27034_9_gram212_left_eq : splitChild? row27034Orientation.signs box27034_9_gram212_run0 0 0 0 6 (92379220116636) false = box27034_9_gram212_left := by decide +kernel

private def box27034_9_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram212_run0 0 0 0 6 (92379220116636) true).map Grid.toRows)
private def box27034_9_gram212_right : Option (Grid 12) := box27034_9_gram212_rightRows.map Grid.ofRows
private theorem box27034_9_gram212_right_eq : splitChild? row27034Orientation.signs box27034_9_gram212_run0 0 0 0 6 (92379220116636) true = box27034_9_gram212_right := by decide +kernel

private def box27034_9_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram212_left.bind (run row27034Orientation.signs 7 0xb064b46363406310614363406310))).map Grid.toRows)
private def box27034_9_gram213_run0 : Option (Grid 12) := box27034_9_gram213_run0Rows.map Grid.ofRows
private theorem box27034_9_gram213_run0_eq : (box27034_9_gram212_left.bind (run row27034Orientation.signs 7 0xb064b46363406310614363406310)) = box27034_9_gram213_run0 := by decide +kernel

private theorem box27034_9_gram213_run : box27034_9_gram212_left.bind (run row27034Orientation.signs 7 0xb064b46363406310614363406310) = box27034_9_gram213_run0 :=
  box27034_9_gram213_run0_eq

def box27034_9_gram213 : Tree 12 := .close 7 0xb064b46363406310614363406310
private theorem box27034_9_gram213_checked : box27034_9_gram213.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram212_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram213_run (by decide +kernel)

private def box27034_9_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram212_right.bind (run row27034Orientation.signs 14 0x40b550b4b04354b150b154b0b460b1606140b4636143634063106120))).map Grid.toRows)
private def box27034_9_gram214_run0 : Option (Grid 12) := box27034_9_gram214_run0Rows.map Grid.ofRows
private theorem box27034_9_gram214_run0_eq : (box27034_9_gram212_right.bind (run row27034Orientation.signs 14 0x40b550b4b04354b150b154b0b460b1606140b4636143634063106120)) = box27034_9_gram214_run0 := by decide +kernel

private theorem box27034_9_gram214_run : box27034_9_gram212_right.bind (run row27034Orientation.signs 14 0x40b550b4b04354b150b154b0b460b1606140b4636143634063106120) = box27034_9_gram214_run0 :=
  box27034_9_gram214_run0_eq

def box27034_9_gram214 : Tree 12 := .close 14 0x40b550b4b04354b150b154b0b460b1606140b4636143634063106120
private theorem box27034_9_gram214_checked : box27034_9_gram214.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram212_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram214_run (by decide +kernel)

def box27034_9_gram212 : Tree 12 := .split 3 0x61b0b430b130 0 6 (92379220116636) box27034_9_gram213 box27034_9_gram214
private theorem box27034_9_gram212_checked : box27034_9_gram212.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram211_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram212_run box27034_9_gram212_left_eq box27034_9_gram212_right_eq box27034_9_gram213_checked box27034_9_gram214_checked

private def box27034_9_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram211_right.bind (run row27034Orientation.signs 9 0x60b46054504165b064b054b0b460b430b410))).map Grid.toRows)
private def box27034_9_gram215_run0 : Option (Grid 12) := box27034_9_gram215_run0Rows.map Grid.ofRows
private theorem box27034_9_gram215_run0_eq : (box27034_9_gram211_right.bind (run row27034Orientation.signs 9 0x60b46054504165b064b054b0b460b430b410)) = box27034_9_gram215_run0 := by decide +kernel

private theorem box27034_9_gram215_run : box27034_9_gram211_right.bind (run row27034Orientation.signs 9 0x60b46054504165b064b054b0b460b430b410) = box27034_9_gram215_run0 :=
  box27034_9_gram215_run0_eq

def box27034_9_gram215 : Tree 12 := .close 9 0x60b46054504165b064b054b0b460b430b410
private theorem box27034_9_gram215_checked : box27034_9_gram215.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram211_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram215_run (by decide +kernel)

def box27034_9_gram211 : Tree 12 := .split 1 0x6120 0 11 (89995582244037) box27034_9_gram212 box27034_9_gram215
private theorem box27034_9_gram211_checked : box27034_9_gram211.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram209_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram211_run box27034_9_gram211_left_eq box27034_9_gram211_right_eq box27034_9_gram212_checked box27034_9_gram215_checked

def box27034_9_gram209 : Tree 12 := .split 0 0x0 0 6 (69358615698395) box27034_9_gram210 box27034_9_gram211
private theorem box27034_9_gram209_checked : box27034_9_gram209.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram208_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram209_run box27034_9_gram209_left_eq box27034_9_gram209_right_eq box27034_9_gram210_checked box27034_9_gram211_checked

private def box27034_9_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram208_right.bind (run row27034Orientation.signs 2 0x61436340))).map Grid.toRows)
private def box27034_9_gram216_run0 : Option (Grid 12) := box27034_9_gram216_run0Rows.map Grid.ofRows
private theorem box27034_9_gram216_run0_eq : (box27034_9_gram208_right.bind (run row27034Orientation.signs 2 0x61436340)) = box27034_9_gram216_run0 := by decide +kernel

private theorem box27034_9_gram216_run : box27034_9_gram208_right.bind (run row27034Orientation.signs 2 0x61436340) = box27034_9_gram216_run0 :=
  box27034_9_gram216_run0_eq

private def box27034_9_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram216_run0 0 0 0 6 (69358615698395) false).map Grid.toRows)
private def box27034_9_gram216_left : Option (Grid 12) := box27034_9_gram216_leftRows.map Grid.ofRows
private theorem box27034_9_gram216_left_eq : splitChild? row27034Orientation.signs box27034_9_gram216_run0 0 0 0 6 (69358615698395) false = box27034_9_gram216_left := by decide +kernel

private def box27034_9_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram216_run0 0 0 0 6 (69358615698395) true).map Grid.toRows)
private def box27034_9_gram216_right : Option (Grid 12) := box27034_9_gram216_rightRows.map Grid.ofRows
private theorem box27034_9_gram216_right_eq : splitChild? row27034Orientation.signs box27034_9_gram216_run0 0 0 0 6 (69358615698395) true = box27034_9_gram216_right := by decide +kernel

private def box27034_9_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram216_left.bind (run row27034Orientation.signs 4 0x41b0b460b1606140))).map Grid.toRows)
private def box27034_9_gram217_run0 : Option (Grid 12) := box27034_9_gram217_run0Rows.map Grid.ofRows
private theorem box27034_9_gram217_run0_eq : (box27034_9_gram216_left.bind (run row27034Orientation.signs 4 0x41b0b460b1606140)) = box27034_9_gram217_run0 := by decide +kernel

private theorem box27034_9_gram217_run : box27034_9_gram216_left.bind (run row27034Orientation.signs 4 0x41b0b460b1606140) = box27034_9_gram217_run0 :=
  box27034_9_gram217_run0_eq

def box27034_9_gram217 : Tree 12 := .close 4 0x41b0b460b1606140
private theorem box27034_9_gram217_checked : box27034_9_gram217.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram216_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram217_run (by decide +kernel)

private def box27034_9_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram216_right.bind (run row27034Orientation.signs 4 0xb463b46063406310))).map Grid.toRows)
private def box27034_9_gram218_run0 : Option (Grid 12) := box27034_9_gram218_run0Rows.map Grid.ofRows
private theorem box27034_9_gram218_run0_eq : (box27034_9_gram216_right.bind (run row27034Orientation.signs 4 0xb463b46063406310)) = box27034_9_gram218_run0 := by decide +kernel

private theorem box27034_9_gram218_run : box27034_9_gram216_right.bind (run row27034Orientation.signs 4 0xb463b46063406310) = box27034_9_gram218_run0 :=
  box27034_9_gram218_run0_eq

def box27034_9_gram218 : Tree 12 := .close 4 0xb463b46063406310
private theorem box27034_9_gram218_checked : box27034_9_gram218.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram216_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram218_run (by decide +kernel)

def box27034_9_gram216 : Tree 12 := .split 2 0x61436340 0 6 (69358615698395) box27034_9_gram217 box27034_9_gram218
private theorem box27034_9_gram216_checked : box27034_9_gram216.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram208_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram216_run box27034_9_gram216_left_eq box27034_9_gram216_right_eq box27034_9_gram217_checked box27034_9_gram218_checked

def box27034_9_gram208 : Tree 12 := .split 2 0xb430b310 4 6 (-69358615698396) box27034_9_gram209 box27034_9_gram216
private theorem box27034_9_gram208_checked : box27034_9_gram208.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram198_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram208_run box27034_9_gram208_left_eq box27034_9_gram208_right_eq box27034_9_gram209_checked box27034_9_gram216_checked

def box27034_9_gram198 : Tree 12 := .split 1 0x6140 0 11 (66498250251276) box27034_9_gram199 box27034_9_gram208
private theorem box27034_9_gram198_checked : box27034_9_gram198.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram128_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram198_run box27034_9_gram198_left_eq box27034_9_gram198_right_eq box27034_9_gram199_checked box27034_9_gram208_checked

def box27034_9_gram128 : Tree 12 := .split 2 0x90626320 4 6 (-115399824534878) box27034_9_gram129 box27034_9_gram198
theorem box27034_9_gram128_checked : box27034_9_gram128.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram127_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram128_run box27034_9_gram128_left_eq box27034_9_gram128_right_eq box27034_9_gram129_checked box27034_9_gram198_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
