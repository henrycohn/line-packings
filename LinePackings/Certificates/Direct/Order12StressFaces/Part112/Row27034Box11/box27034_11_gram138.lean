module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box11.Bounds

/-! # Gram checks for row 27034 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27034_11_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram137_left.bind (run row27034Orientation.signs 2 0x90626320))).map Grid.toRows)
private def box27034_11_gram138_run0 : Option (Grid 12) := box27034_11_gram138_run0Rows.map Grid.ofRows
private theorem box27034_11_gram138_run0_eq : (box27034_11_gram137_left.bind (run row27034Orientation.signs 2 0x90626320)) = box27034_11_gram138_run0 := by decide +kernel

private theorem box27034_11_gram138_run : box27034_11_gram137_left.bind (run row27034Orientation.signs 2 0x90626320) = box27034_11_gram138_run0 :=
  box27034_11_gram138_run0_eq

private def box27034_11_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram138_run0 0 0 4 6 (-116858542213403) false).map Grid.toRows)
private def box27034_11_gram138_left : Option (Grid 12) := box27034_11_gram138_leftRows.map Grid.ofRows
private theorem box27034_11_gram138_left_eq : splitChild? row27034Orientation.signs box27034_11_gram138_run0 0 0 4 6 (-116858542213403) false = box27034_11_gram138_left := by decide +kernel

private def box27034_11_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram138_run0 0 0 4 6 (-116858542213403) true).map Grid.toRows)
private def box27034_11_gram138_right : Option (Grid 12) := box27034_11_gram138_rightRows.map Grid.ofRows
private theorem box27034_11_gram138_right_eq : splitChild? row27034Orientation.signs box27034_11_gram138_run0 0 0 4 6 (-116858542213403) true = box27034_11_gram138_right := by decide +kernel

private def box27034_11_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram138_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_11_gram139_run0 : Option (Grid 12) := box27034_11_gram139_run0Rows.map Grid.ofRows
private theorem box27034_11_gram139_run0_eq : (box27034_11_gram138_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_11_gram139_run0 := by decide +kernel

private theorem box27034_11_gram139_run : box27034_11_gram138_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_11_gram139_run0 :=
  box27034_11_gram139_run0_eq

private def box27034_11_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram139_run0 0 0 0 11 (67867550951036) false).map Grid.toRows)
private def box27034_11_gram139_left : Option (Grid 12) := box27034_11_gram139_leftRows.map Grid.ofRows
private theorem box27034_11_gram139_left_eq : splitChild? row27034Orientation.signs box27034_11_gram139_run0 0 0 0 11 (67867550951036) false = box27034_11_gram139_left := by decide +kernel

private def box27034_11_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram139_run0 0 0 0 11 (67867550951036) true).map Grid.toRows)
private def box27034_11_gram139_right : Option (Grid 12) := box27034_11_gram139_rightRows.map Grid.ofRows
private theorem box27034_11_gram139_right_eq : splitChild? row27034Orientation.signs box27034_11_gram139_run0 0 0 0 11 (67867550951036) true = box27034_11_gram139_right := by decide +kernel

private def box27034_11_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram139_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_11_gram140_run0 : Option (Grid 12) := box27034_11_gram140_run0Rows.map Grid.ofRows
private theorem box27034_11_gram140_run0_eq : (box27034_11_gram139_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_11_gram140_run0 := by decide +kernel

private theorem box27034_11_gram140_run : box27034_11_gram139_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_11_gram140_run0 :=
  box27034_11_gram140_run0_eq

private def box27034_11_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram140_run0 0 0 0 6 (71177256309250) false).map Grid.toRows)
private def box27034_11_gram140_left : Option (Grid 12) := box27034_11_gram140_leftRows.map Grid.ofRows
private theorem box27034_11_gram140_left_eq : splitChild? row27034Orientation.signs box27034_11_gram140_run0 0 0 0 6 (71177256309250) false = box27034_11_gram140_left := by decide +kernel

private def box27034_11_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram140_run0 0 0 0 6 (71177256309250) true).map Grid.toRows)
private def box27034_11_gram140_right : Option (Grid 12) := box27034_11_gram140_rightRows.map Grid.ofRows
private theorem box27034_11_gram140_right_eq : splitChild? row27034Orientation.signs box27034_11_gram140_run0 0 0 0 6 (71177256309250) true = box27034_11_gram140_right := by decide +kernel

private def box27034_11_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram140_left.bind (run row27034Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box27034_11_gram141_run0 : Option (Grid 12) := box27034_11_gram141_run0Rows.map Grid.ofRows
private theorem box27034_11_gram141_run0_eq : (box27034_11_gram140_left.bind (run row27034Orientation.signs 1 0x90b6)) = box27034_11_gram141_run0 := by decide +kernel

private theorem box27034_11_gram141_run : box27034_11_gram140_left.bind (run row27034Orientation.signs 1 0x90b6) = box27034_11_gram141_run0 :=
  box27034_11_gram141_run0_eq

private def box27034_11_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram141_run0 0 0 4 6 (-162539828117555) false).map Grid.toRows)
private def box27034_11_gram141_left : Option (Grid 12) := box27034_11_gram141_leftRows.map Grid.ofRows
private theorem box27034_11_gram141_left_eq : splitChild? row27034Orientation.signs box27034_11_gram141_run0 0 0 4 6 (-162539828117555) false = box27034_11_gram141_left := by decide +kernel

private def box27034_11_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram141_run0 0 0 4 6 (-162539828117555) true).map Grid.toRows)
private def box27034_11_gram141_right : Option (Grid 12) := box27034_11_gram141_rightRows.map Grid.ofRows
private theorem box27034_11_gram141_right_eq : splitChild? row27034Orientation.signs box27034_11_gram141_run0 0 0 4 6 (-162539828117555) true = box27034_11_gram141_right := by decide +kernel

private def box27034_11_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram141_left.bind (run row27034Orientation.signs 4 0xb496b940b496b460))).map Grid.toRows)
private def box27034_11_gram142_run0 : Option (Grid 12) := box27034_11_gram142_run0Rows.map Grid.ofRows
private theorem box27034_11_gram142_run0_eq : (box27034_11_gram141_left.bind (run row27034Orientation.signs 4 0xb496b940b496b460)) = box27034_11_gram142_run0 := by decide +kernel

private theorem box27034_11_gram142_run : box27034_11_gram141_left.bind (run row27034Orientation.signs 4 0xb496b940b496b460) = box27034_11_gram142_run0 :=
  box27034_11_gram142_run0_eq

def box27034_11_gram142 : Tree 12 := .close 4 0xb496b940b496b460
private theorem box27034_11_gram142_checked : box27034_11_gram142.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram141_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram142_run (by decide +kernel)

private def box27034_11_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram141_right.bind (run row27034Orientation.signs 11 0xb094b964b064906464b0b46064b9b496b96464b0b460))).map Grid.toRows)
private def box27034_11_gram143_run0 : Option (Grid 12) := box27034_11_gram143_run0Rows.map Grid.ofRows
private theorem box27034_11_gram143_run0_eq : (box27034_11_gram141_right.bind (run row27034Orientation.signs 11 0xb094b964b064906464b0b46064b9b496b96464b0b460)) = box27034_11_gram143_run0 := by decide +kernel

private theorem box27034_11_gram143_run : box27034_11_gram141_right.bind (run row27034Orientation.signs 11 0xb094b964b064906464b0b46064b9b496b96464b0b460) = box27034_11_gram143_run0 :=
  box27034_11_gram143_run0_eq

def box27034_11_gram143 : Tree 12 := .close 11 0xb094b964b064906464b0b46064b9b496b96464b0b460
private theorem box27034_11_gram143_checked : box27034_11_gram143.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram141_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram143_run (by decide +kernel)

def box27034_11_gram141 : Tree 12 := .split 1 0x90b6 4 6 (-162539828117555) box27034_11_gram142 box27034_11_gram143
private theorem box27034_11_gram141_checked : box27034_11_gram141.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram140_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram141_run box27034_11_gram141_left_eq box27034_11_gram141_right_eq box27034_11_gram142_checked box27034_11_gram143_checked

private theorem box27034_11_gram144_run : box27034_11_gram140_right.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram140_right :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram140_right

private def box27034_11_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram140_right 0 0 4 6 (-162539828117555) false).map Grid.toRows)
private def box27034_11_gram144_left : Option (Grid 12) := box27034_11_gram144_leftRows.map Grid.ofRows
private theorem box27034_11_gram144_left_eq : splitChild? row27034Orientation.signs box27034_11_gram140_right 0 0 4 6 (-162539828117555) false = box27034_11_gram144_left := by decide +kernel

private def box27034_11_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram140_right 0 0 4 6 (-162539828117555) true).map Grid.toRows)
private def box27034_11_gram144_right : Option (Grid 12) := box27034_11_gram144_rightRows.map Grid.ofRows
private theorem box27034_11_gram144_right_eq : splitChild? row27034Orientation.signs box27034_11_gram140_right 0 0 4 6 (-162539828117555) true = box27034_11_gram144_right := by decide +kernel

private def box27034_11_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram144_left.bind (run row27034Orientation.signs 1 0xb496))).map Grid.toRows)
private def box27034_11_gram145_run0 : Option (Grid 12) := box27034_11_gram145_run0Rows.map Grid.ofRows
private theorem box27034_11_gram145_run0_eq : (box27034_11_gram144_left.bind (run row27034Orientation.signs 1 0xb496)) = box27034_11_gram145_run0 := by decide +kernel

private theorem box27034_11_gram145_run : box27034_11_gram144_left.bind (run row27034Orientation.signs 1 0xb496) = box27034_11_gram145_run0 :=
  box27034_11_gram145_run0_eq

private def box27034_11_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram145_run0 0 0 0 11 (44475290439257) false).map Grid.toRows)
private def box27034_11_gram145_left : Option (Grid 12) := box27034_11_gram145_leftRows.map Grid.ofRows
private theorem box27034_11_gram145_left_eq : splitChild? row27034Orientation.signs box27034_11_gram145_run0 0 0 0 11 (44475290439257) false = box27034_11_gram145_left := by decide +kernel

private def box27034_11_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram145_run0 0 0 0 11 (44475290439257) true).map Grid.toRows)
private def box27034_11_gram145_right : Option (Grid 12) := box27034_11_gram145_rightRows.map Grid.ofRows
private theorem box27034_11_gram145_right_eq : splitChild? row27034Orientation.signs box27034_11_gram145_run0 0 0 0 11 (44475290439257) true = box27034_11_gram145_right := by decide +kernel

private theorem box27034_11_gram146_run : box27034_11_gram145_left.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram145_left :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram145_left

private def box27034_11_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram145_left 0 0 0 6 (94017899261326) false).map Grid.toRows)
private def box27034_11_gram146_left : Option (Grid 12) := box27034_11_gram146_leftRows.map Grid.ofRows
private theorem box27034_11_gram146_left_eq : splitChild? row27034Orientation.signs box27034_11_gram145_left 0 0 0 6 (94017899261326) false = box27034_11_gram146_left := by decide +kernel

private def box27034_11_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram145_left 0 0 0 6 (94017899261326) true).map Grid.toRows)
private def box27034_11_gram146_right : Option (Grid 12) := box27034_11_gram146_rightRows.map Grid.ofRows
private theorem box27034_11_gram146_right_eq : splitChild? row27034Orientation.signs box27034_11_gram145_left 0 0 0 6 (94017899261326) true = box27034_11_gram146_right := by decide +kernel

private def box27034_11_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram146_left.bind (run row27034Orientation.signs 7 0x93646310614061b0b140b460b260))).map Grid.toRows)
private def box27034_11_gram147_run0 : Option (Grid 12) := box27034_11_gram147_run0Rows.map Grid.ofRows
private theorem box27034_11_gram147_run0_eq : (box27034_11_gram146_left.bind (run row27034Orientation.signs 7 0x93646310614061b0b140b460b260)) = box27034_11_gram147_run0 := by decide +kernel

private theorem box27034_11_gram147_run : box27034_11_gram146_left.bind (run row27034Orientation.signs 7 0x93646310614061b0b140b460b260) = box27034_11_gram147_run0 :=
  box27034_11_gram147_run0_eq

private def box27034_11_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram147_run0 0 0 4 6 (-185380471069631) false).map Grid.toRows)
private def box27034_11_gram147_left : Option (Grid 12) := box27034_11_gram147_leftRows.map Grid.ofRows
private theorem box27034_11_gram147_left_eq : splitChild? row27034Orientation.signs box27034_11_gram147_run0 0 0 4 6 (-185380471069631) false = box27034_11_gram147_left := by decide +kernel

private def box27034_11_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram147_run0 0 0 4 6 (-185380471069631) true).map Grid.toRows)
private def box27034_11_gram147_right : Option (Grid 12) := box27034_11_gram147_rightRows.map Grid.ofRows
private theorem box27034_11_gram147_right_eq : splitChild? row27034Orientation.signs box27034_11_gram147_run0 0 0 4 6 (-185380471069631) true = box27034_11_gram147_right := by decide +kernel

private def box27034_11_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram147_left.bind (run row27034Orientation.signs 8 0x9064906292b0b96090b4b96490636340))).map Grid.toRows)
private def box27034_11_gram148_run0 : Option (Grid 12) := box27034_11_gram148_run0Rows.map Grid.ofRows
private theorem box27034_11_gram148_run0_eq : (box27034_11_gram147_left.bind (run row27034Orientation.signs 8 0x9064906292b0b96090b4b96490636340)) = box27034_11_gram148_run0 := by decide +kernel

private theorem box27034_11_gram148_run : box27034_11_gram147_left.bind (run row27034Orientation.signs 8 0x9064906292b0b96090b4b96490636340) = box27034_11_gram148_run0 :=
  box27034_11_gram148_run0_eq

def box27034_11_gram148 : Tree 12 := .close 8 0x9064906292b0b96090b4b96490636340
private theorem box27034_11_gram148_checked : box27034_11_gram148.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram147_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram148_run (by decide +kernel)

private def box27034_11_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram147_right.bind (run row27034Orientation.signs 7 0x209692b490b4b964906342b0b460))).map Grid.toRows)
private def box27034_11_gram149_run0 : Option (Grid 12) := box27034_11_gram149_run0Rows.map Grid.ofRows
private theorem box27034_11_gram149_run0_eq : (box27034_11_gram147_right.bind (run row27034Orientation.signs 7 0x209692b490b4b964906342b0b460)) = box27034_11_gram149_run0 := by decide +kernel

private theorem box27034_11_gram149_run : box27034_11_gram147_right.bind (run row27034Orientation.signs 7 0x209692b490b4b964906342b0b460) = box27034_11_gram149_run0 :=
  box27034_11_gram149_run0_eq

def box27034_11_gram149 : Tree 12 := .close 7 0x209692b490b4b964906342b0b460
private theorem box27034_11_gram149_checked : box27034_11_gram149.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram147_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram149_run (by decide +kernel)

def box27034_11_gram147 : Tree 12 := .split 7 0x93646310614061b0b140b460b260 4 6 (-185380471069631) box27034_11_gram148 box27034_11_gram149
private theorem box27034_11_gram147_checked : box27034_11_gram147.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram146_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram147_run box27034_11_gram147_left_eq box27034_11_gram147_right_eq box27034_11_gram148_checked box27034_11_gram149_checked

private def box27034_11_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram146_right.bind (run row27034Orientation.signs 2 0x90b6b260))).map Grid.toRows)
private def box27034_11_gram150_run0 : Option (Grid 12) := box27034_11_gram150_run0Rows.map Grid.ofRows
private theorem box27034_11_gram150_run0_eq : (box27034_11_gram146_right.bind (run row27034Orientation.signs 2 0x90b6b260)) = box27034_11_gram150_run0 := by decide +kernel

private theorem box27034_11_gram150_run : box27034_11_gram146_right.bind (run row27034Orientation.signs 2 0x90b6b260) = box27034_11_gram150_run0 :=
  box27034_11_gram150_run0_eq

private def box27034_11_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram150_run0 0 0 4 6 (-185380471069631) false).map Grid.toRows)
private def box27034_11_gram150_left : Option (Grid 12) := box27034_11_gram150_leftRows.map Grid.ofRows
private theorem box27034_11_gram150_left_eq : splitChild? row27034Orientation.signs box27034_11_gram150_run0 0 0 4 6 (-185380471069631) false = box27034_11_gram150_left := by decide +kernel

private def box27034_11_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram150_run0 0 0 4 6 (-185380471069631) true).map Grid.toRows)
private def box27034_11_gram150_right : Option (Grid 12) := box27034_11_gram150_rightRows.map Grid.ofRows
private theorem box27034_11_gram150_right_eq : splitChild? row27034Orientation.signs box27034_11_gram150_run0 0 0 4 6 (-185380471069631) true = box27034_11_gram150_right := by decide +kernel

private def box27034_11_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram150_left.bind (run row27034Orientation.signs 9 0x9064906292b090b4b96490b6b496b964b460))).map Grid.toRows)
private def box27034_11_gram151_run0 : Option (Grid 12) := box27034_11_gram151_run0Rows.map Grid.ofRows
private theorem box27034_11_gram151_run0_eq : (box27034_11_gram150_left.bind (run row27034Orientation.signs 9 0x9064906292b090b4b96490b6b496b964b460)) = box27034_11_gram151_run0 := by decide +kernel

private theorem box27034_11_gram151_run : box27034_11_gram150_left.bind (run row27034Orientation.signs 9 0x9064906292b090b4b96490b6b496b964b460) = box27034_11_gram151_run0 :=
  box27034_11_gram151_run0_eq

def box27034_11_gram151 : Tree 12 := .close 9 0x9064906292b090b4b96490b6b496b964b460
private theorem box27034_11_gram151_checked : box27034_11_gram151.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram150_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram151_run (by decide +kernel)

private def box27034_11_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram150_right.bind (run row27034Orientation.signs 5 0xb92092b690b4b964b460))).map Grid.toRows)
private def box27034_11_gram152_run0 : Option (Grid 12) := box27034_11_gram152_run0Rows.map Grid.ofRows
private theorem box27034_11_gram152_run0_eq : (box27034_11_gram150_right.bind (run row27034Orientation.signs 5 0xb92092b690b4b964b460)) = box27034_11_gram152_run0 := by decide +kernel

private theorem box27034_11_gram152_run : box27034_11_gram150_right.bind (run row27034Orientation.signs 5 0xb92092b690b4b964b460) = box27034_11_gram152_run0 :=
  box27034_11_gram152_run0_eq

def box27034_11_gram152 : Tree 12 := .close 5 0xb92092b690b4b964b460
private theorem box27034_11_gram152_checked : box27034_11_gram152.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram150_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram152_run (by decide +kernel)

def box27034_11_gram150 : Tree 12 := .split 2 0x90b6b260 4 6 (-185380471069631) box27034_11_gram151 box27034_11_gram152
private theorem box27034_11_gram150_checked : box27034_11_gram150.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram146_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram150_run box27034_11_gram150_left_eq box27034_11_gram150_right_eq box27034_11_gram151_checked box27034_11_gram152_checked

def box27034_11_gram146 : Tree 12 := .split 0 0x0 0 6 (94017899261326) box27034_11_gram147 box27034_11_gram150
private theorem box27034_11_gram146_checked : box27034_11_gram146.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram145_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram146_run box27034_11_gram146_left_eq box27034_11_gram146_right_eq box27034_11_gram147_checked box27034_11_gram150_checked

private theorem box27034_11_gram153_run : box27034_11_gram145_right.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram145_right :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram145_right

private def box27034_11_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram145_right 0 0 0 6 (94017899261326) false).map Grid.toRows)
private def box27034_11_gram153_left : Option (Grid 12) := box27034_11_gram153_leftRows.map Grid.ofRows
private theorem box27034_11_gram153_left_eq : splitChild? row27034Orientation.signs box27034_11_gram145_right 0 0 0 6 (94017899261326) false = box27034_11_gram153_left := by decide +kernel

private def box27034_11_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram145_right 0 0 0 6 (94017899261326) true).map Grid.toRows)
private def box27034_11_gram153_right : Option (Grid 12) := box27034_11_gram153_rightRows.map Grid.ofRows
private theorem box27034_11_gram153_right_eq : splitChild? row27034Orientation.signs box27034_11_gram145_right 0 0 0 6 (94017899261326) true = box27034_11_gram153_right := by decide +kernel

private def box27034_11_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram153_left.bind (run row27034Orientation.signs 3 0x90b6b460b260))).map Grid.toRows)
private def box27034_11_gram154_run0 : Option (Grid 12) := box27034_11_gram154_run0Rows.map Grid.ofRows
private theorem box27034_11_gram154_run0_eq : (box27034_11_gram153_left.bind (run row27034Orientation.signs 3 0x90b6b460b260)) = box27034_11_gram154_run0 := by decide +kernel

private theorem box27034_11_gram154_run : box27034_11_gram153_left.bind (run row27034Orientation.signs 3 0x90b6b460b260) = box27034_11_gram154_run0 :=
  box27034_11_gram154_run0_eq

private def box27034_11_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram154_run0 0 0 4 6 (-185380471069631) false).map Grid.toRows)
private def box27034_11_gram154_left : Option (Grid 12) := box27034_11_gram154_leftRows.map Grid.ofRows
private theorem box27034_11_gram154_left_eq : splitChild? row27034Orientation.signs box27034_11_gram154_run0 0 0 4 6 (-185380471069631) false = box27034_11_gram154_left := by decide +kernel

private def box27034_11_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram154_run0 0 0 4 6 (-185380471069631) true).map Grid.toRows)
private def box27034_11_gram154_right : Option (Grid 12) := box27034_11_gram154_rightRows.map Grid.ofRows
private theorem box27034_11_gram154_right_eq : splitChild? row27034Orientation.signs box27034_11_gram154_run0 0 0 4 6 (-185380471069631) true = box27034_11_gram154_right := by decide +kernel

private def box27034_11_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram154_left.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b496))).map Grid.toRows)
private def box27034_11_gram155_run0 : Option (Grid 12) := box27034_11_gram155_run0Rows.map Grid.ofRows
private theorem box27034_11_gram155_run0_eq : (box27034_11_gram154_left.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b496)) = box27034_11_gram155_run0 := by decide +kernel

private theorem box27034_11_gram155_run : box27034_11_gram154_left.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b496) = box27034_11_gram155_run0 :=
  box27034_11_gram155_run0_eq

def box27034_11_gram155 : Tree 12 := .close 6 0x209692b490b4b96442b0b496
private theorem box27034_11_gram155_checked : box27034_11_gram155.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram154_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram155_run (by decide +kernel)

private def box27034_11_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram154_right.bind (run row27034Orientation.signs 3 0xb094b964b460))).map Grid.toRows)
private def box27034_11_gram156_run0 : Option (Grid 12) := box27034_11_gram156_run0Rows.map Grid.ofRows
private theorem box27034_11_gram156_run0_eq : (box27034_11_gram154_right.bind (run row27034Orientation.signs 3 0xb094b964b460)) = box27034_11_gram156_run0 := by decide +kernel

private theorem box27034_11_gram156_run : box27034_11_gram154_right.bind (run row27034Orientation.signs 3 0xb094b964b460) = box27034_11_gram156_run0 :=
  box27034_11_gram156_run0_eq

def box27034_11_gram156 : Tree 12 := .close 3 0xb094b964b460
private theorem box27034_11_gram156_checked : box27034_11_gram156.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram154_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram156_run (by decide +kernel)

def box27034_11_gram154 : Tree 12 := .split 3 0x90b6b460b260 4 6 (-185380471069631) box27034_11_gram155 box27034_11_gram156
private theorem box27034_11_gram154_checked : box27034_11_gram154.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram153_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram154_run box27034_11_gram154_left_eq box27034_11_gram154_right_eq box27034_11_gram155_checked box27034_11_gram156_checked

private def box27034_11_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram153_right.bind (run row27034Orientation.signs 2 0x90b6b260))).map Grid.toRows)
private def box27034_11_gram157_run0 : Option (Grid 12) := box27034_11_gram157_run0Rows.map Grid.ofRows
private theorem box27034_11_gram157_run0_eq : (box27034_11_gram153_right.bind (run row27034Orientation.signs 2 0x90b6b260)) = box27034_11_gram157_run0 := by decide +kernel

private theorem box27034_11_gram157_run : box27034_11_gram153_right.bind (run row27034Orientation.signs 2 0x90b6b260) = box27034_11_gram157_run0 :=
  box27034_11_gram157_run0_eq

private def box27034_11_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram157_run0 0 0 4 6 (-185380471069631) false).map Grid.toRows)
private def box27034_11_gram157_left : Option (Grid 12) := box27034_11_gram157_leftRows.map Grid.ofRows
private theorem box27034_11_gram157_left_eq : splitChild? row27034Orientation.signs box27034_11_gram157_run0 0 0 4 6 (-185380471069631) false = box27034_11_gram157_left := by decide +kernel

private def box27034_11_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram157_run0 0 0 4 6 (-185380471069631) true).map Grid.toRows)
private def box27034_11_gram157_right : Option (Grid 12) := box27034_11_gram157_rightRows.map Grid.ofRows
private theorem box27034_11_gram157_right_eq : splitChild? row27034Orientation.signs box27034_11_gram157_run0 0 0 4 6 (-185380471069631) true = box27034_11_gram157_right := by decide +kernel

private def box27034_11_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram157_left.bind (run row27034Orientation.signs 7 0x9064906292b090b4b964b496b460))).map Grid.toRows)
private def box27034_11_gram158_run0 : Option (Grid 12) := box27034_11_gram158_run0Rows.map Grid.ofRows
private theorem box27034_11_gram158_run0_eq : (box27034_11_gram157_left.bind (run row27034Orientation.signs 7 0x9064906292b090b4b964b496b460)) = box27034_11_gram158_run0 := by decide +kernel

private theorem box27034_11_gram158_run : box27034_11_gram157_left.bind (run row27034Orientation.signs 7 0x9064906292b090b4b964b496b460) = box27034_11_gram158_run0 :=
  box27034_11_gram158_run0_eq

def box27034_11_gram158 : Tree 12 := .close 7 0x9064906292b090b4b964b496b460
private theorem box27034_11_gram158_checked : box27034_11_gram158.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram157_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram158_run (by decide +kernel)

private def box27034_11_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram157_right.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b460))).map Grid.toRows)
private def box27034_11_gram159_run0 : Option (Grid 12) := box27034_11_gram159_run0Rows.map Grid.ofRows
private theorem box27034_11_gram159_run0_eq : (box27034_11_gram157_right.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b460)) = box27034_11_gram159_run0 := by decide +kernel

private theorem box27034_11_gram159_run : box27034_11_gram157_right.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b460) = box27034_11_gram159_run0 :=
  box27034_11_gram159_run0_eq

def box27034_11_gram159 : Tree 12 := .close 6 0x209692b490b4b96442b0b460
private theorem box27034_11_gram159_checked : box27034_11_gram159.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram157_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram159_run (by decide +kernel)

def box27034_11_gram157 : Tree 12 := .split 2 0x90b6b260 4 6 (-185380471069631) box27034_11_gram158 box27034_11_gram159
private theorem box27034_11_gram157_checked : box27034_11_gram157.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram153_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram157_run box27034_11_gram157_left_eq box27034_11_gram157_right_eq box27034_11_gram158_checked box27034_11_gram159_checked

def box27034_11_gram153 : Tree 12 := .split 0 0x0 0 6 (94017899261326) box27034_11_gram154 box27034_11_gram157
private theorem box27034_11_gram153_checked : box27034_11_gram153.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram145_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram153_run box27034_11_gram153_left_eq box27034_11_gram153_right_eq box27034_11_gram154_checked box27034_11_gram157_checked

def box27034_11_gram145 : Tree 12 := .split 1 0xb496 0 11 (44475290439257) box27034_11_gram146 box27034_11_gram153
private theorem box27034_11_gram145_checked : box27034_11_gram145.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram144_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram145_run box27034_11_gram145_left_eq box27034_11_gram145_right_eq box27034_11_gram146_checked box27034_11_gram153_checked

private theorem box27034_11_gram160_run : box27034_11_gram144_right.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram144_right :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram144_right

private def box27034_11_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram144_right 0 0 0 11 (44475290439257) false).map Grid.toRows)
private def box27034_11_gram160_left : Option (Grid 12) := box27034_11_gram160_leftRows.map Grid.ofRows
private theorem box27034_11_gram160_left_eq : splitChild? row27034Orientation.signs box27034_11_gram144_right 0 0 0 11 (44475290439257) false = box27034_11_gram160_left := by decide +kernel

private def box27034_11_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram144_right 0 0 0 11 (44475290439257) true).map Grid.toRows)
private def box27034_11_gram160_right : Option (Grid 12) := box27034_11_gram160_rightRows.map Grid.ofRows
private theorem box27034_11_gram160_right_eq : splitChild? row27034Orientation.signs box27034_11_gram144_right 0 0 0 11 (44475290439257) true = box27034_11_gram160_right := by decide +kernel

private def box27034_11_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram160_left.bind (run row27034Orientation.signs 8 0x936463406310614061b0b340b140b460))).map Grid.toRows)
private def box27034_11_gram161_run0 : Option (Grid 12) := box27034_11_gram161_run0Rows.map Grid.ofRows
private theorem box27034_11_gram161_run0_eq : (box27034_11_gram160_left.bind (run row27034Orientation.signs 8 0x936463406310614061b0b340b140b460)) = box27034_11_gram161_run0 := by decide +kernel

private theorem box27034_11_gram161_run : box27034_11_gram160_left.bind (run row27034Orientation.signs 8 0x936463406310614061b0b340b140b460) = box27034_11_gram161_run0 :=
  box27034_11_gram161_run0_eq

private def box27034_11_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram161_run0 0 0 0 6 (94017899261326) false).map Grid.toRows)
private def box27034_11_gram161_left : Option (Grid 12) := box27034_11_gram161_leftRows.map Grid.ofRows
private theorem box27034_11_gram161_left_eq : splitChild? row27034Orientation.signs box27034_11_gram161_run0 0 0 0 6 (94017899261326) false = box27034_11_gram161_left := by decide +kernel

private def box27034_11_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram161_run0 0 0 0 6 (94017899261326) true).map Grid.toRows)
private def box27034_11_gram161_right : Option (Grid 12) := box27034_11_gram161_rightRows.map Grid.ofRows
private theorem box27034_11_gram161_right_eq : splitChild? row27034Orientation.signs box27034_11_gram161_run0 0 0 0 6 (94017899261326) true = box27034_11_gram161_right := by decide +kernel

private def box27034_11_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram161_left.bind (run row27034Orientation.signs 8 0x6420429692b3b96342b032b0b2606340))).map Grid.toRows)
private def box27034_11_gram162_run0 : Option (Grid 12) := box27034_11_gram162_run0Rows.map Grid.ofRows
private theorem box27034_11_gram162_run0_eq : (box27034_11_gram161_left.bind (run row27034Orientation.signs 8 0x6420429692b3b96342b032b0b2606340)) = box27034_11_gram162_run0 := by decide +kernel

private theorem box27034_11_gram162_run : box27034_11_gram161_left.bind (run row27034Orientation.signs 8 0x6420429692b3b96342b032b0b2606340) = box27034_11_gram162_run0 :=
  box27034_11_gram162_run0_eq

def box27034_11_gram162 : Tree 12 := .close 8 0x6420429692b3b96342b032b0b2606340
private theorem box27034_11_gram162_checked : box27034_11_gram162.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram161_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram162_run (by decide +kernel)

private def box27034_11_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram161_right.bind (run row27034Orientation.signs 7 0x429692b3b96342b032b0b2606340))).map Grid.toRows)
private def box27034_11_gram163_run0 : Option (Grid 12) := box27034_11_gram163_run0Rows.map Grid.ofRows
private theorem box27034_11_gram163_run0_eq : (box27034_11_gram161_right.bind (run row27034Orientation.signs 7 0x429692b3b96342b032b0b2606340)) = box27034_11_gram163_run0 := by decide +kernel

private theorem box27034_11_gram163_run : box27034_11_gram161_right.bind (run row27034Orientation.signs 7 0x429692b3b96342b032b0b2606340) = box27034_11_gram163_run0 :=
  box27034_11_gram163_run0_eq

def box27034_11_gram163 : Tree 12 := .close 7 0x429692b3b96342b032b0b2606340
private theorem box27034_11_gram163_checked : box27034_11_gram163.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram161_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram163_run (by decide +kernel)

def box27034_11_gram161 : Tree 12 := .split 8 0x936463406310614061b0b340b140b460 0 6 (94017899261326) box27034_11_gram162 box27034_11_gram163
private theorem box27034_11_gram161_checked : box27034_11_gram161.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram160_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram161_run box27034_11_gram161_left_eq box27034_11_gram161_right_eq box27034_11_gram162_checked box27034_11_gram163_checked

private def box27034_11_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram160_right.bind (run row27034Orientation.signs 18 0x429692b332b0b240429692b3b963936463406310614032b061b0b340b14042b0b460b260))).map Grid.toRows)
private def box27034_11_gram164_run0 : Option (Grid 12) := box27034_11_gram164_run0Rows.map Grid.ofRows
private theorem box27034_11_gram164_run0_eq : (box27034_11_gram160_right.bind (run row27034Orientation.signs 18 0x429692b332b0b240429692b3b963936463406310614032b061b0b340b14042b0b460b260)) = box27034_11_gram164_run0 := by decide +kernel

private theorem box27034_11_gram164_run : box27034_11_gram160_right.bind (run row27034Orientation.signs 18 0x429692b332b0b240429692b3b963936463406310614032b061b0b340b14042b0b460b260) = box27034_11_gram164_run0 :=
  box27034_11_gram164_run0_eq

def box27034_11_gram164 : Tree 12 := .close 18 0x429692b332b0b240429692b3b963936463406310614032b061b0b340b14042b0b460b260
private theorem box27034_11_gram164_checked : box27034_11_gram164.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram160_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram164_run (by decide +kernel)

def box27034_11_gram160 : Tree 12 := .split 0 0x0 0 11 (44475290439257) box27034_11_gram161 box27034_11_gram164
private theorem box27034_11_gram160_checked : box27034_11_gram160.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram144_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram160_run box27034_11_gram160_left_eq box27034_11_gram160_right_eq box27034_11_gram161_checked box27034_11_gram164_checked

def box27034_11_gram144 : Tree 12 := .split 0 0x0 4 6 (-162539828117555) box27034_11_gram145 box27034_11_gram160
private theorem box27034_11_gram144_checked : box27034_11_gram144.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram140_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram144_run box27034_11_gram144_left_eq box27034_11_gram144_right_eq box27034_11_gram145_checked box27034_11_gram160_checked

def box27034_11_gram140 : Tree 12 := .split 1 0xb410 0 6 (71177256309250) box27034_11_gram141 box27034_11_gram144
private theorem box27034_11_gram140_checked : box27034_11_gram140.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram139_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram140_run box27034_11_gram140_left_eq box27034_11_gram140_right_eq box27034_11_gram141_checked box27034_11_gram144_checked

private theorem box27034_11_gram165_run : box27034_11_gram139_right.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram139_right :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram139_right

private def box27034_11_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram139_right 0 0 0 6 (71177256309250) false).map Grid.toRows)
private def box27034_11_gram165_left : Option (Grid 12) := box27034_11_gram165_leftRows.map Grid.ofRows
private theorem box27034_11_gram165_left_eq : splitChild? row27034Orientation.signs box27034_11_gram139_right 0 0 0 6 (71177256309250) false = box27034_11_gram165_left := by decide +kernel

private def box27034_11_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram139_right 0 0 0 6 (71177256309250) true).map Grid.toRows)
private def box27034_11_gram165_right : Option (Grid 12) := box27034_11_gram165_rightRows.map Grid.ofRows
private theorem box27034_11_gram165_right_eq : splitChild? row27034Orientation.signs box27034_11_gram139_right 0 0 0 6 (71177256309250) true = box27034_11_gram165_right := by decide +kernel

private theorem box27034_11_gram166_run : box27034_11_gram165_left.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram165_left :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram165_left

private def box27034_11_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram165_left 0 0 4 6 (-162539828117555) false).map Grid.toRows)
private def box27034_11_gram166_left : Option (Grid 12) := box27034_11_gram166_leftRows.map Grid.ofRows
private theorem box27034_11_gram166_left_eq : splitChild? row27034Orientation.signs box27034_11_gram165_left 0 0 4 6 (-162539828117555) false = box27034_11_gram166_left := by decide +kernel

private def box27034_11_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram165_left 0 0 4 6 (-162539828117555) true).map Grid.toRows)
private def box27034_11_gram166_right : Option (Grid 12) := box27034_11_gram166_rightRows.map Grid.ofRows
private theorem box27034_11_gram166_right_eq : splitChild? row27034Orientation.signs box27034_11_gram165_left 0 0 4 6 (-162539828117555) true = box27034_11_gram166_right := by decide +kernel

private def box27034_11_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram166_left.bind (run row27034Orientation.signs 1 0xb496))).map Grid.toRows)
private def box27034_11_gram167_run0 : Option (Grid 12) := box27034_11_gram167_run0Rows.map Grid.ofRows
private theorem box27034_11_gram167_run0_eq : (box27034_11_gram166_left.bind (run row27034Orientation.signs 1 0xb496)) = box27034_11_gram167_run0 := by decide +kernel

private theorem box27034_11_gram167_run : box27034_11_gram166_left.bind (run row27034Orientation.signs 1 0xb496) = box27034_11_gram167_run0 :=
  box27034_11_gram167_run0_eq

private def box27034_11_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram167_run0 0 0 0 11 (91259811462814) false).map Grid.toRows)
private def box27034_11_gram167_left : Option (Grid 12) := box27034_11_gram167_leftRows.map Grid.ofRows
private theorem box27034_11_gram167_left_eq : splitChild? row27034Orientation.signs box27034_11_gram167_run0 0 0 0 11 (91259811462814) false = box27034_11_gram167_left := by decide +kernel

private def box27034_11_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram167_run0 0 0 0 11 (91259811462814) true).map Grid.toRows)
private def box27034_11_gram167_right : Option (Grid 12) := box27034_11_gram167_rightRows.map Grid.ofRows
private theorem box27034_11_gram167_right_eq : splitChild? row27034Orientation.signs box27034_11_gram167_run0 0 0 0 11 (91259811462814) true = box27034_11_gram167_right := by decide +kernel

private def box27034_11_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram167_left.bind (run row27034Orientation.signs 3 0xb31090b6b410))).map Grid.toRows)
private def box27034_11_gram168_run0 : Option (Grid 12) := box27034_11_gram168_run0Rows.map Grid.ofRows
private theorem box27034_11_gram168_run0_eq : (box27034_11_gram167_left.bind (run row27034Orientation.signs 3 0xb31090b6b410)) = box27034_11_gram168_run0 := by decide +kernel

private theorem box27034_11_gram168_run : box27034_11_gram167_left.bind (run row27034Orientation.signs 3 0xb31090b6b410) = box27034_11_gram168_run0 :=
  box27034_11_gram168_run0_eq

private def box27034_11_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram168_run0 0 0 0 6 (48336613357174) false).map Grid.toRows)
private def box27034_11_gram168_left : Option (Grid 12) := box27034_11_gram168_leftRows.map Grid.ofRows
private theorem box27034_11_gram168_left_eq : splitChild? row27034Orientation.signs box27034_11_gram168_run0 0 0 0 6 (48336613357174) false = box27034_11_gram168_left := by decide +kernel

private def box27034_11_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram168_run0 0 0 0 6 (48336613357174) true).map Grid.toRows)
private def box27034_11_gram168_right : Option (Grid 12) := box27034_11_gram168_rightRows.map Grid.ofRows
private theorem box27034_11_gram168_right_eq : splitChild? row27034Orientation.signs box27034_11_gram168_run0 0 0 0 6 (48336613357174) true = box27034_11_gram168_right := by decide +kernel

private def box27034_11_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram168_left.bind (run row27034Orientation.signs 7 0x309693b490b46394b96464b0b460))).map Grid.toRows)
private def box27034_11_gram169_run0 : Option (Grid 12) := box27034_11_gram169_run0Rows.map Grid.ofRows
private theorem box27034_11_gram169_run0_eq : (box27034_11_gram168_left.bind (run row27034Orientation.signs 7 0x309693b490b46394b96464b0b460)) = box27034_11_gram169_run0 := by decide +kernel

private theorem box27034_11_gram169_run : box27034_11_gram168_left.bind (run row27034Orientation.signs 7 0x309693b490b46394b96464b0b460) = box27034_11_gram169_run0 :=
  box27034_11_gram169_run0_eq

def box27034_11_gram169 : Tree 12 := .close 7 0x309693b490b46394b96464b0b460
private theorem box27034_11_gram169_checked : box27034_11_gram169.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram168_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram169_run (by decide +kernel)

private def box27034_11_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram168_right.bind (run row27034Orientation.signs 6 0xb46064b9b496b96464b0b460))).map Grid.toRows)
private def box27034_11_gram170_run0 : Option (Grid 12) := box27034_11_gram170_run0Rows.map Grid.ofRows
private theorem box27034_11_gram170_run0_eq : (box27034_11_gram168_right.bind (run row27034Orientation.signs 6 0xb46064b9b496b96464b0b460)) = box27034_11_gram170_run0 := by decide +kernel

private theorem box27034_11_gram170_run : box27034_11_gram168_right.bind (run row27034Orientation.signs 6 0xb46064b9b496b96464b0b460) = box27034_11_gram170_run0 :=
  box27034_11_gram170_run0_eq

def box27034_11_gram170 : Tree 12 := .close 6 0xb46064b9b496b96464b0b460
private theorem box27034_11_gram170_checked : box27034_11_gram170.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram168_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram170_run (by decide +kernel)

def box27034_11_gram168 : Tree 12 := .split 3 0xb31090b6b410 0 6 (48336613357174) box27034_11_gram169 box27034_11_gram170
private theorem box27034_11_gram168_checked : box27034_11_gram168.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram167_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram168_run box27034_11_gram168_left_eq box27034_11_gram168_right_eq box27034_11_gram169_checked box27034_11_gram170_checked

private def box27034_11_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram167_right.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_11_gram171_run0 : Option (Grid 12) := box27034_11_gram171_run0Rows.map Grid.ofRows
private theorem box27034_11_gram171_run0_eq : (box27034_11_gram167_right.bind (run row27034Orientation.signs 1 0xb410)) = box27034_11_gram171_run0 := by decide +kernel

private theorem box27034_11_gram171_run : box27034_11_gram167_right.bind (run row27034Orientation.signs 1 0xb410) = box27034_11_gram171_run0 :=
  box27034_11_gram171_run0_eq

private def box27034_11_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram171_run0 0 0 0 6 (48336613357174) false).map Grid.toRows)
private def box27034_11_gram171_left : Option (Grid 12) := box27034_11_gram171_leftRows.map Grid.ofRows
private theorem box27034_11_gram171_left_eq : splitChild? row27034Orientation.signs box27034_11_gram171_run0 0 0 0 6 (48336613357174) false = box27034_11_gram171_left := by decide +kernel

private def box27034_11_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram171_run0 0 0 0 6 (48336613357174) true).map Grid.toRows)
private def box27034_11_gram171_right : Option (Grid 12) := box27034_11_gram171_rightRows.map Grid.ofRows
private theorem box27034_11_gram171_right_eq : splitChild? row27034Orientation.signs box27034_11_gram171_run0 0 0 0 6 (48336613357174) true = box27034_11_gram171_right := by decide +kernel

private theorem box27034_11_gram172_run : box27034_11_gram171_left.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram171_left :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram171_left

private def box27034_11_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram171_left 0 0 4 6 (-185380471069631) false).map Grid.toRows)
private def box27034_11_gram172_left : Option (Grid 12) := box27034_11_gram172_leftRows.map Grid.ofRows
private theorem box27034_11_gram172_left_eq : splitChild? row27034Orientation.signs box27034_11_gram171_left 0 0 4 6 (-185380471069631) false = box27034_11_gram172_left := by decide +kernel

private def box27034_11_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram171_left 0 0 4 6 (-185380471069631) true).map Grid.toRows)
private def box27034_11_gram172_right : Option (Grid 12) := box27034_11_gram172_rightRows.map Grid.ofRows
private theorem box27034_11_gram172_right_eq : splitChild? row27034Orientation.signs box27034_11_gram171_left 0 0 4 6 (-185380471069631) true = box27034_11_gram172_right := by decide +kernel

private def box27034_11_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram172_left.bind (run row27034Orientation.signs 3 0x64b0b460b496))).map Grid.toRows)
private def box27034_11_gram173_run0 : Option (Grid 12) := box27034_11_gram173_run0Rows.map Grid.ofRows
private theorem box27034_11_gram173_run0_eq : (box27034_11_gram172_left.bind (run row27034Orientation.signs 3 0x64b0b460b496)) = box27034_11_gram173_run0 := by decide +kernel

private theorem box27034_11_gram173_run : box27034_11_gram172_left.bind (run row27034Orientation.signs 3 0x64b0b460b496) = box27034_11_gram173_run0 :=
  box27034_11_gram173_run0_eq

def box27034_11_gram173 : Tree 12 := .close 3 0x64b0b460b496
private theorem box27034_11_gram173_checked : box27034_11_gram173.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram172_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram173_run (by decide +kernel)

private def box27034_11_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram172_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_11_gram174_run0 : Option (Grid 12) := box27034_11_gram174_run0Rows.map Grid.ofRows
private theorem box27034_11_gram174_run0_eq : (box27034_11_gram172_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_11_gram174_run0 := by decide +kernel

private theorem box27034_11_gram174_run : box27034_11_gram172_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_11_gram174_run0 :=
  box27034_11_gram174_run0_eq

def box27034_11_gram174 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_11_gram174_checked : box27034_11_gram174.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram172_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram174_run (by decide +kernel)

def box27034_11_gram172 : Tree 12 := .split 0 0x0 4 6 (-185380471069631) box27034_11_gram173 box27034_11_gram174
private theorem box27034_11_gram172_checked : box27034_11_gram172.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram171_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram172_run box27034_11_gram172_left_eq box27034_11_gram172_right_eq box27034_11_gram173_checked box27034_11_gram174_checked

private theorem box27034_11_gram175_run : box27034_11_gram171_right.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram171_right :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram171_right

private def box27034_11_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram171_right 0 0 4 6 (-185380471069631) false).map Grid.toRows)
private def box27034_11_gram175_left : Option (Grid 12) := box27034_11_gram175_leftRows.map Grid.ofRows
private theorem box27034_11_gram175_left_eq : splitChild? row27034Orientation.signs box27034_11_gram171_right 0 0 4 6 (-185380471069631) false = box27034_11_gram175_left := by decide +kernel

private def box27034_11_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram171_right 0 0 4 6 (-185380471069631) true).map Grid.toRows)
private def box27034_11_gram175_right : Option (Grid 12) := box27034_11_gram175_rightRows.map Grid.ofRows
private theorem box27034_11_gram175_right_eq : splitChild? row27034Orientation.signs box27034_11_gram171_right 0 0 4 6 (-185380471069631) true = box27034_11_gram175_right := by decide +kernel

private def box27034_11_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram175_left.bind (run row27034Orientation.signs 3 0xb041b460b496))).map Grid.toRows)
private def box27034_11_gram176_run0 : Option (Grid 12) := box27034_11_gram176_run0Rows.map Grid.ofRows
private theorem box27034_11_gram176_run0_eq : (box27034_11_gram175_left.bind (run row27034Orientation.signs 3 0xb041b460b496)) = box27034_11_gram176_run0 := by decide +kernel

private theorem box27034_11_gram176_run : box27034_11_gram175_left.bind (run row27034Orientation.signs 3 0xb041b460b496) = box27034_11_gram176_run0 :=
  box27034_11_gram176_run0_eq

def box27034_11_gram176 : Tree 12 := .close 3 0xb041b460b496
private theorem box27034_11_gram176_checked : box27034_11_gram176.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram175_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram176_run (by decide +kernel)

private def box27034_11_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram175_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_11_gram177_run0 : Option (Grid 12) := box27034_11_gram177_run0Rows.map Grid.ofRows
private theorem box27034_11_gram177_run0_eq : (box27034_11_gram175_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_11_gram177_run0 := by decide +kernel

private theorem box27034_11_gram177_run : box27034_11_gram175_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_11_gram177_run0 :=
  box27034_11_gram177_run0_eq

def box27034_11_gram177 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_11_gram177_checked : box27034_11_gram177.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram175_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram177_run (by decide +kernel)

def box27034_11_gram175 : Tree 12 := .split 0 0x0 4 6 (-185380471069631) box27034_11_gram176 box27034_11_gram177
private theorem box27034_11_gram175_checked : box27034_11_gram175.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram171_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram175_run box27034_11_gram175_left_eq box27034_11_gram175_right_eq box27034_11_gram176_checked box27034_11_gram177_checked

def box27034_11_gram171 : Tree 12 := .split 1 0xb410 0 6 (48336613357174) box27034_11_gram172 box27034_11_gram175
private theorem box27034_11_gram171_checked : box27034_11_gram171.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram167_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram171_run box27034_11_gram171_left_eq box27034_11_gram171_right_eq box27034_11_gram172_checked box27034_11_gram175_checked

def box27034_11_gram167 : Tree 12 := .split 1 0xb496 0 11 (91259811462814) box27034_11_gram168 box27034_11_gram171
private theorem box27034_11_gram167_checked : box27034_11_gram167.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram166_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram167_run box27034_11_gram167_left_eq box27034_11_gram167_right_eq box27034_11_gram168_checked box27034_11_gram171_checked

private theorem box27034_11_gram178_run : box27034_11_gram166_right.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram166_right :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram166_right

private def box27034_11_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram166_right 0 0 0 11 (91259811462814) false).map Grid.toRows)
private def box27034_11_gram178_left : Option (Grid 12) := box27034_11_gram178_leftRows.map Grid.ofRows
private theorem box27034_11_gram178_left_eq : splitChild? row27034Orientation.signs box27034_11_gram166_right 0 0 0 11 (91259811462814) false = box27034_11_gram178_left := by decide +kernel

private def box27034_11_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram166_right 0 0 0 11 (91259811462814) true).map Grid.toRows)
private def box27034_11_gram178_right : Option (Grid 12) := box27034_11_gram178_rightRows.map Grid.ofRows
private theorem box27034_11_gram178_right_eq : splitChild? row27034Orientation.signs box27034_11_gram166_right 0 0 0 11 (91259811462814) true = box27034_11_gram178_right := by decide +kernel

private def box27034_11_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram178_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_11_gram179_run0 : Option (Grid 12) := box27034_11_gram179_run0Rows.map Grid.ofRows
private theorem box27034_11_gram179_run0_eq : (box27034_11_gram178_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_11_gram179_run0 := by decide +kernel

private theorem box27034_11_gram179_run : box27034_11_gram178_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_11_gram179_run0 :=
  box27034_11_gram179_run0_eq

private def box27034_11_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram179_run0 0 0 0 6 (48336613357174) false).map Grid.toRows)
private def box27034_11_gram179_left : Option (Grid 12) := box27034_11_gram179_leftRows.map Grid.ofRows
private theorem box27034_11_gram179_left_eq : splitChild? row27034Orientation.signs box27034_11_gram179_run0 0 0 0 6 (48336613357174) false = box27034_11_gram179_left := by decide +kernel

private def box27034_11_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram179_run0 0 0 0 6 (48336613357174) true).map Grid.toRows)
private def box27034_11_gram179_right : Option (Grid 12) := box27034_11_gram179_rightRows.map Grid.ofRows
private theorem box27034_11_gram179_right_eq : splitChild? row27034Orientation.signs box27034_11_gram179_run0 0 0 0 6 (48336613357174) true = box27034_11_gram179_right := by decide +kernel

private def box27034_11_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram179_left.bind (run row27034Orientation.signs 3 0xb49664b0b460))).map Grid.toRows)
private def box27034_11_gram180_run0 : Option (Grid 12) := box27034_11_gram180_run0Rows.map Grid.ofRows
private theorem box27034_11_gram180_run0_eq : (box27034_11_gram179_left.bind (run row27034Orientation.signs 3 0xb49664b0b460)) = box27034_11_gram180_run0 := by decide +kernel

private theorem box27034_11_gram180_run : box27034_11_gram179_left.bind (run row27034Orientation.signs 3 0xb49664b0b460) = box27034_11_gram180_run0 :=
  box27034_11_gram180_run0_eq

def box27034_11_gram180 : Tree 12 := .close 3 0xb49664b0b460
private theorem box27034_11_gram180_checked : box27034_11_gram180.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram179_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram180_run (by decide +kernel)

private def box27034_11_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram179_right.bind (run row27034Orientation.signs 3 0xb49664b0b460))).map Grid.toRows)
private def box27034_11_gram181_run0 : Option (Grid 12) := box27034_11_gram181_run0Rows.map Grid.ofRows
private theorem box27034_11_gram181_run0_eq : (box27034_11_gram179_right.bind (run row27034Orientation.signs 3 0xb49664b0b460)) = box27034_11_gram181_run0 := by decide +kernel

private theorem box27034_11_gram181_run : box27034_11_gram179_right.bind (run row27034Orientation.signs 3 0xb49664b0b460) = box27034_11_gram181_run0 :=
  box27034_11_gram181_run0_eq

def box27034_11_gram181 : Tree 12 := .close 3 0xb49664b0b460
private theorem box27034_11_gram181_checked : box27034_11_gram181.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram179_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram181_run (by decide +kernel)

def box27034_11_gram179 : Tree 12 := .split 1 0xb410 0 6 (48336613357174) box27034_11_gram180 box27034_11_gram181
private theorem box27034_11_gram179_checked : box27034_11_gram179.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram178_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram179_run box27034_11_gram179_left_eq box27034_11_gram179_right_eq box27034_11_gram180_checked box27034_11_gram181_checked

private def box27034_11_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram178_right.bind (run row27034Orientation.signs 2 0xb130b410))).map Grid.toRows)
private def box27034_11_gram182_run0 : Option (Grid 12) := box27034_11_gram182_run0Rows.map Grid.ofRows
private theorem box27034_11_gram182_run0_eq : (box27034_11_gram178_right.bind (run row27034Orientation.signs 2 0xb130b410)) = box27034_11_gram182_run0 := by decide +kernel

private theorem box27034_11_gram182_run : box27034_11_gram178_right.bind (run row27034Orientation.signs 2 0xb130b410) = box27034_11_gram182_run0 :=
  box27034_11_gram182_run0_eq

private def box27034_11_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram182_run0 0 0 0 6 (48336613357174) false).map Grid.toRows)
private def box27034_11_gram182_left : Option (Grid 12) := box27034_11_gram182_leftRows.map Grid.ofRows
private theorem box27034_11_gram182_left_eq : splitChild? row27034Orientation.signs box27034_11_gram182_run0 0 0 0 6 (48336613357174) false = box27034_11_gram182_left := by decide +kernel

private def box27034_11_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram182_run0 0 0 0 6 (48336613357174) true).map Grid.toRows)
private def box27034_11_gram182_right : Option (Grid 12) := box27034_11_gram182_rightRows.map Grid.ofRows
private theorem box27034_11_gram182_right_eq : splitChild? row27034Orientation.signs box27034_11_gram182_run0 0 0 0 6 (48336613357174) true = box27034_11_gram182_right := by decide +kernel

private def box27034_11_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram182_left.bind (run row27034Orientation.signs 16 0x64b0b460b410b16561b0b16561b0b16561b0b16561b0b16561b0b16565b061b0))).map Grid.toRows)
private def box27034_11_gram183_run0 : Option (Grid 12) := box27034_11_gram183_run0Rows.map Grid.ofRows
private theorem box27034_11_gram183_run0_eq : (box27034_11_gram182_left.bind (run row27034Orientation.signs 16 0x64b0b460b410b16561b0b16561b0b16561b0b16561b0b16561b0b16565b061b0)) = box27034_11_gram183_run0 := by decide +kernel

private theorem box27034_11_gram183_run : box27034_11_gram182_left.bind (run row27034Orientation.signs 16 0x64b0b460b410b16561b0b16561b0b16561b0b16561b0b16561b0b16565b061b0) = box27034_11_gram183_run0 :=
  box27034_11_gram183_run0_eq

def box27034_11_gram183 : Tree 12 := .close 16 0x64b0b460b410b16561b0b16561b0b16561b0b16561b0b16561b0b16565b061b0
private theorem box27034_11_gram183_checked : box27034_11_gram183.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram182_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram183_run (by decide +kernel)

private theorem box27034_11_gram184_run : box27034_11_gram182_right.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram182_right :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram182_right

private def box27034_11_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram182_right 0 0 4 6 (-139699185165479) false).map Grid.toRows)
private def box27034_11_gram184_left : Option (Grid 12) := box27034_11_gram184_leftRows.map Grid.ofRows
private theorem box27034_11_gram184_left_eq : splitChild? row27034Orientation.signs box27034_11_gram182_right 0 0 4 6 (-139699185165479) false = box27034_11_gram184_left := by decide +kernel

private def box27034_11_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram182_right 0 0 4 6 (-139699185165479) true).map Grid.toRows)
private def box27034_11_gram184_right : Option (Grid 12) := box27034_11_gram184_rightRows.map Grid.ofRows
private theorem box27034_11_gram184_right_eq : splitChild? row27034Orientation.signs box27034_11_gram182_right 0 0 4 6 (-139699185165479) true = box27034_11_gram184_right := by decide +kernel

private def box27034_11_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram184_left.bind (run row27034Orientation.signs 3 0x64b0b460b496))).map Grid.toRows)
private def box27034_11_gram185_run0 : Option (Grid 12) := box27034_11_gram185_run0Rows.map Grid.ofRows
private theorem box27034_11_gram185_run0_eq : (box27034_11_gram184_left.bind (run row27034Orientation.signs 3 0x64b0b460b496)) = box27034_11_gram185_run0 := by decide +kernel

private theorem box27034_11_gram185_run : box27034_11_gram184_left.bind (run row27034Orientation.signs 3 0x64b0b460b496) = box27034_11_gram185_run0 :=
  box27034_11_gram185_run0_eq

def box27034_11_gram185 : Tree 12 := .close 3 0x64b0b460b496
private theorem box27034_11_gram185_checked : box27034_11_gram185.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram184_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram185_run (by decide +kernel)

private def box27034_11_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram184_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_11_gram186_run0 : Option (Grid 12) := box27034_11_gram186_run0Rows.map Grid.ofRows
private theorem box27034_11_gram186_run0_eq : (box27034_11_gram184_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_11_gram186_run0 := by decide +kernel

private theorem box27034_11_gram186_run : box27034_11_gram184_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_11_gram186_run0 :=
  box27034_11_gram186_run0_eq

def box27034_11_gram186 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_11_gram186_checked : box27034_11_gram186.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram184_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram186_run (by decide +kernel)

def box27034_11_gram184 : Tree 12 := .split 0 0x0 4 6 (-139699185165479) box27034_11_gram185 box27034_11_gram186
private theorem box27034_11_gram184_checked : box27034_11_gram184.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram182_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram184_run box27034_11_gram184_left_eq box27034_11_gram184_right_eq box27034_11_gram185_checked box27034_11_gram186_checked

def box27034_11_gram182 : Tree 12 := .split 2 0xb130b410 0 6 (48336613357174) box27034_11_gram183 box27034_11_gram184
private theorem box27034_11_gram182_checked : box27034_11_gram182.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram178_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram182_run box27034_11_gram182_left_eq box27034_11_gram182_right_eq box27034_11_gram183_checked box27034_11_gram184_checked

def box27034_11_gram178 : Tree 12 := .split 0 0x0 0 11 (91259811462814) box27034_11_gram179 box27034_11_gram182
private theorem box27034_11_gram178_checked : box27034_11_gram178.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram166_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram178_run box27034_11_gram178_left_eq box27034_11_gram178_right_eq box27034_11_gram179_checked box27034_11_gram182_checked

def box27034_11_gram166 : Tree 12 := .split 0 0x0 4 6 (-162539828117555) box27034_11_gram167 box27034_11_gram178
private theorem box27034_11_gram166_checked : box27034_11_gram166.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram165_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram166_run box27034_11_gram166_left_eq box27034_11_gram166_right_eq box27034_11_gram167_checked box27034_11_gram178_checked

private theorem box27034_11_gram187_run : box27034_11_gram165_right.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram165_right :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram165_right

private def box27034_11_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram165_right 0 0 4 6 (-162539828117555) false).map Grid.toRows)
private def box27034_11_gram187_left : Option (Grid 12) := box27034_11_gram187_leftRows.map Grid.ofRows
private theorem box27034_11_gram187_left_eq : splitChild? row27034Orientation.signs box27034_11_gram165_right 0 0 4 6 (-162539828117555) false = box27034_11_gram187_left := by decide +kernel

private def box27034_11_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram165_right 0 0 4 6 (-162539828117555) true).map Grid.toRows)
private def box27034_11_gram187_right : Option (Grid 12) := box27034_11_gram187_rightRows.map Grid.ofRows
private theorem box27034_11_gram187_right_eq : splitChild? row27034Orientation.signs box27034_11_gram165_right 0 0 4 6 (-162539828117555) true = box27034_11_gram187_right := by decide +kernel

private def box27034_11_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram187_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_11_gram188_run0 : Option (Grid 12) := box27034_11_gram188_run0Rows.map Grid.ofRows
private theorem box27034_11_gram188_run0_eq : (box27034_11_gram187_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_11_gram188_run0 := by decide +kernel

private theorem box27034_11_gram188_run : box27034_11_gram187_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_11_gram188_run0 :=
  box27034_11_gram188_run0_eq

private def box27034_11_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram188_run0 0 0 0 11 (91259811462814) false).map Grid.toRows)
private def box27034_11_gram188_left : Option (Grid 12) := box27034_11_gram188_leftRows.map Grid.ofRows
private theorem box27034_11_gram188_left_eq : splitChild? row27034Orientation.signs box27034_11_gram188_run0 0 0 0 11 (91259811462814) false = box27034_11_gram188_left := by decide +kernel

private def box27034_11_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram188_run0 0 0 0 11 (91259811462814) true).map Grid.toRows)
private def box27034_11_gram188_right : Option (Grid 12) := box27034_11_gram188_rightRows.map Grid.ofRows
private theorem box27034_11_gram188_right_eq : splitChild? row27034Orientation.signs box27034_11_gram188_run0 0 0 0 11 (91259811462814) true = box27034_11_gram188_right := by decide +kernel

private def box27034_11_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram188_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_11_gram189_run0 : Option (Grid 12) := box27034_11_gram189_run0Rows.map Grid.ofRows
private theorem box27034_11_gram189_run0_eq : (box27034_11_gram188_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_11_gram189_run0 := by decide +kernel

private theorem box27034_11_gram189_run : box27034_11_gram188_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_11_gram189_run0 :=
  box27034_11_gram189_run0_eq

private def box27034_11_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram189_run0 0 0 0 6 (94017899261326) false).map Grid.toRows)
private def box27034_11_gram189_left : Option (Grid 12) := box27034_11_gram189_leftRows.map Grid.ofRows
private theorem box27034_11_gram189_left_eq : splitChild? row27034Orientation.signs box27034_11_gram189_run0 0 0 0 6 (94017899261326) false = box27034_11_gram189_left := by decide +kernel

private def box27034_11_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram189_run0 0 0 0 6 (94017899261326) true).map Grid.toRows)
private def box27034_11_gram189_right : Option (Grid 12) := box27034_11_gram189_rightRows.map Grid.ofRows
private theorem box27034_11_gram189_right_eq : splitChild? row27034Orientation.signs box27034_11_gram189_run0 0 0 0 6 (94017899261326) true = box27034_11_gram189_right := by decide +kernel

private def box27034_11_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram189_left.bind (run row27034Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box27034_11_gram190_run0 : Option (Grid 12) := box27034_11_gram190_run0Rows.map Grid.ofRows
private theorem box27034_11_gram190_run0_eq : (box27034_11_gram189_left.bind (run row27034Orientation.signs 1 0x90b6)) = box27034_11_gram190_run0 := by decide +kernel

private theorem box27034_11_gram190_run : box27034_11_gram189_left.bind (run row27034Orientation.signs 1 0x90b6) = box27034_11_gram190_run0 :=
  box27034_11_gram190_run0_eq

private def box27034_11_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram190_run0 0 0 4 6 (-185380471069631) false).map Grid.toRows)
private def box27034_11_gram190_left : Option (Grid 12) := box27034_11_gram190_leftRows.map Grid.ofRows
private theorem box27034_11_gram190_left_eq : splitChild? row27034Orientation.signs box27034_11_gram190_run0 0 0 4 6 (-185380471069631) false = box27034_11_gram190_left := by decide +kernel

private def box27034_11_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram190_run0 0 0 4 6 (-185380471069631) true).map Grid.toRows)
private def box27034_11_gram190_right : Option (Grid 12) := box27034_11_gram190_rightRows.map Grid.ofRows
private theorem box27034_11_gram190_right_eq : splitChild? row27034Orientation.signs box27034_11_gram190_run0 0 0 4 6 (-185380471069631) true = box27034_11_gram190_right := by decide +kernel

private def box27034_11_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram190_left.bind (run row27034Orientation.signs 4 0xb964b940b496b460))).map Grid.toRows)
private def box27034_11_gram191_run0 : Option (Grid 12) := box27034_11_gram191_run0Rows.map Grid.ofRows
private theorem box27034_11_gram191_run0_eq : (box27034_11_gram190_left.bind (run row27034Orientation.signs 4 0xb964b940b496b460)) = box27034_11_gram191_run0 := by decide +kernel

private theorem box27034_11_gram191_run : box27034_11_gram190_left.bind (run row27034Orientation.signs 4 0xb964b940b496b460) = box27034_11_gram191_run0 :=
  box27034_11_gram191_run0_eq

def box27034_11_gram191 : Tree 12 := .close 4 0xb964b940b496b460
private theorem box27034_11_gram191_checked : box27034_11_gram191.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram190_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram191_run (by decide +kernel)

private def box27034_11_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram190_right.bind (run row27034Orientation.signs 6 0x30949364906464b0b4606340))).map Grid.toRows)
private def box27034_11_gram192_run0 : Option (Grid 12) := box27034_11_gram192_run0Rows.map Grid.ofRows
private theorem box27034_11_gram192_run0_eq : (box27034_11_gram190_right.bind (run row27034Orientation.signs 6 0x30949364906464b0b4606340)) = box27034_11_gram192_run0 := by decide +kernel

private theorem box27034_11_gram192_run : box27034_11_gram190_right.bind (run row27034Orientation.signs 6 0x30949364906464b0b4606340) = box27034_11_gram192_run0 :=
  box27034_11_gram192_run0_eq

def box27034_11_gram192 : Tree 12 := .close 6 0x30949364906464b0b4606340
private theorem box27034_11_gram192_checked : box27034_11_gram192.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram190_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram192_run (by decide +kernel)

def box27034_11_gram190 : Tree 12 := .split 1 0x90b6 4 6 (-185380471069631) box27034_11_gram191 box27034_11_gram192
private theorem box27034_11_gram190_checked : box27034_11_gram190.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram189_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram190_run box27034_11_gram190_left_eq box27034_11_gram190_right_eq box27034_11_gram191_checked box27034_11_gram192_checked

private def box27034_11_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram189_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_11_gram193_run0 : Option (Grid 12) := box27034_11_gram193_run0Rows.map Grid.ofRows
private theorem box27034_11_gram193_run0_eq : (box27034_11_gram189_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_11_gram193_run0 := by decide +kernel

private theorem box27034_11_gram193_run : box27034_11_gram189_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_11_gram193_run0 :=
  box27034_11_gram193_run0_eq

private def box27034_11_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram193_run0 0 0 4 6 (-185380471069631) false).map Grid.toRows)
private def box27034_11_gram193_left : Option (Grid 12) := box27034_11_gram193_leftRows.map Grid.ofRows
private theorem box27034_11_gram193_left_eq : splitChild? row27034Orientation.signs box27034_11_gram193_run0 0 0 4 6 (-185380471069631) false = box27034_11_gram193_left := by decide +kernel

private def box27034_11_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram193_run0 0 0 4 6 (-185380471069631) true).map Grid.toRows)
private def box27034_11_gram193_right : Option (Grid 12) := box27034_11_gram193_rightRows.map Grid.ofRows
private theorem box27034_11_gram193_right_eq : splitChild? row27034Orientation.signs box27034_11_gram193_run0 0 0 4 6 (-185380471069631) true = box27034_11_gram193_right := by decide +kernel

private def box27034_11_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram193_left.bind (run row27034Orientation.signs 21 0x906490629231903191b090b4b9639063914390629231b31032109364914321b0b140b496639493646340))).map Grid.toRows)
private def box27034_11_gram194_run0 : Option (Grid 12) := box27034_11_gram194_run0Rows.map Grid.ofRows
private theorem box27034_11_gram194_run0_eq : (box27034_11_gram193_left.bind (run row27034Orientation.signs 21 0x906490629231903191b090b4b9639063914390629231b31032109364914321b0b140b496639493646340)) = box27034_11_gram194_run0 := by decide +kernel

private theorem box27034_11_gram194_run : box27034_11_gram193_left.bind (run row27034Orientation.signs 21 0x906490629231903191b090b4b9639063914390629231b31032109364914321b0b140b496639493646340) = box27034_11_gram194_run0 :=
  box27034_11_gram194_run0_eq

def box27034_11_gram194 : Tree 12 := .close 21 0x906490629231903191b090b4b9639063914390629231b31032109364914321b0b140b496639493646340
private theorem box27034_11_gram194_checked : box27034_11_gram194.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram193_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram194_run (by decide +kernel)

private def box27034_11_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram193_right.bind (run row27034Orientation.signs 8 0x209692b490b4b964906342b0b4606340))).map Grid.toRows)
private def box27034_11_gram195_run0 : Option (Grid 12) := box27034_11_gram195_run0Rows.map Grid.ofRows
private theorem box27034_11_gram195_run0_eq : (box27034_11_gram193_right.bind (run row27034Orientation.signs 8 0x209692b490b4b964906342b0b4606340)) = box27034_11_gram195_run0 := by decide +kernel

private theorem box27034_11_gram195_run : box27034_11_gram193_right.bind (run row27034Orientation.signs 8 0x209692b490b4b964906342b0b4606340) = box27034_11_gram195_run0 :=
  box27034_11_gram195_run0_eq

def box27034_11_gram195 : Tree 12 := .close 8 0x209692b490b4b964906342b0b4606340
private theorem box27034_11_gram195_checked : box27034_11_gram195.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram193_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram195_run (by decide +kernel)

def box27034_11_gram193 : Tree 12 := .split 1 0xb260 4 6 (-185380471069631) box27034_11_gram194 box27034_11_gram195
private theorem box27034_11_gram193_checked : box27034_11_gram193.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram189_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram193_run box27034_11_gram193_left_eq box27034_11_gram193_right_eq box27034_11_gram194_checked box27034_11_gram195_checked

def box27034_11_gram189 : Tree 12 := .split 1 0xb410 0 6 (94017899261326) box27034_11_gram190 box27034_11_gram193
private theorem box27034_11_gram189_checked : box27034_11_gram189.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram188_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram189_run box27034_11_gram189_left_eq box27034_11_gram189_right_eq box27034_11_gram190_checked box27034_11_gram193_checked

private def box27034_11_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram188_right.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_11_gram196_run0 : Option (Grid 12) := box27034_11_gram196_run0Rows.map Grid.ofRows
private theorem box27034_11_gram196_run0_eq : (box27034_11_gram188_right.bind (run row27034Orientation.signs 1 0xb310)) = box27034_11_gram196_run0 := by decide +kernel

private theorem box27034_11_gram196_run : box27034_11_gram188_right.bind (run row27034Orientation.signs 1 0xb310) = box27034_11_gram196_run0 :=
  box27034_11_gram196_run0_eq

private def box27034_11_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram196_run0 0 0 0 6 (94017899261326) false).map Grid.toRows)
private def box27034_11_gram196_left : Option (Grid 12) := box27034_11_gram196_leftRows.map Grid.ofRows
private theorem box27034_11_gram196_left_eq : splitChild? row27034Orientation.signs box27034_11_gram196_run0 0 0 0 6 (94017899261326) false = box27034_11_gram196_left := by decide +kernel

private def box27034_11_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram196_run0 0 0 0 6 (94017899261326) true).map Grid.toRows)
private def box27034_11_gram196_right : Option (Grid 12) := box27034_11_gram196_rightRows.map Grid.ofRows
private theorem box27034_11_gram196_right_eq : splitChild? row27034Orientation.signs box27034_11_gram196_run0 0 0 0 6 (94017899261326) true = box27034_11_gram196_right := by decide +kernel

private theorem box27034_11_gram197_run : box27034_11_gram196_left.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram196_left :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram196_left

private def box27034_11_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram196_left 0 0 4 6 (-185380471069631) false).map Grid.toRows)
private def box27034_11_gram197_left : Option (Grid 12) := box27034_11_gram197_leftRows.map Grid.ofRows
private theorem box27034_11_gram197_left_eq : splitChild? row27034Orientation.signs box27034_11_gram196_left 0 0 4 6 (-185380471069631) false = box27034_11_gram197_left := by decide +kernel

private def box27034_11_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram196_left 0 0 4 6 (-185380471069631) true).map Grid.toRows)
private def box27034_11_gram197_right : Option (Grid 12) := box27034_11_gram197_rightRows.map Grid.ofRows
private theorem box27034_11_gram197_right_eq : splitChild? row27034Orientation.signs box27034_11_gram196_left 0 0 4 6 (-185380471069631) true = box27034_11_gram197_right := by decide +kernel

private def box27034_11_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram197_left.bind (run row27034Orientation.signs 9 0x60949064904390b6b96493646340b4966394))).map Grid.toRows)
private def box27034_11_gram198_run0 : Option (Grid 12) := box27034_11_gram198_run0Rows.map Grid.ofRows
private theorem box27034_11_gram198_run0_eq : (box27034_11_gram197_left.bind (run row27034Orientation.signs 9 0x60949064904390b6b96493646340b4966394)) = box27034_11_gram198_run0 := by decide +kernel

private theorem box27034_11_gram198_run : box27034_11_gram197_left.bind (run row27034Orientation.signs 9 0x60949064904390b6b96493646340b4966394) = box27034_11_gram198_run0 :=
  box27034_11_gram198_run0_eq

def box27034_11_gram198 : Tree 12 := .close 9 0x60949064904390b6b96493646340b4966394
private theorem box27034_11_gram198_checked : box27034_11_gram198.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram197_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram198_run (by decide +kernel)

private def box27034_11_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram197_right.bind (run row27034Orientation.signs 3 0xb064b4636340))).map Grid.toRows)
private def box27034_11_gram199_run0 : Option (Grid 12) := box27034_11_gram199_run0Rows.map Grid.ofRows
private theorem box27034_11_gram199_run0_eq : (box27034_11_gram197_right.bind (run row27034Orientation.signs 3 0xb064b4636340)) = box27034_11_gram199_run0 := by decide +kernel

private theorem box27034_11_gram199_run : box27034_11_gram197_right.bind (run row27034Orientation.signs 3 0xb064b4636340) = box27034_11_gram199_run0 :=
  box27034_11_gram199_run0_eq

def box27034_11_gram199 : Tree 12 := .close 3 0xb064b4636340
private theorem box27034_11_gram199_checked : box27034_11_gram199.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram197_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram199_run (by decide +kernel)

def box27034_11_gram197 : Tree 12 := .split 0 0x0 4 6 (-185380471069631) box27034_11_gram198 box27034_11_gram199
private theorem box27034_11_gram197_checked : box27034_11_gram197.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram196_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram197_run box27034_11_gram197_left_eq box27034_11_gram197_right_eq box27034_11_gram198_checked box27034_11_gram199_checked

private def box27034_11_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram196_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_11_gram200_run0 : Option (Grid 12) := box27034_11_gram200_run0Rows.map Grid.ofRows
private theorem box27034_11_gram200_run0_eq : (box27034_11_gram196_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_11_gram200_run0 := by decide +kernel

private theorem box27034_11_gram200_run : box27034_11_gram196_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_11_gram200_run0 :=
  box27034_11_gram200_run0_eq

private def box27034_11_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram200_run0 0 0 4 6 (-185380471069631) false).map Grid.toRows)
private def box27034_11_gram200_left : Option (Grid 12) := box27034_11_gram200_leftRows.map Grid.ofRows
private theorem box27034_11_gram200_left_eq : splitChild? row27034Orientation.signs box27034_11_gram200_run0 0 0 4 6 (-185380471069631) false = box27034_11_gram200_left := by decide +kernel

private def box27034_11_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram200_run0 0 0 4 6 (-185380471069631) true).map Grid.toRows)
private def box27034_11_gram200_right : Option (Grid 12) := box27034_11_gram200_rightRows.map Grid.ofRows
private theorem box27034_11_gram200_right_eq : splitChild? row27034Orientation.signs box27034_11_gram200_run0 0 0 4 6 (-185380471069631) true = box27034_11_gram200_right := by decide +kernel

private def box27034_11_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram200_left.bind (run row27034Orientation.signs 23 0x906490626042903191b04260b140b42090b6429692b3b963906391434231b3103210936421b0b140b49663946340))).map Grid.toRows)
private def box27034_11_gram201_run0 : Option (Grid 12) := box27034_11_gram201_run0Rows.map Grid.ofRows
private theorem box27034_11_gram201_run0_eq : (box27034_11_gram200_left.bind (run row27034Orientation.signs 23 0x906490626042903191b04260b140b42090b6429692b3b963906391434231b3103210936421b0b140b49663946340)) = box27034_11_gram201_run0 := by decide +kernel

private theorem box27034_11_gram201_run : box27034_11_gram200_left.bind (run row27034Orientation.signs 23 0x906490626042903191b04260b140b42090b6429692b3b963906391434231b3103210936421b0b140b49663946340) = box27034_11_gram201_run0 :=
  box27034_11_gram201_run0_eq

def box27034_11_gram201 : Tree 12 := .close 23 0x906490626042903191b04260b140b42090b6429692b3b963906391434231b3103210936421b0b140b49663946340
private theorem box27034_11_gram201_checked : box27034_11_gram201.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram200_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram201_run (by decide +kernel)

private def box27034_11_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram200_right.bind (run row27034Orientation.signs 9 0xb094b9649063b46090b6b9649364b4636340))).map Grid.toRows)
private def box27034_11_gram202_run0 : Option (Grid 12) := box27034_11_gram202_run0Rows.map Grid.ofRows
private theorem box27034_11_gram202_run0_eq : (box27034_11_gram200_right.bind (run row27034Orientation.signs 9 0xb094b9649063b46090b6b9649364b4636340)) = box27034_11_gram202_run0 := by decide +kernel

private theorem box27034_11_gram202_run : box27034_11_gram200_right.bind (run row27034Orientation.signs 9 0xb094b9649063b46090b6b9649364b4636340) = box27034_11_gram202_run0 :=
  box27034_11_gram202_run0_eq

def box27034_11_gram202 : Tree 12 := .close 9 0xb094b9649063b46090b6b9649364b4636340
private theorem box27034_11_gram202_checked : box27034_11_gram202.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram200_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram202_run (by decide +kernel)

def box27034_11_gram200 : Tree 12 := .split 1 0xb260 4 6 (-185380471069631) box27034_11_gram201 box27034_11_gram202
private theorem box27034_11_gram200_checked : box27034_11_gram200.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram196_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram200_run box27034_11_gram200_left_eq box27034_11_gram200_right_eq box27034_11_gram201_checked box27034_11_gram202_checked

def box27034_11_gram196 : Tree 12 := .split 1 0xb310 0 6 (94017899261326) box27034_11_gram197 box27034_11_gram200
private theorem box27034_11_gram196_checked : box27034_11_gram196.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram188_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram196_run box27034_11_gram196_left_eq box27034_11_gram196_right_eq box27034_11_gram197_checked box27034_11_gram200_checked

def box27034_11_gram188 : Tree 12 := .split 2 0xb4966394 0 11 (91259811462814) box27034_11_gram189 box27034_11_gram196
private theorem box27034_11_gram188_checked : box27034_11_gram188.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram187_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram188_run box27034_11_gram188_left_eq box27034_11_gram188_right_eq box27034_11_gram189_checked box27034_11_gram196_checked

private theorem box27034_11_gram203_run : box27034_11_gram187_right.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram187_right :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram187_right

private def box27034_11_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram187_right 0 0 0 11 (91259811462814) false).map Grid.toRows)
private def box27034_11_gram203_left : Option (Grid 12) := box27034_11_gram203_leftRows.map Grid.ofRows
private theorem box27034_11_gram203_left_eq : splitChild? row27034Orientation.signs box27034_11_gram187_right 0 0 0 11 (91259811462814) false = box27034_11_gram203_left := by decide +kernel

private def box27034_11_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram187_right 0 0 0 11 (91259811462814) true).map Grid.toRows)
private def box27034_11_gram203_right : Option (Grid 12) := box27034_11_gram203_rightRows.map Grid.ofRows
private theorem box27034_11_gram203_right_eq : splitChild? row27034Orientation.signs box27034_11_gram187_right 0 0 0 11 (91259811462814) true = box27034_11_gram203_right := by decide +kernel

private def box27034_11_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram203_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_11_gram204_run0 : Option (Grid 12) := box27034_11_gram204_run0Rows.map Grid.ofRows
private theorem box27034_11_gram204_run0_eq : (box27034_11_gram203_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_11_gram204_run0 := by decide +kernel

private theorem box27034_11_gram204_run : box27034_11_gram203_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_11_gram204_run0 :=
  box27034_11_gram204_run0_eq

private def box27034_11_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram204_run0 0 0 0 6 (94017899261326) false).map Grid.toRows)
private def box27034_11_gram204_left : Option (Grid 12) := box27034_11_gram204_leftRows.map Grid.ofRows
private theorem box27034_11_gram204_left_eq : splitChild? row27034Orientation.signs box27034_11_gram204_run0 0 0 0 6 (94017899261326) false = box27034_11_gram204_left := by decide +kernel

private def box27034_11_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram204_run0 0 0 0 6 (94017899261326) true).map Grid.toRows)
private def box27034_11_gram204_right : Option (Grid 12) := box27034_11_gram204_rightRows.map Grid.ofRows
private theorem box27034_11_gram204_right_eq : splitChild? row27034Orientation.signs box27034_11_gram204_run0 0 0 0 6 (94017899261326) true = box27034_11_gram204_right := by decide +kernel

private def box27034_11_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram204_left.bind (run row27034Orientation.signs 5 0xb06464b9b49664b0b460))).map Grid.toRows)
private def box27034_11_gram205_run0 : Option (Grid 12) := box27034_11_gram205_run0Rows.map Grid.ofRows
private theorem box27034_11_gram205_run0_eq : (box27034_11_gram204_left.bind (run row27034Orientation.signs 5 0xb06464b9b49664b0b460)) = box27034_11_gram205_run0 := by decide +kernel

private theorem box27034_11_gram205_run : box27034_11_gram204_left.bind (run row27034Orientation.signs 5 0xb06464b9b49664b0b460) = box27034_11_gram205_run0 :=
  box27034_11_gram205_run0_eq

def box27034_11_gram205 : Tree 12 := .close 5 0xb06464b9b49664b0b460
private theorem box27034_11_gram205_checked : box27034_11_gram205.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram204_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram205_run (by decide +kernel)

private def box27034_11_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram204_right.bind (run row27034Orientation.signs 20 0xb094b964906364b0b460634064b990b6b496936463b0b460b940b340634064b990b663b4b964b460))).map Grid.toRows)
private def box27034_11_gram206_run0 : Option (Grid 12) := box27034_11_gram206_run0Rows.map Grid.ofRows
private theorem box27034_11_gram206_run0_eq : (box27034_11_gram204_right.bind (run row27034Orientation.signs 20 0xb094b964906364b0b460634064b990b6b496936463b0b460b940b340634064b990b663b4b964b460)) = box27034_11_gram206_run0 := by decide +kernel

private theorem box27034_11_gram206_run : box27034_11_gram204_right.bind (run row27034Orientation.signs 20 0xb094b964906364b0b460634064b990b6b496936463b0b460b940b340634064b990b663b4b964b460) = box27034_11_gram206_run0 :=
  box27034_11_gram206_run0_eq

def box27034_11_gram206 : Tree 12 := .close 20 0xb094b964906364b0b460634064b990b6b496936463b0b460b940b340634064b990b663b4b964b460
private theorem box27034_11_gram206_checked : box27034_11_gram206.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram204_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram206_run (by decide +kernel)

def box27034_11_gram204 : Tree 12 := .split 1 0xb410 0 6 (94017899261326) box27034_11_gram205 box27034_11_gram206
private theorem box27034_11_gram204_checked : box27034_11_gram204.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram203_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram204_run box27034_11_gram204_left_eq box27034_11_gram204_right_eq box27034_11_gram205_checked box27034_11_gram206_checked

private def box27034_11_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram203_right.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_11_gram207_run0 : Option (Grid 12) := box27034_11_gram207_run0Rows.map Grid.ofRows
private theorem box27034_11_gram207_run0_eq : (box27034_11_gram203_right.bind (run row27034Orientation.signs 1 0xb310)) = box27034_11_gram207_run0 := by decide +kernel

private theorem box27034_11_gram207_run : box27034_11_gram203_right.bind (run row27034Orientation.signs 1 0xb310) = box27034_11_gram207_run0 :=
  box27034_11_gram207_run0_eq

private def box27034_11_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram207_run0 0 0 0 6 (94017899261326) false).map Grid.toRows)
private def box27034_11_gram207_left : Option (Grid 12) := box27034_11_gram207_leftRows.map Grid.ofRows
private theorem box27034_11_gram207_left_eq : splitChild? row27034Orientation.signs box27034_11_gram207_run0 0 0 0 6 (94017899261326) false = box27034_11_gram207_left := by decide +kernel

private def box27034_11_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram207_run0 0 0 0 6 (94017899261326) true).map Grid.toRows)
private def box27034_11_gram207_right : Option (Grid 12) := box27034_11_gram207_rightRows.map Grid.ofRows
private theorem box27034_11_gram207_right_eq : splitChild? row27034Orientation.signs box27034_11_gram207_run0 0 0 0 6 (94017899261326) true = box27034_11_gram207_right := by decide +kernel

private def box27034_11_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram207_left.bind (run row27034Orientation.signs 1 0x61b0))).map Grid.toRows)
private def box27034_11_gram208_run0 : Option (Grid 12) := box27034_11_gram208_run0Rows.map Grid.ofRows
private theorem box27034_11_gram208_run0_eq : (box27034_11_gram207_left.bind (run row27034Orientation.signs 1 0x61b0)) = box27034_11_gram208_run0 := by decide +kernel

private theorem box27034_11_gram208_run : box27034_11_gram207_left.bind (run row27034Orientation.signs 1 0x61b0) = box27034_11_gram208_run0 :=
  box27034_11_gram208_run0_eq

private def box27034_11_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram208_run0 0 0 4 6 (-139699185165479) false).map Grid.toRows)
private def box27034_11_gram208_left : Option (Grid 12) := box27034_11_gram208_leftRows.map Grid.ofRows
private theorem box27034_11_gram208_left_eq : splitChild? row27034Orientation.signs box27034_11_gram208_run0 0 0 4 6 (-139699185165479) false = box27034_11_gram208_left := by decide +kernel

private def box27034_11_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram208_run0 0 0 4 6 (-139699185165479) true).map Grid.toRows)
private def box27034_11_gram208_right : Option (Grid 12) := box27034_11_gram208_rightRows.map Grid.ofRows
private theorem box27034_11_gram208_right_eq : splitChild? row27034Orientation.signs box27034_11_gram208_run0 0 0 4 6 (-139699185165479) true = box27034_11_gram208_right := by decide +kernel

private def box27034_11_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram208_left.bind (run row27034Orientation.signs 5 0xb064b4636340b4966394))).map Grid.toRows)
private def box27034_11_gram209_run0 : Option (Grid 12) := box27034_11_gram209_run0Rows.map Grid.ofRows
private theorem box27034_11_gram209_run0_eq : (box27034_11_gram208_left.bind (run row27034Orientation.signs 5 0xb064b4636340b4966394)) = box27034_11_gram209_run0 := by decide +kernel

private theorem box27034_11_gram209_run : box27034_11_gram208_left.bind (run row27034Orientation.signs 5 0xb064b4636340b4966394) = box27034_11_gram209_run0 :=
  box27034_11_gram209_run0_eq

def box27034_11_gram209 : Tree 12 := .close 5 0xb064b4636340b4966394
private theorem box27034_11_gram209_checked : box27034_11_gram209.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram208_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram209_run (by decide +kernel)

private def box27034_11_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram208_right.bind (run row27034Orientation.signs 6 0xb064b4636340631061436340))).map Grid.toRows)
private def box27034_11_gram210_run0 : Option (Grid 12) := box27034_11_gram210_run0Rows.map Grid.ofRows
private theorem box27034_11_gram210_run0_eq : (box27034_11_gram208_right.bind (run row27034Orientation.signs 6 0xb064b4636340631061436340)) = box27034_11_gram210_run0 := by decide +kernel

private theorem box27034_11_gram210_run : box27034_11_gram208_right.bind (run row27034Orientation.signs 6 0xb064b4636340631061436340) = box27034_11_gram210_run0 :=
  box27034_11_gram210_run0_eq

def box27034_11_gram210 : Tree 12 := .close 6 0xb064b4636340631061436340
private theorem box27034_11_gram210_checked : box27034_11_gram210.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram208_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram210_run (by decide +kernel)

def box27034_11_gram208 : Tree 12 := .split 1 0x61b0 4 6 (-139699185165479) box27034_11_gram209 box27034_11_gram210
private theorem box27034_11_gram208_checked : box27034_11_gram208.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram207_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram208_run box27034_11_gram208_left_eq box27034_11_gram208_right_eq box27034_11_gram209_checked box27034_11_gram210_checked

private def box27034_11_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram207_right.bind (run row27034Orientation.signs 3 0x631061406120))).map Grid.toRows)
private def box27034_11_gram211_run0 : Option (Grid 12) := box27034_11_gram211_run0Rows.map Grid.ofRows
private theorem box27034_11_gram211_run0_eq : (box27034_11_gram207_right.bind (run row27034Orientation.signs 3 0x631061406120)) = box27034_11_gram211_run0 := by decide +kernel

private theorem box27034_11_gram211_run : box27034_11_gram207_right.bind (run row27034Orientation.signs 3 0x631061406120) = box27034_11_gram211_run0 :=
  box27034_11_gram211_run0_eq

private def box27034_11_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram211_run0 0 0 4 6 (-139699185165479) false).map Grid.toRows)
private def box27034_11_gram211_left : Option (Grid 12) := box27034_11_gram211_leftRows.map Grid.ofRows
private theorem box27034_11_gram211_left_eq : splitChild? row27034Orientation.signs box27034_11_gram211_run0 0 0 4 6 (-139699185165479) false = box27034_11_gram211_left := by decide +kernel

private def box27034_11_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram211_run0 0 0 4 6 (-139699185165479) true).map Grid.toRows)
private def box27034_11_gram211_right : Option (Grid 12) := box27034_11_gram211_rightRows.map Grid.ofRows
private theorem box27034_11_gram211_right_eq : splitChild? row27034Orientation.signs box27034_11_gram211_run0 0 0 4 6 (-139699185165479) true = box27034_11_gram211_right := by decide +kernel

private def box27034_11_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram211_left.bind (run row27034Orientation.signs 11 0x9064904364b0b46090b6b9649364b4636340b4966394))).map Grid.toRows)
private def box27034_11_gram212_run0 : Option (Grid 12) := box27034_11_gram212_run0Rows.map Grid.ofRows
private theorem box27034_11_gram212_run0_eq : (box27034_11_gram211_left.bind (run row27034Orientation.signs 11 0x9064904364b0b46090b6b9649364b4636340b4966394)) = box27034_11_gram212_run0 := by decide +kernel

private theorem box27034_11_gram212_run : box27034_11_gram211_left.bind (run row27034Orientation.signs 11 0x9064904364b0b46090b6b9649364b4636340b4966394) = box27034_11_gram212_run0 :=
  box27034_11_gram212_run0_eq

def box27034_11_gram212 : Tree 12 := .close 11 0x9064904364b0b46090b6b9649364b4636340b4966394
private theorem box27034_11_gram212_checked : box27034_11_gram212.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram211_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram212_run (by decide +kernel)

private def box27034_11_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram211_right.bind (run row27034Orientation.signs 9 0x9064904364b0b46090b69364b064b4636340))).map Grid.toRows)
private def box27034_11_gram213_run0 : Option (Grid 12) := box27034_11_gram213_run0Rows.map Grid.ofRows
private theorem box27034_11_gram213_run0_eq : (box27034_11_gram211_right.bind (run row27034Orientation.signs 9 0x9064904364b0b46090b69364b064b4636340)) = box27034_11_gram213_run0 := by decide +kernel

private theorem box27034_11_gram213_run : box27034_11_gram211_right.bind (run row27034Orientation.signs 9 0x9064904364b0b46090b69364b064b4636340) = box27034_11_gram213_run0 :=
  box27034_11_gram213_run0_eq

def box27034_11_gram213 : Tree 12 := .close 9 0x9064904364b0b46090b69364b064b4636340
private theorem box27034_11_gram213_checked : box27034_11_gram213.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram211_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram213_run (by decide +kernel)

def box27034_11_gram211 : Tree 12 := .split 3 0x631061406120 4 6 (-139699185165479) box27034_11_gram212 box27034_11_gram213
private theorem box27034_11_gram211_checked : box27034_11_gram211.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram207_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram211_run box27034_11_gram211_left_eq box27034_11_gram211_right_eq box27034_11_gram212_checked box27034_11_gram213_checked

def box27034_11_gram207 : Tree 12 := .split 1 0xb310 0 6 (94017899261326) box27034_11_gram208 box27034_11_gram211
private theorem box27034_11_gram207_checked : box27034_11_gram207.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram203_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram207_run box27034_11_gram207_left_eq box27034_11_gram207_right_eq box27034_11_gram208_checked box27034_11_gram211_checked

def box27034_11_gram203 : Tree 12 := .split 0 0x0 0 11 (91259811462814) box27034_11_gram204 box27034_11_gram207
private theorem box27034_11_gram203_checked : box27034_11_gram203.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram187_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram203_run box27034_11_gram203_left_eq box27034_11_gram203_right_eq box27034_11_gram204_checked box27034_11_gram207_checked

def box27034_11_gram187 : Tree 12 := .split 0 0x0 4 6 (-162539828117555) box27034_11_gram188 box27034_11_gram203
private theorem box27034_11_gram187_checked : box27034_11_gram187.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram165_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram187_run box27034_11_gram187_left_eq box27034_11_gram187_right_eq box27034_11_gram188_checked box27034_11_gram203_checked

def box27034_11_gram165 : Tree 12 := .split 0 0x0 0 6 (71177256309250) box27034_11_gram166 box27034_11_gram187
private theorem box27034_11_gram165_checked : box27034_11_gram165.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram139_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram165_run box27034_11_gram165_left_eq box27034_11_gram165_right_eq box27034_11_gram166_checked box27034_11_gram187_checked

def box27034_11_gram139 : Tree 12 := .split 2 0xb4966394 0 11 (67867550951036) box27034_11_gram140 box27034_11_gram165
private theorem box27034_11_gram139_checked : box27034_11_gram139.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram138_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram139_run box27034_11_gram139_left_eq box27034_11_gram139_right_eq box27034_11_gram140_checked box27034_11_gram165_checked

private def box27034_11_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram138_right.bind (run row27034Orientation.signs 1 0x6140))).map Grid.toRows)
private def box27034_11_gram214_run0 : Option (Grid 12) := box27034_11_gram214_run0Rows.map Grid.ofRows
private theorem box27034_11_gram214_run0_eq : (box27034_11_gram138_right.bind (run row27034Orientation.signs 1 0x6140)) = box27034_11_gram214_run0 := by decide +kernel

private theorem box27034_11_gram214_run : box27034_11_gram138_right.bind (run row27034Orientation.signs 1 0x6140) = box27034_11_gram214_run0 :=
  box27034_11_gram214_run0_eq

private def box27034_11_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram214_run0 0 0 0 11 (67867550951036) false).map Grid.toRows)
private def box27034_11_gram214_left : Option (Grid 12) := box27034_11_gram214_leftRows.map Grid.ofRows
private theorem box27034_11_gram214_left_eq : splitChild? row27034Orientation.signs box27034_11_gram214_run0 0 0 0 11 (67867550951036) false = box27034_11_gram214_left := by decide +kernel

private def box27034_11_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram214_run0 0 0 0 11 (67867550951036) true).map Grid.toRows)
private def box27034_11_gram214_right : Option (Grid 12) := box27034_11_gram214_rightRows.map Grid.ofRows
private theorem box27034_11_gram214_right_eq : splitChild? row27034Orientation.signs box27034_11_gram214_run0 0 0 0 11 (67867550951036) true = box27034_11_gram214_right := by decide +kernel

private def box27034_11_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram214_left.bind (run row27034Orientation.signs 3 0xb430b410b310))).map Grid.toRows)
private def box27034_11_gram215_run0 : Option (Grid 12) := box27034_11_gram215_run0Rows.map Grid.ofRows
private theorem box27034_11_gram215_run0_eq : (box27034_11_gram214_left.bind (run row27034Orientation.signs 3 0xb430b410b310)) = box27034_11_gram215_run0 := by decide +kernel

private theorem box27034_11_gram215_run : box27034_11_gram214_left.bind (run row27034Orientation.signs 3 0xb430b410b310) = box27034_11_gram215_run0 :=
  box27034_11_gram215_run0_eq

private def box27034_11_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram215_run0 0 0 4 6 (-71177256309251) false).map Grid.toRows)
private def box27034_11_gram215_left : Option (Grid 12) := box27034_11_gram215_leftRows.map Grid.ofRows
private theorem box27034_11_gram215_left_eq : splitChild? row27034Orientation.signs box27034_11_gram215_run0 0 0 4 6 (-71177256309251) false = box27034_11_gram215_left := by decide +kernel

private def box27034_11_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram215_run0 0 0 4 6 (-71177256309251) true).map Grid.toRows)
private def box27034_11_gram215_right : Option (Grid 12) := box27034_11_gram215_rightRows.map Grid.ofRows
private theorem box27034_11_gram215_right_eq : splitChild? row27034Orientation.signs box27034_11_gram215_run0 0 0 4 6 (-71177256309251) true = box27034_11_gram215_right := by decide +kernel

private def box27034_11_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram215_left.bind (run row27034Orientation.signs 1 0xb496))).map Grid.toRows)
private def box27034_11_gram216_run0 : Option (Grid 12) := box27034_11_gram216_run0Rows.map Grid.ofRows
private theorem box27034_11_gram216_run0_eq : (box27034_11_gram215_left.bind (run row27034Orientation.signs 1 0xb496)) = box27034_11_gram216_run0 := by decide +kernel

private theorem box27034_11_gram216_run : box27034_11_gram215_left.bind (run row27034Orientation.signs 1 0xb496) = box27034_11_gram216_run0 :=
  box27034_11_gram216_run0_eq

private def box27034_11_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram216_run0 0 0 0 6 (71177256309250) false).map Grid.toRows)
private def box27034_11_gram216_left : Option (Grid 12) := box27034_11_gram216_leftRows.map Grid.ofRows
private theorem box27034_11_gram216_left_eq : splitChild? row27034Orientation.signs box27034_11_gram216_run0 0 0 0 6 (71177256309250) false = box27034_11_gram216_left := by decide +kernel

private def box27034_11_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram216_run0 0 0 0 6 (71177256309250) true).map Grid.toRows)
private def box27034_11_gram216_right : Option (Grid 12) := box27034_11_gram216_rightRows.map Grid.ofRows
private theorem box27034_11_gram216_right_eq : splitChild? row27034Orientation.signs box27034_11_gram216_run0 0 0 0 6 (71177256309250) true = box27034_11_gram216_right := by decide +kernel

private def box27034_11_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram216_left.bind (run row27034Orientation.signs 6 0x40b5504154b050b1b140b460))).map Grid.toRows)
private def box27034_11_gram217_run0 : Option (Grid 12) := box27034_11_gram217_run0Rows.map Grid.ofRows
private theorem box27034_11_gram217_run0_eq : (box27034_11_gram216_left.bind (run row27034Orientation.signs 6 0x40b5504154b050b1b140b460)) = box27034_11_gram217_run0 := by decide +kernel

private theorem box27034_11_gram217_run : box27034_11_gram216_left.bind (run row27034Orientation.signs 6 0x40b5504154b050b1b140b460) = box27034_11_gram217_run0 :=
  box27034_11_gram217_run0_eq

def box27034_11_gram217 : Tree 12 := .close 6 0x40b5504154b050b1b140b460
private theorem box27034_11_gram217_checked : box27034_11_gram217.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram216_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram217_run (by decide +kernel)

private def box27034_11_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram216_right.bind (run row27034Orientation.signs 1 0x6340))).map Grid.toRows)
private def box27034_11_gram218_run0 : Option (Grid 12) := box27034_11_gram218_run0Rows.map Grid.ofRows
private theorem box27034_11_gram218_run0_eq : (box27034_11_gram216_right.bind (run row27034Orientation.signs 1 0x6340)) = box27034_11_gram218_run0 := by decide +kernel

private theorem box27034_11_gram218_run : box27034_11_gram216_right.bind (run row27034Orientation.signs 1 0x6340) = box27034_11_gram218_run0 :=
  box27034_11_gram218_run0_eq

private def box27034_11_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram218_run0 0 0 0 11 (44475290439257) false).map Grid.toRows)
private def box27034_11_gram218_left : Option (Grid 12) := box27034_11_gram218_leftRows.map Grid.ofRows
private theorem box27034_11_gram218_left_eq : splitChild? row27034Orientation.signs box27034_11_gram218_run0 0 0 0 11 (44475290439257) false = box27034_11_gram218_left := by decide +kernel

private def box27034_11_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram218_run0 0 0 0 11 (44475290439257) true).map Grid.toRows)
private def box27034_11_gram218_right : Option (Grid 12) := box27034_11_gram218_rightRows.map Grid.ofRows
private theorem box27034_11_gram218_right_eq : splitChild? row27034Orientation.signs box27034_11_gram218_run0 0 0 0 11 (44475290439257) true = box27034_11_gram218_right := by decide +kernel

private def box27034_11_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram218_left.bind (run row27034Orientation.signs 20 0x64b0b4506420429692b3504154b042b0b4505410936450b132b0b340b14063b4b964b460b260b130))).map Grid.toRows)
private def box27034_11_gram219_run0 : Option (Grid 12) := box27034_11_gram219_run0Rows.map Grid.ofRows
private theorem box27034_11_gram219_run0_eq : (box27034_11_gram218_left.bind (run row27034Orientation.signs 20 0x64b0b4506420429692b3504154b042b0b4505410936450b132b0b340b14063b4b964b460b260b130)) = box27034_11_gram219_run0 := by decide +kernel

private theorem box27034_11_gram219_run : box27034_11_gram218_left.bind (run row27034Orientation.signs 20 0x64b0b4506420429692b3504154b042b0b4505410936450b132b0b340b14063b4b964b460b260b130) = box27034_11_gram219_run0 :=
  box27034_11_gram219_run0_eq

def box27034_11_gram219 : Tree 12 := .close 20 0x64b0b4506420429692b3504154b042b0b4505410936450b132b0b340b14063b4b964b460b260b130
private theorem box27034_11_gram219_checked : box27034_11_gram219.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram218_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram219_run (by decide +kernel)

private def box27034_11_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram218_right.bind (run row27034Orientation.signs 15 0x429692b342b0b450936450b350b132b0b340b14063b4b964b460b260b410))).map Grid.toRows)
private def box27034_11_gram220_run0 : Option (Grid 12) := box27034_11_gram220_run0Rows.map Grid.ofRows
private theorem box27034_11_gram220_run0_eq : (box27034_11_gram218_right.bind (run row27034Orientation.signs 15 0x429692b342b0b450936450b350b132b0b340b14063b4b964b460b260b410)) = box27034_11_gram220_run0 := by decide +kernel

private theorem box27034_11_gram220_run : box27034_11_gram218_right.bind (run row27034Orientation.signs 15 0x429692b342b0b450936450b350b132b0b340b14063b4b964b460b260b410) = box27034_11_gram220_run0 :=
  box27034_11_gram220_run0_eq

def box27034_11_gram220 : Tree 12 := .close 15 0x429692b342b0b450936450b350b132b0b340b14063b4b964b460b260b410
private theorem box27034_11_gram220_checked : box27034_11_gram220.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram218_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram220_run (by decide +kernel)

def box27034_11_gram218 : Tree 12 := .split 1 0x6340 0 11 (44475290439257) box27034_11_gram219 box27034_11_gram220
private theorem box27034_11_gram218_checked : box27034_11_gram218.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram216_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram218_run box27034_11_gram218_left_eq box27034_11_gram218_right_eq box27034_11_gram219_checked box27034_11_gram220_checked

def box27034_11_gram216 : Tree 12 := .split 1 0xb496 0 6 (71177256309250) box27034_11_gram217 box27034_11_gram218
private theorem box27034_11_gram216_checked : box27034_11_gram216.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram215_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram216_run box27034_11_gram216_left_eq box27034_11_gram216_right_eq box27034_11_gram217_checked box27034_11_gram218_checked

private def box27034_11_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram215_right.bind (run row27034Orientation.signs 2 0x61436340))).map Grid.toRows)
private def box27034_11_gram221_run0 : Option (Grid 12) := box27034_11_gram221_run0Rows.map Grid.ofRows
private theorem box27034_11_gram221_run0_eq : (box27034_11_gram215_right.bind (run row27034Orientation.signs 2 0x61436340)) = box27034_11_gram221_run0 := by decide +kernel

private theorem box27034_11_gram221_run : box27034_11_gram215_right.bind (run row27034Orientation.signs 2 0x61436340) = box27034_11_gram221_run0 :=
  box27034_11_gram221_run0_eq

private def box27034_11_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram221_run0 0 0 0 6 (71177256309250) false).map Grid.toRows)
private def box27034_11_gram221_left : Option (Grid 12) := box27034_11_gram221_leftRows.map Grid.ofRows
private theorem box27034_11_gram221_left_eq : splitChild? row27034Orientation.signs box27034_11_gram221_run0 0 0 0 6 (71177256309250) false = box27034_11_gram221_left := by decide +kernel

private def box27034_11_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram221_run0 0 0 0 6 (71177256309250) true).map Grid.toRows)
private def box27034_11_gram221_right : Option (Grid 12) := box27034_11_gram221_rightRows.map Grid.ofRows
private theorem box27034_11_gram221_right_eq : splitChild? row27034Orientation.signs box27034_11_gram221_run0 0 0 0 6 (71177256309250) true = box27034_11_gram221_right := by decide +kernel

private def box27034_11_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram221_left.bind (run row27034Orientation.signs 6 0x64b0b430b064b46363406310))).map Grid.toRows)
private def box27034_11_gram222_run0 : Option (Grid 12) := box27034_11_gram222_run0Rows.map Grid.ofRows
private theorem box27034_11_gram222_run0_eq : (box27034_11_gram221_left.bind (run row27034Orientation.signs 6 0x64b0b430b064b46363406310)) = box27034_11_gram222_run0 := by decide +kernel

private theorem box27034_11_gram222_run : box27034_11_gram221_left.bind (run row27034Orientation.signs 6 0x64b0b430b064b46363406310) = box27034_11_gram222_run0 :=
  box27034_11_gram222_run0_eq

def box27034_11_gram222 : Tree 12 := .close 6 0x64b0b430b064b46363406310
private theorem box27034_11_gram222_checked : box27034_11_gram222.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram221_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram222_run (by decide +kernel)

private def box27034_11_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram221_right.bind (run row27034Orientation.signs 15 0x3051504154b053b0b34050b4b04350b1b460b1606140b463614363406310))).map Grid.toRows)
private def box27034_11_gram223_run0 : Option (Grid 12) := box27034_11_gram223_run0Rows.map Grid.ofRows
private theorem box27034_11_gram223_run0_eq : (box27034_11_gram221_right.bind (run row27034Orientation.signs 15 0x3051504154b053b0b34050b4b04350b1b460b1606140b463614363406310)) = box27034_11_gram223_run0 := by decide +kernel

private theorem box27034_11_gram223_run : box27034_11_gram221_right.bind (run row27034Orientation.signs 15 0x3051504154b053b0b34050b4b04350b1b460b1606140b463614363406310) = box27034_11_gram223_run0 :=
  box27034_11_gram223_run0_eq

def box27034_11_gram223 : Tree 12 := .close 15 0x3051504154b053b0b34050b4b04350b1b460b1606140b463614363406310
private theorem box27034_11_gram223_checked : box27034_11_gram223.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram221_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram223_run (by decide +kernel)

def box27034_11_gram221 : Tree 12 := .split 2 0x61436340 0 6 (71177256309250) box27034_11_gram222 box27034_11_gram223
private theorem box27034_11_gram221_checked : box27034_11_gram221.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram215_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram221_run box27034_11_gram221_left_eq box27034_11_gram221_right_eq box27034_11_gram222_checked box27034_11_gram223_checked

def box27034_11_gram215 : Tree 12 := .split 3 0xb430b410b310 4 6 (-71177256309251) box27034_11_gram216 box27034_11_gram221
private theorem box27034_11_gram215_checked : box27034_11_gram215.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram214_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram215_run box27034_11_gram215_left_eq box27034_11_gram215_right_eq box27034_11_gram216_checked box27034_11_gram221_checked

private def box27034_11_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram214_right.bind (run row27034Orientation.signs 2 0xb430b310))).map Grid.toRows)
private def box27034_11_gram224_run0 : Option (Grid 12) := box27034_11_gram224_run0Rows.map Grid.ofRows
private theorem box27034_11_gram224_run0_eq : (box27034_11_gram214_right.bind (run row27034Orientation.signs 2 0xb430b310)) = box27034_11_gram224_run0 := by decide +kernel

private theorem box27034_11_gram224_run : box27034_11_gram214_right.bind (run row27034Orientation.signs 2 0xb430b310) = box27034_11_gram224_run0 :=
  box27034_11_gram224_run0_eq

private def box27034_11_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram224_run0 0 0 4 6 (-71177256309251) false).map Grid.toRows)
private def box27034_11_gram224_left : Option (Grid 12) := box27034_11_gram224_leftRows.map Grid.ofRows
private theorem box27034_11_gram224_left_eq : splitChild? row27034Orientation.signs box27034_11_gram224_run0 0 0 4 6 (-71177256309251) false = box27034_11_gram224_left := by decide +kernel

private def box27034_11_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram224_run0 0 0 4 6 (-71177256309251) true).map Grid.toRows)
private def box27034_11_gram224_right : Option (Grid 12) := box27034_11_gram224_rightRows.map Grid.ofRows
private theorem box27034_11_gram224_right_eq : splitChild? row27034Orientation.signs box27034_11_gram224_run0 0 0 4 6 (-71177256309251) true = box27034_11_gram224_right := by decide +kernel

private theorem box27034_11_gram225_run : box27034_11_gram224_left.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram224_left :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram224_left

private def box27034_11_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram224_left 0 0 0 6 (71177256309250) false).map Grid.toRows)
private def box27034_11_gram225_left : Option (Grid 12) := box27034_11_gram225_leftRows.map Grid.ofRows
private theorem box27034_11_gram225_left_eq : splitChild? row27034Orientation.signs box27034_11_gram224_left 0 0 0 6 (71177256309250) false = box27034_11_gram225_left := by decide +kernel

private def box27034_11_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram224_left 0 0 0 6 (71177256309250) true).map Grid.toRows)
private def box27034_11_gram225_right : Option (Grid 12) := box27034_11_gram225_rightRows.map Grid.ofRows
private theorem box27034_11_gram225_right_eq : splitChild? row27034Orientation.signs box27034_11_gram224_left 0 0 0 6 (71177256309250) true = box27034_11_gram225_right := by decide +kernel

private def box27034_11_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram225_left.bind (run row27034Orientation.signs 10 0xb06464b0b460b463634063106143634061406320))).map Grid.toRows)
private def box27034_11_gram226_run0 : Option (Grid 12) := box27034_11_gram226_run0Rows.map Grid.ofRows
private theorem box27034_11_gram226_run0_eq : (box27034_11_gram225_left.bind (run row27034Orientation.signs 10 0xb06464b0b460b463634063106143634061406320)) = box27034_11_gram226_run0 := by decide +kernel

private theorem box27034_11_gram226_run : box27034_11_gram225_left.bind (run row27034Orientation.signs 10 0xb06464b0b460b463634063106143634061406320) = box27034_11_gram226_run0 :=
  box27034_11_gram226_run0_eq

def box27034_11_gram226 : Tree 12 := .close 10 0xb06464b0b460b463634063106143634061406320
private theorem box27034_11_gram226_checked : box27034_11_gram226.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram225_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram226_run (by decide +kernel)

private theorem box27034_11_gram227_run : box27034_11_gram225_right.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram225_right :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram225_right

private def box27034_11_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram225_right 0 0 0 11 (91259811462814) false).map Grid.toRows)
private def box27034_11_gram227_left : Option (Grid 12) := box27034_11_gram227_leftRows.map Grid.ofRows
private theorem box27034_11_gram227_left_eq : splitChild? row27034Orientation.signs box27034_11_gram225_right 0 0 0 11 (91259811462814) false = box27034_11_gram227_left := by decide +kernel

private def box27034_11_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram225_right 0 0 0 11 (91259811462814) true).map Grid.toRows)
private def box27034_11_gram227_right : Option (Grid 12) := box27034_11_gram227_rightRows.map Grid.ofRows
private theorem box27034_11_gram227_right_eq : splitChild? row27034Orientation.signs box27034_11_gram225_right 0 0 0 11 (91259811462814) true = box27034_11_gram227_right := by decide +kernel

private def box27034_11_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram227_left.bind (run row27034Orientation.signs 3 0xb430b130b410))).map Grid.toRows)
private def box27034_11_gram228_run0 : Option (Grid 12) := box27034_11_gram228_run0Rows.map Grid.ofRows
private theorem box27034_11_gram228_run0_eq : (box27034_11_gram227_left.bind (run row27034Orientation.signs 3 0xb430b130b410)) = box27034_11_gram228_run0 := by decide +kernel

private theorem box27034_11_gram228_run : box27034_11_gram227_left.bind (run row27034Orientation.signs 3 0xb430b130b410) = box27034_11_gram228_run0 :=
  box27034_11_gram228_run0_eq

private def box27034_11_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram228_run0 0 0 0 6 (94017899261326) false).map Grid.toRows)
private def box27034_11_gram228_left : Option (Grid 12) := box27034_11_gram228_leftRows.map Grid.ofRows
private theorem box27034_11_gram228_left_eq : splitChild? row27034Orientation.signs box27034_11_gram228_run0 0 0 0 6 (94017899261326) false = box27034_11_gram228_left := by decide +kernel

private def box27034_11_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram228_run0 0 0 0 6 (94017899261326) true).map Grid.toRows)
private def box27034_11_gram228_right : Option (Grid 12) := box27034_11_gram228_rightRows.map Grid.ofRows
private theorem box27034_11_gram228_right_eq : splitChild? row27034Orientation.signs box27034_11_gram228_run0 0 0 0 6 (94017899261326) true = box27034_11_gram228_right := by decide +kernel

private def box27034_11_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram228_left.bind (run row27034Orientation.signs 2 0xb064b460))).map Grid.toRows)
private def box27034_11_gram229_run0 : Option (Grid 12) := box27034_11_gram229_run0Rows.map Grid.ofRows
private theorem box27034_11_gram229_run0_eq : (box27034_11_gram228_left.bind (run row27034Orientation.signs 2 0xb064b460)) = box27034_11_gram229_run0 := by decide +kernel

private theorem box27034_11_gram229_run : box27034_11_gram228_left.bind (run row27034Orientation.signs 2 0xb064b460) = box27034_11_gram229_run0 :=
  box27034_11_gram229_run0_eq

def box27034_11_gram229 : Tree 12 := .close 2 0xb064b460
private theorem box27034_11_gram229_checked : box27034_11_gram229.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram228_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram229_run (by decide +kernel)

private def box27034_11_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram228_right.bind (run row27034Orientation.signs 22 0x92b4b964b264926492b3b963b34164b042b0b460b16061409364b463614363406310321061b021b0b2606120))).map Grid.toRows)
private def box27034_11_gram230_run0 : Option (Grid 12) := box27034_11_gram230_run0Rows.map Grid.ofRows
private theorem box27034_11_gram230_run0_eq : (box27034_11_gram228_right.bind (run row27034Orientation.signs 22 0x92b4b964b264926492b3b963b34164b042b0b460b16061409364b463614363406310321061b021b0b2606120)) = box27034_11_gram230_run0 := by decide +kernel

private theorem box27034_11_gram230_run : box27034_11_gram228_right.bind (run row27034Orientation.signs 22 0x92b4b964b264926492b3b963b34164b042b0b460b16061409364b463614363406310321061b021b0b2606120) = box27034_11_gram230_run0 :=
  box27034_11_gram230_run0_eq

def box27034_11_gram230 : Tree 12 := .close 22 0x92b4b964b264926492b3b963b34164b042b0b460b16061409364b463614363406310321061b021b0b2606120
private theorem box27034_11_gram230_checked : box27034_11_gram230.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram228_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram230_run (by decide +kernel)

def box27034_11_gram228 : Tree 12 := .split 3 0xb430b130b410 0 6 (94017899261326) box27034_11_gram229 box27034_11_gram230
private theorem box27034_11_gram228_checked : box27034_11_gram228.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram227_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram228_run box27034_11_gram228_left_eq box27034_11_gram228_right_eq box27034_11_gram229_checked box27034_11_gram230_checked

private def box27034_11_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram227_right.bind (run row27034Orientation.signs 4 0x64b0b460b430b410))).map Grid.toRows)
private def box27034_11_gram231_run0 : Option (Grid 12) := box27034_11_gram231_run0Rows.map Grid.ofRows
private theorem box27034_11_gram231_run0_eq : (box27034_11_gram227_right.bind (run row27034Orientation.signs 4 0x64b0b460b430b410)) = box27034_11_gram231_run0 := by decide +kernel

private theorem box27034_11_gram231_run : box27034_11_gram227_right.bind (run row27034Orientation.signs 4 0x64b0b460b430b410) = box27034_11_gram231_run0 :=
  box27034_11_gram231_run0_eq

def box27034_11_gram231 : Tree 12 := .close 4 0x64b0b460b430b410
private theorem box27034_11_gram231_checked : box27034_11_gram231.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram227_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram231_run (by decide +kernel)

def box27034_11_gram227 : Tree 12 := .split 0 0x0 0 11 (91259811462814) box27034_11_gram228 box27034_11_gram231
private theorem box27034_11_gram227_checked : box27034_11_gram227.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram225_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram227_run box27034_11_gram227_left_eq box27034_11_gram227_right_eq box27034_11_gram228_checked box27034_11_gram231_checked

def box27034_11_gram225 : Tree 12 := .split 0 0x0 0 6 (71177256309250) box27034_11_gram226 box27034_11_gram227
private theorem box27034_11_gram225_checked : box27034_11_gram225.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram224_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram225_run box27034_11_gram225_left_eq box27034_11_gram225_right_eq box27034_11_gram226_checked box27034_11_gram227_checked

private def box27034_11_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram224_right.bind (run row27034Orientation.signs 4 0x6143631061436340))).map Grid.toRows)
private def box27034_11_gram232_run0 : Option (Grid 12) := box27034_11_gram232_run0Rows.map Grid.ofRows
private theorem box27034_11_gram232_run0_eq : (box27034_11_gram224_right.bind (run row27034Orientation.signs 4 0x6143631061436340)) = box27034_11_gram232_run0 := by decide +kernel

private theorem box27034_11_gram232_run : box27034_11_gram224_right.bind (run row27034Orientation.signs 4 0x6143631061436340) = box27034_11_gram232_run0 :=
  box27034_11_gram232_run0_eq

private def box27034_11_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram232_run0 0 0 0 6 (71177256309250) false).map Grid.toRows)
private def box27034_11_gram232_left : Option (Grid 12) := box27034_11_gram232_leftRows.map Grid.ofRows
private theorem box27034_11_gram232_left_eq : splitChild? row27034Orientation.signs box27034_11_gram232_run0 0 0 0 6 (71177256309250) false = box27034_11_gram232_left := by decide +kernel

private def box27034_11_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram232_run0 0 0 0 6 (71177256309250) true).map Grid.toRows)
private def box27034_11_gram232_right : Option (Grid 12) := box27034_11_gram232_rightRows.map Grid.ofRows
private theorem box27034_11_gram232_right_eq : splitChild? row27034Orientation.signs box27034_11_gram232_run0 0 0 0 6 (71177256309250) true = box27034_11_gram232_right := by decide +kernel

private def box27034_11_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram232_left.bind (run row27034Orientation.signs 4 0x41b0b460b1606140))).map Grid.toRows)
private def box27034_11_gram233_run0 : Option (Grid 12) := box27034_11_gram233_run0Rows.map Grid.ofRows
private theorem box27034_11_gram233_run0_eq : (box27034_11_gram232_left.bind (run row27034Orientation.signs 4 0x41b0b460b1606140)) = box27034_11_gram233_run0 := by decide +kernel

private theorem box27034_11_gram233_run : box27034_11_gram232_left.bind (run row27034Orientation.signs 4 0x41b0b460b1606140) = box27034_11_gram233_run0 :=
  box27034_11_gram233_run0_eq

def box27034_11_gram233 : Tree 12 := .close 4 0x41b0b460b1606140
private theorem box27034_11_gram233_checked : box27034_11_gram233.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram232_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram233_run (by decide +kernel)

private def box27034_11_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram232_right.bind (run row27034Orientation.signs 4 0xb463b46063406310))).map Grid.toRows)
private def box27034_11_gram234_run0 : Option (Grid 12) := box27034_11_gram234_run0Rows.map Grid.ofRows
private theorem box27034_11_gram234_run0_eq : (box27034_11_gram232_right.bind (run row27034Orientation.signs 4 0xb463b46063406310)) = box27034_11_gram234_run0 := by decide +kernel

private theorem box27034_11_gram234_run : box27034_11_gram232_right.bind (run row27034Orientation.signs 4 0xb463b46063406310) = box27034_11_gram234_run0 :=
  box27034_11_gram234_run0_eq

def box27034_11_gram234 : Tree 12 := .close 4 0xb463b46063406310
private theorem box27034_11_gram234_checked : box27034_11_gram234.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram232_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram234_run (by decide +kernel)

def box27034_11_gram232 : Tree 12 := .split 4 0x6143631061436340 0 6 (71177256309250) box27034_11_gram233 box27034_11_gram234
private theorem box27034_11_gram232_checked : box27034_11_gram232.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram224_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram232_run box27034_11_gram232_left_eq box27034_11_gram232_right_eq box27034_11_gram233_checked box27034_11_gram234_checked

def box27034_11_gram224 : Tree 12 := .split 2 0xb430b310 4 6 (-71177256309251) box27034_11_gram225 box27034_11_gram232
private theorem box27034_11_gram224_checked : box27034_11_gram224.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram214_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram224_run box27034_11_gram224_left_eq box27034_11_gram224_right_eq box27034_11_gram225_checked box27034_11_gram232_checked

def box27034_11_gram214 : Tree 12 := .split 1 0x6140 0 11 (67867550951036) box27034_11_gram215 box27034_11_gram224
private theorem box27034_11_gram214_checked : box27034_11_gram214.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram138_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram214_run box27034_11_gram214_left_eq box27034_11_gram214_right_eq box27034_11_gram215_checked box27034_11_gram224_checked

def box27034_11_gram138 : Tree 12 := .split 2 0x90626320 4 6 (-116858542213403) box27034_11_gram139 box27034_11_gram214
theorem box27034_11_gram138_checked : box27034_11_gram138.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram137_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram138_run box27034_11_gram138_left_eq box27034_11_gram138_right_eq box27034_11_gram139_checked box27034_11_gram214_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
