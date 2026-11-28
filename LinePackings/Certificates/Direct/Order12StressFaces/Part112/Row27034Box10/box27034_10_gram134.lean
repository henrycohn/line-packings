module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box10.Bounds

/-! # Gram checks for row 27034 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27034_10_gram134_run : box27034_10_gram133_left.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram133_left :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram133_left

private def box27034_10_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram133_left 0 0 4 6 (-116128698489512) false).map Grid.toRows)
private def box27034_10_gram134_left : Option (Grid 12) := box27034_10_gram134_leftRows.map Grid.ofRows
private theorem box27034_10_gram134_left_eq : splitChild? row27034Orientation.signs box27034_10_gram133_left 0 0 4 6 (-116128698489512) false = box27034_10_gram134_left := by decide +kernel

private def box27034_10_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram133_left 0 0 4 6 (-116128698489512) true).map Grid.toRows)
private def box27034_10_gram134_right : Option (Grid 12) := box27034_10_gram134_rightRows.map Grid.ofRows
private theorem box27034_10_gram134_right_eq : splitChild? row27034Orientation.signs box27034_10_gram133_left 0 0 4 6 (-116128698489512) true = box27034_10_gram134_right := by decide +kernel

private def box27034_10_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram134_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_10_gram135_run0 : Option (Grid 12) := box27034_10_gram135_run0Rows.map Grid.ofRows
private theorem box27034_10_gram135_run0_eq : (box27034_10_gram134_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_10_gram135_run0 := by decide +kernel

private theorem box27034_10_gram135_run : box27034_10_gram134_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_10_gram135_run0 :=
  box27034_10_gram135_run0_eq

private def box27034_10_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram135_run0 0 0 0 11 (67181168561775) false).map Grid.toRows)
private def box27034_10_gram135_left : Option (Grid 12) := box27034_10_gram135_leftRows.map Grid.ofRows
private theorem box27034_10_gram135_left_eq : splitChild? row27034Orientation.signs box27034_10_gram135_run0 0 0 0 11 (67181168561775) false = box27034_10_gram135_left := by decide +kernel

private def box27034_10_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram135_run0 0 0 0 11 (67181168561775) true).map Grid.toRows)
private def box27034_10_gram135_right : Option (Grid 12) := box27034_10_gram135_rightRows.map Grid.ofRows
private theorem box27034_10_gram135_right_eq : splitChild? row27034Orientation.signs box27034_10_gram135_run0 0 0 0 11 (67181168561775) true = box27034_10_gram135_right := by decide +kernel

private def box27034_10_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram135_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_10_gram136_run0 : Option (Grid 12) := box27034_10_gram136_run0Rows.map Grid.ofRows
private theorem box27034_10_gram136_run0_eq : (box27034_10_gram135_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_10_gram136_run0 := by decide +kernel

private theorem box27034_10_gram136_run : box27034_10_gram135_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_10_gram136_run0 :=
  box27034_10_gram136_run0_eq

private def box27034_10_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram136_run0 0 0 0 6 (70267208676881) false).map Grid.toRows)
private def box27034_10_gram136_left : Option (Grid 12) := box27034_10_gram136_leftRows.map Grid.ofRows
private theorem box27034_10_gram136_left_eq : splitChild? row27034Orientation.signs box27034_10_gram136_run0 0 0 0 6 (70267208676881) false = box27034_10_gram136_left := by decide +kernel

private def box27034_10_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram136_run0 0 0 0 6 (70267208676881) true).map Grid.toRows)
private def box27034_10_gram136_right : Option (Grid 12) := box27034_10_gram136_rightRows.map Grid.ofRows
private theorem box27034_10_gram136_right_eq : splitChild? row27034Orientation.signs box27034_10_gram136_run0 0 0 0 6 (70267208676881) true = box27034_10_gram136_right := by decide +kernel

private def box27034_10_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram136_left.bind (run row27034Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box27034_10_gram137_run0 : Option (Grid 12) := box27034_10_gram137_run0Rows.map Grid.ofRows
private theorem box27034_10_gram137_run0_eq : (box27034_10_gram136_left.bind (run row27034Orientation.signs 1 0x90b6)) = box27034_10_gram137_run0 := by decide +kernel

private theorem box27034_10_gram137_run : box27034_10_gram136_left.bind (run row27034Orientation.signs 1 0x90b6) = box27034_10_gram137_run0 :=
  box27034_10_gram137_run0_eq

private def box27034_10_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram137_run0 0 0 4 6 (-161990188302143) false).map Grid.toRows)
private def box27034_10_gram137_left : Option (Grid 12) := box27034_10_gram137_leftRows.map Grid.ofRows
private theorem box27034_10_gram137_left_eq : splitChild? row27034Orientation.signs box27034_10_gram137_run0 0 0 4 6 (-161990188302143) false = box27034_10_gram137_left := by decide +kernel

private def box27034_10_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram137_run0 0 0 4 6 (-161990188302143) true).map Grid.toRows)
private def box27034_10_gram137_right : Option (Grid 12) := box27034_10_gram137_rightRows.map Grid.ofRows
private theorem box27034_10_gram137_right_eq : splitChild? row27034Orientation.signs box27034_10_gram137_run0 0 0 4 6 (-161990188302143) true = box27034_10_gram137_right := by decide +kernel

private def box27034_10_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram137_left.bind (run row27034Orientation.signs 4 0xb496b940b496b460))).map Grid.toRows)
private def box27034_10_gram138_run0 : Option (Grid 12) := box27034_10_gram138_run0Rows.map Grid.ofRows
private theorem box27034_10_gram138_run0_eq : (box27034_10_gram137_left.bind (run row27034Orientation.signs 4 0xb496b940b496b460)) = box27034_10_gram138_run0 := by decide +kernel

private theorem box27034_10_gram138_run : box27034_10_gram137_left.bind (run row27034Orientation.signs 4 0xb496b940b496b460) = box27034_10_gram138_run0 :=
  box27034_10_gram138_run0_eq

def box27034_10_gram138 : Tree 12 := .close 4 0xb496b940b496b460
private theorem box27034_10_gram138_checked : box27034_10_gram138.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram137_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram138_run (by decide +kernel)

private def box27034_10_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram137_right.bind (run row27034Orientation.signs 10 0xb094b964b064906464b0b46064b9b49664b0b460))).map Grid.toRows)
private def box27034_10_gram139_run0 : Option (Grid 12) := box27034_10_gram139_run0Rows.map Grid.ofRows
private theorem box27034_10_gram139_run0_eq : (box27034_10_gram137_right.bind (run row27034Orientation.signs 10 0xb094b964b064906464b0b46064b9b49664b0b460)) = box27034_10_gram139_run0 := by decide +kernel

private theorem box27034_10_gram139_run : box27034_10_gram137_right.bind (run row27034Orientation.signs 10 0xb094b964b064906464b0b46064b9b49664b0b460) = box27034_10_gram139_run0 :=
  box27034_10_gram139_run0_eq

def box27034_10_gram139 : Tree 12 := .close 10 0xb094b964b064906464b0b46064b9b49664b0b460
private theorem box27034_10_gram139_checked : box27034_10_gram139.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram137_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram139_run (by decide +kernel)

def box27034_10_gram137 : Tree 12 := .split 1 0x90b6 4 6 (-161990188302143) box27034_10_gram138 box27034_10_gram139
private theorem box27034_10_gram137_checked : box27034_10_gram137.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram136_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram137_run box27034_10_gram137_left_eq box27034_10_gram137_right_eq box27034_10_gram138_checked box27034_10_gram139_checked

private theorem box27034_10_gram140_run : box27034_10_gram136_right.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram136_right :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram136_right

private def box27034_10_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram136_right 0 0 4 6 (-161990188302143) false).map Grid.toRows)
private def box27034_10_gram140_left : Option (Grid 12) := box27034_10_gram140_leftRows.map Grid.ofRows
private theorem box27034_10_gram140_left_eq : splitChild? row27034Orientation.signs box27034_10_gram136_right 0 0 4 6 (-161990188302143) false = box27034_10_gram140_left := by decide +kernel

private def box27034_10_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram136_right 0 0 4 6 (-161990188302143) true).map Grid.toRows)
private def box27034_10_gram140_right : Option (Grid 12) := box27034_10_gram140_rightRows.map Grid.ofRows
private theorem box27034_10_gram140_right_eq : splitChild? row27034Orientation.signs box27034_10_gram136_right 0 0 4 6 (-161990188302143) true = box27034_10_gram140_right := by decide +kernel

private def box27034_10_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram140_left.bind (run row27034Orientation.signs 1 0xb496))).map Grid.toRows)
private def box27034_10_gram141_run0 : Option (Grid 12) := box27034_10_gram141_run0Rows.map Grid.ofRows
private theorem box27034_10_gram141_run0_eq : (box27034_10_gram140_left.bind (run row27034Orientation.signs 1 0xb496)) = box27034_10_gram141_run0 := by decide +kernel

private theorem box27034_10_gram141_run : box27034_10_gram140_left.bind (run row27034Orientation.signs 1 0xb496) = box27034_10_gram141_run0 :=
  box27034_10_gram141_run0_eq

private def box27034_10_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram141_run0 0 0 0 11 (43736083636275) false).map Grid.toRows)
private def box27034_10_gram141_left : Option (Grid 12) := box27034_10_gram141_leftRows.map Grid.ofRows
private theorem box27034_10_gram141_left_eq : splitChild? row27034Orientation.signs box27034_10_gram141_run0 0 0 0 11 (43736083636275) false = box27034_10_gram141_left := by decide +kernel

private def box27034_10_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram141_run0 0 0 0 11 (43736083636275) true).map Grid.toRows)
private def box27034_10_gram141_right : Option (Grid 12) := box27034_10_gram141_rightRows.map Grid.ofRows
private theorem box27034_10_gram141_right_eq : splitChild? row27034Orientation.signs box27034_10_gram141_run0 0 0 0 11 (43736083636275) true = box27034_10_gram141_right := by decide +kernel

private theorem box27034_10_gram142_run : box27034_10_gram141_left.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram141_left :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram141_left

private def box27034_10_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram141_left 0 0 0 6 (93197953583196) false).map Grid.toRows)
private def box27034_10_gram142_left : Option (Grid 12) := box27034_10_gram142_leftRows.map Grid.ofRows
private theorem box27034_10_gram142_left_eq : splitChild? row27034Orientation.signs box27034_10_gram141_left 0 0 0 6 (93197953583196) false = box27034_10_gram142_left := by decide +kernel

private def box27034_10_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram141_left 0 0 0 6 (93197953583196) true).map Grid.toRows)
private def box27034_10_gram142_right : Option (Grid 12) := box27034_10_gram142_rightRows.map Grid.ofRows
private theorem box27034_10_gram142_right_eq : splitChild? row27034Orientation.signs box27034_10_gram141_left 0 0 0 6 (93197953583196) true = box27034_10_gram142_right := by decide +kernel

private def box27034_10_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram142_left.bind (run row27034Orientation.signs 8 0x93646310614061b0b14090b6b460b260))).map Grid.toRows)
private def box27034_10_gram143_run0 : Option (Grid 12) := box27034_10_gram143_run0Rows.map Grid.ofRows
private theorem box27034_10_gram143_run0_eq : (box27034_10_gram142_left.bind (run row27034Orientation.signs 8 0x93646310614061b0b14090b6b460b260)) = box27034_10_gram143_run0 := by decide +kernel

private theorem box27034_10_gram143_run : box27034_10_gram142_left.bind (run row27034Orientation.signs 8 0x93646310614061b0b14090b6b460b260) = box27034_10_gram143_run0 :=
  box27034_10_gram143_run0_eq

private def box27034_10_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram143_run0 0 0 4 6 (-184920933208459) false).map Grid.toRows)
private def box27034_10_gram143_left : Option (Grid 12) := box27034_10_gram143_leftRows.map Grid.ofRows
private theorem box27034_10_gram143_left_eq : splitChild? row27034Orientation.signs box27034_10_gram143_run0 0 0 4 6 (-184920933208459) false = box27034_10_gram143_left := by decide +kernel

private def box27034_10_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram143_run0 0 0 4 6 (-184920933208459) true).map Grid.toRows)
private def box27034_10_gram143_right : Option (Grid 12) := box27034_10_gram143_rightRows.map Grid.ofRows
private theorem box27034_10_gram143_right_eq : splitChild? row27034Orientation.signs box27034_10_gram143_run0 0 0 4 6 (-184920933208459) true = box27034_10_gram143_right := by decide +kernel

private def box27034_10_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram143_left.bind (run row27034Orientation.signs 7 0x9064906292b090b4b96490636340))).map Grid.toRows)
private def box27034_10_gram144_run0 : Option (Grid 12) := box27034_10_gram144_run0Rows.map Grid.ofRows
private theorem box27034_10_gram144_run0_eq : (box27034_10_gram143_left.bind (run row27034Orientation.signs 7 0x9064906292b090b4b96490636340)) = box27034_10_gram144_run0 := by decide +kernel

private theorem box27034_10_gram144_run : box27034_10_gram143_left.bind (run row27034Orientation.signs 7 0x9064906292b090b4b96490636340) = box27034_10_gram144_run0 :=
  box27034_10_gram144_run0_eq

def box27034_10_gram144 : Tree 12 := .close 7 0x9064906292b090b4b96490636340
private theorem box27034_10_gram144_checked : box27034_10_gram144.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram143_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram144_run (by decide +kernel)

private def box27034_10_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram143_right.bind (run row27034Orientation.signs 5 0xb094b9649063b4606340))).map Grid.toRows)
private def box27034_10_gram145_run0 : Option (Grid 12) := box27034_10_gram145_run0Rows.map Grid.ofRows
private theorem box27034_10_gram145_run0_eq : (box27034_10_gram143_right.bind (run row27034Orientation.signs 5 0xb094b9649063b4606340)) = box27034_10_gram145_run0 := by decide +kernel

private theorem box27034_10_gram145_run : box27034_10_gram143_right.bind (run row27034Orientation.signs 5 0xb094b9649063b4606340) = box27034_10_gram145_run0 :=
  box27034_10_gram145_run0_eq

def box27034_10_gram145 : Tree 12 := .close 5 0xb094b9649063b4606340
private theorem box27034_10_gram145_checked : box27034_10_gram145.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram143_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram145_run (by decide +kernel)

def box27034_10_gram143 : Tree 12 := .split 8 0x93646310614061b0b14090b6b460b260 4 6 (-184920933208459) box27034_10_gram144 box27034_10_gram145
private theorem box27034_10_gram143_checked : box27034_10_gram143.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram142_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram143_run box27034_10_gram143_left_eq box27034_10_gram143_right_eq box27034_10_gram144_checked box27034_10_gram145_checked

private def box27034_10_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram142_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_10_gram146_run0 : Option (Grid 12) := box27034_10_gram146_run0Rows.map Grid.ofRows
private theorem box27034_10_gram146_run0_eq : (box27034_10_gram142_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_10_gram146_run0 := by decide +kernel

private theorem box27034_10_gram146_run : box27034_10_gram142_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_10_gram146_run0 :=
  box27034_10_gram146_run0_eq

private def box27034_10_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram146_run0 0 0 4 6 (-184920933208459) false).map Grid.toRows)
private def box27034_10_gram146_left : Option (Grid 12) := box27034_10_gram146_leftRows.map Grid.ofRows
private theorem box27034_10_gram146_left_eq : splitChild? row27034Orientation.signs box27034_10_gram146_run0 0 0 4 6 (-184920933208459) false = box27034_10_gram146_left := by decide +kernel

private def box27034_10_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram146_run0 0 0 4 6 (-184920933208459) true).map Grid.toRows)
private def box27034_10_gram146_right : Option (Grid 12) := box27034_10_gram146_rightRows.map Grid.ofRows
private theorem box27034_10_gram146_right_eq : splitChild? row27034Orientation.signs box27034_10_gram146_run0 0 0 4 6 (-184920933208459) true = box27034_10_gram146_right := by decide +kernel

private def box27034_10_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram146_left.bind (run row27034Orientation.signs 9 0x9064906292b090b4b96490b6b496b964b460))).map Grid.toRows)
private def box27034_10_gram147_run0 : Option (Grid 12) := box27034_10_gram147_run0Rows.map Grid.ofRows
private theorem box27034_10_gram147_run0_eq : (box27034_10_gram146_left.bind (run row27034Orientation.signs 9 0x9064906292b090b4b96490b6b496b964b460)) = box27034_10_gram147_run0 := by decide +kernel

private theorem box27034_10_gram147_run : box27034_10_gram146_left.bind (run row27034Orientation.signs 9 0x9064906292b090b4b96490b6b496b964b460) = box27034_10_gram147_run0 :=
  box27034_10_gram147_run0_eq

def box27034_10_gram147 : Tree 12 := .close 9 0x9064906292b090b4b96490b6b496b964b460
private theorem box27034_10_gram147_checked : box27034_10_gram147.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram146_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram147_run (by decide +kernel)

private def box27034_10_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram146_right.bind (run row27034Orientation.signs 5 0x429692b4b96442b0b460))).map Grid.toRows)
private def box27034_10_gram148_run0 : Option (Grid 12) := box27034_10_gram148_run0Rows.map Grid.ofRows
private theorem box27034_10_gram148_run0_eq : (box27034_10_gram146_right.bind (run row27034Orientation.signs 5 0x429692b4b96442b0b460)) = box27034_10_gram148_run0 := by decide +kernel

private theorem box27034_10_gram148_run : box27034_10_gram146_right.bind (run row27034Orientation.signs 5 0x429692b4b96442b0b460) = box27034_10_gram148_run0 :=
  box27034_10_gram148_run0_eq

def box27034_10_gram148 : Tree 12 := .close 5 0x429692b4b96442b0b460
private theorem box27034_10_gram148_checked : box27034_10_gram148.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram146_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram148_run (by decide +kernel)

def box27034_10_gram146 : Tree 12 := .split 1 0xb260 4 6 (-184920933208459) box27034_10_gram147 box27034_10_gram148
private theorem box27034_10_gram146_checked : box27034_10_gram146.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram142_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram146_run box27034_10_gram146_left_eq box27034_10_gram146_right_eq box27034_10_gram147_checked box27034_10_gram148_checked

def box27034_10_gram142 : Tree 12 := .split 0 0x0 0 6 (93197953583196) box27034_10_gram143 box27034_10_gram146
private theorem box27034_10_gram142_checked : box27034_10_gram142.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram141_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram142_run box27034_10_gram142_left_eq box27034_10_gram142_right_eq box27034_10_gram143_checked box27034_10_gram146_checked

private theorem box27034_10_gram149_run : box27034_10_gram141_right.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram141_right :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram141_right

private def box27034_10_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram141_right 0 0 0 6 (93197953583196) false).map Grid.toRows)
private def box27034_10_gram149_left : Option (Grid 12) := box27034_10_gram149_leftRows.map Grid.ofRows
private theorem box27034_10_gram149_left_eq : splitChild? row27034Orientation.signs box27034_10_gram141_right 0 0 0 6 (93197953583196) false = box27034_10_gram149_left := by decide +kernel

private def box27034_10_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram141_right 0 0 0 6 (93197953583196) true).map Grid.toRows)
private def box27034_10_gram149_right : Option (Grid 12) := box27034_10_gram149_rightRows.map Grid.ofRows
private theorem box27034_10_gram149_right_eq : splitChild? row27034Orientation.signs box27034_10_gram141_right 0 0 0 6 (93197953583196) true = box27034_10_gram149_right := by decide +kernel

private def box27034_10_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram149_left.bind (run row27034Orientation.signs 4 0xb496b94090b6b460))).map Grid.toRows)
private def box27034_10_gram150_run0 : Option (Grid 12) := box27034_10_gram150_run0Rows.map Grid.ofRows
private theorem box27034_10_gram150_run0_eq : (box27034_10_gram149_left.bind (run row27034Orientation.signs 4 0xb496b94090b6b460)) = box27034_10_gram150_run0 := by decide +kernel

private theorem box27034_10_gram150_run : box27034_10_gram149_left.bind (run row27034Orientation.signs 4 0xb496b94090b6b460) = box27034_10_gram150_run0 :=
  box27034_10_gram150_run0_eq

def box27034_10_gram150 : Tree 12 := .close 4 0xb496b94090b6b460
private theorem box27034_10_gram150_checked : box27034_10_gram150.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram149_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram150_run (by decide +kernel)

private def box27034_10_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram149_right.bind (run row27034Orientation.signs 2 0x90b6b260))).map Grid.toRows)
private def box27034_10_gram151_run0 : Option (Grid 12) := box27034_10_gram151_run0Rows.map Grid.ofRows
private theorem box27034_10_gram151_run0_eq : (box27034_10_gram149_right.bind (run row27034Orientation.signs 2 0x90b6b260)) = box27034_10_gram151_run0 := by decide +kernel

private theorem box27034_10_gram151_run : box27034_10_gram149_right.bind (run row27034Orientation.signs 2 0x90b6b260) = box27034_10_gram151_run0 :=
  box27034_10_gram151_run0_eq

private def box27034_10_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram151_run0 0 0 4 6 (-184920933208459) false).map Grid.toRows)
private def box27034_10_gram151_left : Option (Grid 12) := box27034_10_gram151_leftRows.map Grid.ofRows
private theorem box27034_10_gram151_left_eq : splitChild? row27034Orientation.signs box27034_10_gram151_run0 0 0 4 6 (-184920933208459) false = box27034_10_gram151_left := by decide +kernel

private def box27034_10_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram151_run0 0 0 4 6 (-184920933208459) true).map Grid.toRows)
private def box27034_10_gram151_right : Option (Grid 12) := box27034_10_gram151_rightRows.map Grid.ofRows
private theorem box27034_10_gram151_right_eq : splitChild? row27034Orientation.signs box27034_10_gram151_run0 0 0 4 6 (-184920933208459) true = box27034_10_gram151_right := by decide +kernel

private def box27034_10_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram151_left.bind (run row27034Orientation.signs 6 0x906292b090b4b964b496b460))).map Grid.toRows)
private def box27034_10_gram152_run0 : Option (Grid 12) := box27034_10_gram152_run0Rows.map Grid.ofRows
private theorem box27034_10_gram152_run0_eq : (box27034_10_gram151_left.bind (run row27034Orientation.signs 6 0x906292b090b4b964b496b460)) = box27034_10_gram152_run0 := by decide +kernel

private theorem box27034_10_gram152_run : box27034_10_gram151_left.bind (run row27034Orientation.signs 6 0x906292b090b4b964b496b460) = box27034_10_gram152_run0 :=
  box27034_10_gram152_run0_eq

def box27034_10_gram152 : Tree 12 := .close 6 0x906292b090b4b964b496b460
private theorem box27034_10_gram152_checked : box27034_10_gram152.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram151_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram152_run (by decide +kernel)

private def box27034_10_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram151_right.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b460))).map Grid.toRows)
private def box27034_10_gram153_run0 : Option (Grid 12) := box27034_10_gram153_run0Rows.map Grid.ofRows
private theorem box27034_10_gram153_run0_eq : (box27034_10_gram151_right.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b460)) = box27034_10_gram153_run0 := by decide +kernel

private theorem box27034_10_gram153_run : box27034_10_gram151_right.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b460) = box27034_10_gram153_run0 :=
  box27034_10_gram153_run0_eq

def box27034_10_gram153 : Tree 12 := .close 6 0x209692b490b4b96442b0b460
private theorem box27034_10_gram153_checked : box27034_10_gram153.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram151_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram153_run (by decide +kernel)

def box27034_10_gram151 : Tree 12 := .split 2 0x90b6b260 4 6 (-184920933208459) box27034_10_gram152 box27034_10_gram153
private theorem box27034_10_gram151_checked : box27034_10_gram151.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram149_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram151_run box27034_10_gram151_left_eq box27034_10_gram151_right_eq box27034_10_gram152_checked box27034_10_gram153_checked

def box27034_10_gram149 : Tree 12 := .split 0 0x0 0 6 (93197953583196) box27034_10_gram150 box27034_10_gram151
private theorem box27034_10_gram149_checked : box27034_10_gram149.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram141_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram149_run box27034_10_gram149_left_eq box27034_10_gram149_right_eq box27034_10_gram150_checked box27034_10_gram151_checked

def box27034_10_gram141 : Tree 12 := .split 1 0xb496 0 11 (43736083636275) box27034_10_gram142 box27034_10_gram149
private theorem box27034_10_gram141_checked : box27034_10_gram141.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram140_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram141_run box27034_10_gram141_left_eq box27034_10_gram141_right_eq box27034_10_gram142_checked box27034_10_gram149_checked

private theorem box27034_10_gram154_run : box27034_10_gram140_right.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram140_right :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram140_right

private def box27034_10_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram140_right 0 0 0 11 (43736083636275) false).map Grid.toRows)
private def box27034_10_gram154_left : Option (Grid 12) := box27034_10_gram154_leftRows.map Grid.ofRows
private theorem box27034_10_gram154_left_eq : splitChild? row27034Orientation.signs box27034_10_gram140_right 0 0 0 11 (43736083636275) false = box27034_10_gram154_left := by decide +kernel

private def box27034_10_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram140_right 0 0 0 11 (43736083636275) true).map Grid.toRows)
private def box27034_10_gram154_right : Option (Grid 12) := box27034_10_gram154_rightRows.map Grid.ofRows
private theorem box27034_10_gram154_right_eq : splitChild? row27034Orientation.signs box27034_10_gram140_right 0 0 0 11 (43736083636275) true = box27034_10_gram154_right := by decide +kernel

private def box27034_10_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram154_left.bind (run row27034Orientation.signs 21 0x40b6b496b940b496b940906292b3b9639043936463406310614032b061b0b3403240b14042b0b460b260))).map Grid.toRows)
private def box27034_10_gram155_run0 : Option (Grid 12) := box27034_10_gram155_run0Rows.map Grid.ofRows
private theorem box27034_10_gram155_run0_eq : (box27034_10_gram154_left.bind (run row27034Orientation.signs 21 0x40b6b496b940b496b940906292b3b9639043936463406310614032b061b0b3403240b14042b0b460b260)) = box27034_10_gram155_run0 := by decide +kernel

private theorem box27034_10_gram155_run : box27034_10_gram154_left.bind (run row27034Orientation.signs 21 0x40b6b496b940b496b940906292b3b9639043936463406310614032b061b0b3403240b14042b0b460b260) = box27034_10_gram155_run0 :=
  box27034_10_gram155_run0_eq

def box27034_10_gram155 : Tree 12 := .close 21 0x40b6b496b940b496b940906292b3b9639043936463406310614032b061b0b3403240b14042b0b460b260
private theorem box27034_10_gram155_checked : box27034_10_gram155.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram154_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram155_run (by decide +kernel)

private def box27034_10_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram154_right.bind (run row27034Orientation.signs 15 0x6420429692b3b963936463406310614032b061b0b340b14042b0b460b260))).map Grid.toRows)
private def box27034_10_gram156_run0 : Option (Grid 12) := box27034_10_gram156_run0Rows.map Grid.ofRows
private theorem box27034_10_gram156_run0_eq : (box27034_10_gram154_right.bind (run row27034Orientation.signs 15 0x6420429692b3b963936463406310614032b061b0b340b14042b0b460b260)) = box27034_10_gram156_run0 := by decide +kernel

private theorem box27034_10_gram156_run : box27034_10_gram154_right.bind (run row27034Orientation.signs 15 0x6420429692b3b963936463406310614032b061b0b340b14042b0b460b260) = box27034_10_gram156_run0 :=
  box27034_10_gram156_run0_eq

def box27034_10_gram156 : Tree 12 := .close 15 0x6420429692b3b963936463406310614032b061b0b340b14042b0b460b260
private theorem box27034_10_gram156_checked : box27034_10_gram156.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram154_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram156_run (by decide +kernel)

def box27034_10_gram154 : Tree 12 := .split 0 0x0 0 11 (43736083636275) box27034_10_gram155 box27034_10_gram156
private theorem box27034_10_gram154_checked : box27034_10_gram154.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram140_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram154_run box27034_10_gram154_left_eq box27034_10_gram154_right_eq box27034_10_gram155_checked box27034_10_gram156_checked

def box27034_10_gram140 : Tree 12 := .split 0 0x0 4 6 (-161990188302143) box27034_10_gram141 box27034_10_gram154
private theorem box27034_10_gram140_checked : box27034_10_gram140.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram136_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram140_run box27034_10_gram140_left_eq box27034_10_gram140_right_eq box27034_10_gram141_checked box27034_10_gram154_checked

def box27034_10_gram136 : Tree 12 := .split 1 0xb410 0 6 (70267208676881) box27034_10_gram137 box27034_10_gram140
private theorem box27034_10_gram136_checked : box27034_10_gram136.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram135_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram136_run box27034_10_gram136_left_eq box27034_10_gram136_right_eq box27034_10_gram137_checked box27034_10_gram140_checked

private theorem box27034_10_gram157_run : box27034_10_gram135_right.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram135_right :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram135_right

private def box27034_10_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram135_right 0 0 0 6 (70267208676881) false).map Grid.toRows)
private def box27034_10_gram157_left : Option (Grid 12) := box27034_10_gram157_leftRows.map Grid.ofRows
private theorem box27034_10_gram157_left_eq : splitChild? row27034Orientation.signs box27034_10_gram135_right 0 0 0 6 (70267208676881) false = box27034_10_gram157_left := by decide +kernel

private def box27034_10_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram135_right 0 0 0 6 (70267208676881) true).map Grid.toRows)
private def box27034_10_gram157_right : Option (Grid 12) := box27034_10_gram157_rightRows.map Grid.ofRows
private theorem box27034_10_gram157_right_eq : splitChild? row27034Orientation.signs box27034_10_gram135_right 0 0 0 6 (70267208676881) true = box27034_10_gram157_right := by decide +kernel

private theorem box27034_10_gram158_run : box27034_10_gram157_left.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram157_left :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram157_left

private def box27034_10_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram157_left 0 0 4 6 (-161990188302143) false).map Grid.toRows)
private def box27034_10_gram158_left : Option (Grid 12) := box27034_10_gram158_leftRows.map Grid.ofRows
private theorem box27034_10_gram158_left_eq : splitChild? row27034Orientation.signs box27034_10_gram157_left 0 0 4 6 (-161990188302143) false = box27034_10_gram158_left := by decide +kernel

private def box27034_10_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram157_left 0 0 4 6 (-161990188302143) true).map Grid.toRows)
private def box27034_10_gram158_right : Option (Grid 12) := box27034_10_gram158_rightRows.map Grid.ofRows
private theorem box27034_10_gram158_right_eq : splitChild? row27034Orientation.signs box27034_10_gram157_left 0 0 4 6 (-161990188302143) true = box27034_10_gram158_right := by decide +kernel

private def box27034_10_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram158_left.bind (run row27034Orientation.signs 1 0xb496))).map Grid.toRows)
private def box27034_10_gram159_run0 : Option (Grid 12) := box27034_10_gram159_run0Rows.map Grid.ofRows
private theorem box27034_10_gram159_run0_eq : (box27034_10_gram158_left.bind (run row27034Orientation.signs 1 0xb496)) = box27034_10_gram159_run0 := by decide +kernel

private theorem box27034_10_gram159_run : box27034_10_gram158_left.bind (run row27034Orientation.signs 1 0xb496) = box27034_10_gram159_run0 :=
  box27034_10_gram159_run0_eq

private def box27034_10_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram159_run0 0 0 0 11 (90626253487275) false).map Grid.toRows)
private def box27034_10_gram159_left : Option (Grid 12) := box27034_10_gram159_leftRows.map Grid.ofRows
private theorem box27034_10_gram159_left_eq : splitChild? row27034Orientation.signs box27034_10_gram159_run0 0 0 0 11 (90626253487275) false = box27034_10_gram159_left := by decide +kernel

private def box27034_10_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram159_run0 0 0 0 11 (90626253487275) true).map Grid.toRows)
private def box27034_10_gram159_right : Option (Grid 12) := box27034_10_gram159_rightRows.map Grid.ofRows
private theorem box27034_10_gram159_right_eq : splitChild? row27034Orientation.signs box27034_10_gram159_run0 0 0 0 11 (90626253487275) true = box27034_10_gram159_right := by decide +kernel

private def box27034_10_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram159_left.bind (run row27034Orientation.signs 3 0xb31090b6b410))).map Grid.toRows)
private def box27034_10_gram160_run0 : Option (Grid 12) := box27034_10_gram160_run0Rows.map Grid.ofRows
private theorem box27034_10_gram160_run0_eq : (box27034_10_gram159_left.bind (run row27034Orientation.signs 3 0xb31090b6b410)) = box27034_10_gram160_run0 := by decide +kernel

private theorem box27034_10_gram160_run : box27034_10_gram159_left.bind (run row27034Orientation.signs 3 0xb31090b6b410) = box27034_10_gram160_run0 :=
  box27034_10_gram160_run0_eq

private def box27034_10_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram160_run0 0 0 0 6 (47336463770565) false).map Grid.toRows)
private def box27034_10_gram160_left : Option (Grid 12) := box27034_10_gram160_leftRows.map Grid.ofRows
private theorem box27034_10_gram160_left_eq : splitChild? row27034Orientation.signs box27034_10_gram160_run0 0 0 0 6 (47336463770565) false = box27034_10_gram160_left := by decide +kernel

private def box27034_10_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram160_run0 0 0 0 6 (47336463770565) true).map Grid.toRows)
private def box27034_10_gram160_right : Option (Grid 12) := box27034_10_gram160_rightRows.map Grid.ofRows
private theorem box27034_10_gram160_right_eq : splitChild? row27034Orientation.signs box27034_10_gram160_run0 0 0 0 6 (47336463770565) true = box27034_10_gram160_right := by decide +kernel

private def box27034_10_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram160_left.bind (run row27034Orientation.signs 7 0x309693b490b46394b96464b0b460))).map Grid.toRows)
private def box27034_10_gram161_run0 : Option (Grid 12) := box27034_10_gram161_run0Rows.map Grid.ofRows
private theorem box27034_10_gram161_run0_eq : (box27034_10_gram160_left.bind (run row27034Orientation.signs 7 0x309693b490b46394b96464b0b460)) = box27034_10_gram161_run0 := by decide +kernel

private theorem box27034_10_gram161_run : box27034_10_gram160_left.bind (run row27034Orientation.signs 7 0x309693b490b46394b96464b0b460) = box27034_10_gram161_run0 :=
  box27034_10_gram161_run0_eq

def box27034_10_gram161 : Tree 12 := .close 7 0x309693b490b46394b96464b0b460
private theorem box27034_10_gram161_checked : box27034_10_gram161.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram160_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram161_run (by decide +kernel)

private def box27034_10_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram160_right.bind (run row27034Orientation.signs 6 0xb64064b9b496b96464b0b460))).map Grid.toRows)
private def box27034_10_gram162_run0 : Option (Grid 12) := box27034_10_gram162_run0Rows.map Grid.ofRows
private theorem box27034_10_gram162_run0_eq : (box27034_10_gram160_right.bind (run row27034Orientation.signs 6 0xb64064b9b496b96464b0b460)) = box27034_10_gram162_run0 := by decide +kernel

private theorem box27034_10_gram162_run : box27034_10_gram160_right.bind (run row27034Orientation.signs 6 0xb64064b9b496b96464b0b460) = box27034_10_gram162_run0 :=
  box27034_10_gram162_run0_eq

def box27034_10_gram162 : Tree 12 := .close 6 0xb64064b9b496b96464b0b460
private theorem box27034_10_gram162_checked : box27034_10_gram162.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram160_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram162_run (by decide +kernel)

def box27034_10_gram160 : Tree 12 := .split 3 0xb31090b6b410 0 6 (47336463770565) box27034_10_gram161 box27034_10_gram162
private theorem box27034_10_gram160_checked : box27034_10_gram160.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram159_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram160_run box27034_10_gram160_left_eq box27034_10_gram160_right_eq box27034_10_gram161_checked box27034_10_gram162_checked

private def box27034_10_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram159_right.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_10_gram163_run0 : Option (Grid 12) := box27034_10_gram163_run0Rows.map Grid.ofRows
private theorem box27034_10_gram163_run0_eq : (box27034_10_gram159_right.bind (run row27034Orientation.signs 1 0xb410)) = box27034_10_gram163_run0 := by decide +kernel

private theorem box27034_10_gram163_run : box27034_10_gram159_right.bind (run row27034Orientation.signs 1 0xb410) = box27034_10_gram163_run0 :=
  box27034_10_gram163_run0_eq

private def box27034_10_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram163_run0 0 0 0 6 (47336463770565) false).map Grid.toRows)
private def box27034_10_gram163_left : Option (Grid 12) := box27034_10_gram163_leftRows.map Grid.ofRows
private theorem box27034_10_gram163_left_eq : splitChild? row27034Orientation.signs box27034_10_gram163_run0 0 0 0 6 (47336463770565) false = box27034_10_gram163_left := by decide +kernel

private def box27034_10_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram163_run0 0 0 0 6 (47336463770565) true).map Grid.toRows)
private def box27034_10_gram163_right : Option (Grid 12) := box27034_10_gram163_rightRows.map Grid.ofRows
private theorem box27034_10_gram163_right_eq : splitChild? row27034Orientation.signs box27034_10_gram163_run0 0 0 0 6 (47336463770565) true = box27034_10_gram163_right := by decide +kernel

private theorem box27034_10_gram164_run : box27034_10_gram163_left.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram163_left :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram163_left

private def box27034_10_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram163_left 0 0 4 6 (-184920933208459) false).map Grid.toRows)
private def box27034_10_gram164_left : Option (Grid 12) := box27034_10_gram164_leftRows.map Grid.ofRows
private theorem box27034_10_gram164_left_eq : splitChild? row27034Orientation.signs box27034_10_gram163_left 0 0 4 6 (-184920933208459) false = box27034_10_gram164_left := by decide +kernel

private def box27034_10_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram163_left 0 0 4 6 (-184920933208459) true).map Grid.toRows)
private def box27034_10_gram164_right : Option (Grid 12) := box27034_10_gram164_rightRows.map Grid.ofRows
private theorem box27034_10_gram164_right_eq : splitChild? row27034Orientation.signs box27034_10_gram163_left 0 0 4 6 (-184920933208459) true = box27034_10_gram164_right := by decide +kernel

private def box27034_10_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram164_left.bind (run row27034Orientation.signs 3 0x64b0b460b496))).map Grid.toRows)
private def box27034_10_gram165_run0 : Option (Grid 12) := box27034_10_gram165_run0Rows.map Grid.ofRows
private theorem box27034_10_gram165_run0_eq : (box27034_10_gram164_left.bind (run row27034Orientation.signs 3 0x64b0b460b496)) = box27034_10_gram165_run0 := by decide +kernel

private theorem box27034_10_gram165_run : box27034_10_gram164_left.bind (run row27034Orientation.signs 3 0x64b0b460b496) = box27034_10_gram165_run0 :=
  box27034_10_gram165_run0_eq

def box27034_10_gram165 : Tree 12 := .close 3 0x64b0b460b496
private theorem box27034_10_gram165_checked : box27034_10_gram165.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram164_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram165_run (by decide +kernel)

private def box27034_10_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram164_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_10_gram166_run0 : Option (Grid 12) := box27034_10_gram166_run0Rows.map Grid.ofRows
private theorem box27034_10_gram166_run0_eq : (box27034_10_gram164_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_10_gram166_run0 := by decide +kernel

private theorem box27034_10_gram166_run : box27034_10_gram164_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_10_gram166_run0 :=
  box27034_10_gram166_run0_eq

def box27034_10_gram166 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_10_gram166_checked : box27034_10_gram166.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram164_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram166_run (by decide +kernel)

def box27034_10_gram164 : Tree 12 := .split 0 0x0 4 6 (-184920933208459) box27034_10_gram165 box27034_10_gram166
private theorem box27034_10_gram164_checked : box27034_10_gram164.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram163_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram164_run box27034_10_gram164_left_eq box27034_10_gram164_right_eq box27034_10_gram165_checked box27034_10_gram166_checked

private theorem box27034_10_gram167_run : box27034_10_gram163_right.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram163_right :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram163_right

private def box27034_10_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram163_right 0 0 4 6 (-184920933208459) false).map Grid.toRows)
private def box27034_10_gram167_left : Option (Grid 12) := box27034_10_gram167_leftRows.map Grid.ofRows
private theorem box27034_10_gram167_left_eq : splitChild? row27034Orientation.signs box27034_10_gram163_right 0 0 4 6 (-184920933208459) false = box27034_10_gram167_left := by decide +kernel

private def box27034_10_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram163_right 0 0 4 6 (-184920933208459) true).map Grid.toRows)
private def box27034_10_gram167_right : Option (Grid 12) := box27034_10_gram167_rightRows.map Grid.ofRows
private theorem box27034_10_gram167_right_eq : splitChild? row27034Orientation.signs box27034_10_gram163_right 0 0 4 6 (-184920933208459) true = box27034_10_gram167_right := by decide +kernel

private def box27034_10_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram167_left.bind (run row27034Orientation.signs 3 0xb041b460b496))).map Grid.toRows)
private def box27034_10_gram168_run0 : Option (Grid 12) := box27034_10_gram168_run0Rows.map Grid.ofRows
private theorem box27034_10_gram168_run0_eq : (box27034_10_gram167_left.bind (run row27034Orientation.signs 3 0xb041b460b496)) = box27034_10_gram168_run0 := by decide +kernel

private theorem box27034_10_gram168_run : box27034_10_gram167_left.bind (run row27034Orientation.signs 3 0xb041b460b496) = box27034_10_gram168_run0 :=
  box27034_10_gram168_run0_eq

def box27034_10_gram168 : Tree 12 := .close 3 0xb041b460b496
private theorem box27034_10_gram168_checked : box27034_10_gram168.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram167_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram168_run (by decide +kernel)

private def box27034_10_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram167_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_10_gram169_run0 : Option (Grid 12) := box27034_10_gram169_run0Rows.map Grid.ofRows
private theorem box27034_10_gram169_run0_eq : (box27034_10_gram167_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_10_gram169_run0 := by decide +kernel

private theorem box27034_10_gram169_run : box27034_10_gram167_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_10_gram169_run0 :=
  box27034_10_gram169_run0_eq

def box27034_10_gram169 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_10_gram169_checked : box27034_10_gram169.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram167_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram169_run (by decide +kernel)

def box27034_10_gram167 : Tree 12 := .split 0 0x0 4 6 (-184920933208459) box27034_10_gram168 box27034_10_gram169
private theorem box27034_10_gram167_checked : box27034_10_gram167.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram163_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram167_run box27034_10_gram167_left_eq box27034_10_gram167_right_eq box27034_10_gram168_checked box27034_10_gram169_checked

def box27034_10_gram163 : Tree 12 := .split 1 0xb410 0 6 (47336463770565) box27034_10_gram164 box27034_10_gram167
private theorem box27034_10_gram163_checked : box27034_10_gram163.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram159_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram163_run box27034_10_gram163_left_eq box27034_10_gram163_right_eq box27034_10_gram164_checked box27034_10_gram167_checked

def box27034_10_gram159 : Tree 12 := .split 1 0xb496 0 11 (90626253487275) box27034_10_gram160 box27034_10_gram163
private theorem box27034_10_gram159_checked : box27034_10_gram159.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram158_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram159_run box27034_10_gram159_left_eq box27034_10_gram159_right_eq box27034_10_gram160_checked box27034_10_gram163_checked

private theorem box27034_10_gram170_run : box27034_10_gram158_right.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram158_right :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram158_right

private def box27034_10_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram158_right 0 0 0 11 (90626253487275) false).map Grid.toRows)
private def box27034_10_gram170_left : Option (Grid 12) := box27034_10_gram170_leftRows.map Grid.ofRows
private theorem box27034_10_gram170_left_eq : splitChild? row27034Orientation.signs box27034_10_gram158_right 0 0 0 11 (90626253487275) false = box27034_10_gram170_left := by decide +kernel

private def box27034_10_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram158_right 0 0 0 11 (90626253487275) true).map Grid.toRows)
private def box27034_10_gram170_right : Option (Grid 12) := box27034_10_gram170_rightRows.map Grid.ofRows
private theorem box27034_10_gram170_right_eq : splitChild? row27034Orientation.signs box27034_10_gram158_right 0 0 0 11 (90626253487275) true = box27034_10_gram170_right := by decide +kernel

private def box27034_10_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram170_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_10_gram171_run0 : Option (Grid 12) := box27034_10_gram171_run0Rows.map Grid.ofRows
private theorem box27034_10_gram171_run0_eq : (box27034_10_gram170_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_10_gram171_run0 := by decide +kernel

private theorem box27034_10_gram171_run : box27034_10_gram170_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_10_gram171_run0 :=
  box27034_10_gram171_run0_eq

private def box27034_10_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram171_run0 0 0 0 6 (47336463770565) false).map Grid.toRows)
private def box27034_10_gram171_left : Option (Grid 12) := box27034_10_gram171_leftRows.map Grid.ofRows
private theorem box27034_10_gram171_left_eq : splitChild? row27034Orientation.signs box27034_10_gram171_run0 0 0 0 6 (47336463770565) false = box27034_10_gram171_left := by decide +kernel

private def box27034_10_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram171_run0 0 0 0 6 (47336463770565) true).map Grid.toRows)
private def box27034_10_gram171_right : Option (Grid 12) := box27034_10_gram171_rightRows.map Grid.ofRows
private theorem box27034_10_gram171_right_eq : splitChild? row27034Orientation.signs box27034_10_gram171_run0 0 0 0 6 (47336463770565) true = box27034_10_gram171_right := by decide +kernel

private def box27034_10_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram171_left.bind (run row27034Orientation.signs 3 0xb49664b0b460))).map Grid.toRows)
private def box27034_10_gram172_run0 : Option (Grid 12) := box27034_10_gram172_run0Rows.map Grid.ofRows
private theorem box27034_10_gram172_run0_eq : (box27034_10_gram171_left.bind (run row27034Orientation.signs 3 0xb49664b0b460)) = box27034_10_gram172_run0 := by decide +kernel

private theorem box27034_10_gram172_run : box27034_10_gram171_left.bind (run row27034Orientation.signs 3 0xb49664b0b460) = box27034_10_gram172_run0 :=
  box27034_10_gram172_run0_eq

def box27034_10_gram172 : Tree 12 := .close 3 0xb49664b0b460
private theorem box27034_10_gram172_checked : box27034_10_gram172.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram171_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram172_run (by decide +kernel)

private def box27034_10_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram171_right.bind (run row27034Orientation.signs 3 0xb49664b0b460))).map Grid.toRows)
private def box27034_10_gram173_run0 : Option (Grid 12) := box27034_10_gram173_run0Rows.map Grid.ofRows
private theorem box27034_10_gram173_run0_eq : (box27034_10_gram171_right.bind (run row27034Orientation.signs 3 0xb49664b0b460)) = box27034_10_gram173_run0 := by decide +kernel

private theorem box27034_10_gram173_run : box27034_10_gram171_right.bind (run row27034Orientation.signs 3 0xb49664b0b460) = box27034_10_gram173_run0 :=
  box27034_10_gram173_run0_eq

def box27034_10_gram173 : Tree 12 := .close 3 0xb49664b0b460
private theorem box27034_10_gram173_checked : box27034_10_gram173.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram171_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram173_run (by decide +kernel)

def box27034_10_gram171 : Tree 12 := .split 1 0xb410 0 6 (47336463770565) box27034_10_gram172 box27034_10_gram173
private theorem box27034_10_gram171_checked : box27034_10_gram171.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram170_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram171_run box27034_10_gram171_left_eq box27034_10_gram171_right_eq box27034_10_gram172_checked box27034_10_gram173_checked

private def box27034_10_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram170_right.bind (run row27034Orientation.signs 2 0xb130b410))).map Grid.toRows)
private def box27034_10_gram174_run0 : Option (Grid 12) := box27034_10_gram174_run0Rows.map Grid.ofRows
private theorem box27034_10_gram174_run0_eq : (box27034_10_gram170_right.bind (run row27034Orientation.signs 2 0xb130b410)) = box27034_10_gram174_run0 := by decide +kernel

private theorem box27034_10_gram174_run : box27034_10_gram170_right.bind (run row27034Orientation.signs 2 0xb130b410) = box27034_10_gram174_run0 :=
  box27034_10_gram174_run0_eq

private def box27034_10_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram174_run0 0 0 0 6 (47336463770565) false).map Grid.toRows)
private def box27034_10_gram174_left : Option (Grid 12) := box27034_10_gram174_leftRows.map Grid.ofRows
private theorem box27034_10_gram174_left_eq : splitChild? row27034Orientation.signs box27034_10_gram174_run0 0 0 0 6 (47336463770565) false = box27034_10_gram174_left := by decide +kernel

private def box27034_10_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram174_run0 0 0 0 6 (47336463770565) true).map Grid.toRows)
private def box27034_10_gram174_right : Option (Grid 12) := box27034_10_gram174_rightRows.map Grid.ofRows
private theorem box27034_10_gram174_right_eq : splitChild? row27034Orientation.signs box27034_10_gram174_run0 0 0 0 6 (47336463770565) true = box27034_10_gram174_right := by decide +kernel

private def box27034_10_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram174_left.bind (run row27034Orientation.signs 16 0x64b0b460b410b16561b0b16561b0b16561b0b16565b061b050b6b16565b061b0))).map Grid.toRows)
private def box27034_10_gram175_run0 : Option (Grid 12) := box27034_10_gram175_run0Rows.map Grid.ofRows
private theorem box27034_10_gram175_run0_eq : (box27034_10_gram174_left.bind (run row27034Orientation.signs 16 0x64b0b460b410b16561b0b16561b0b16561b0b16565b061b050b6b16565b061b0)) = box27034_10_gram175_run0 := by decide +kernel

private theorem box27034_10_gram175_run : box27034_10_gram174_left.bind (run row27034Orientation.signs 16 0x64b0b460b410b16561b0b16561b0b16561b0b16565b061b050b6b16565b061b0) = box27034_10_gram175_run0 :=
  box27034_10_gram175_run0_eq

def box27034_10_gram175 : Tree 12 := .close 16 0x64b0b460b410b16561b0b16561b0b16561b0b16565b061b050b6b16565b061b0
private theorem box27034_10_gram175_checked : box27034_10_gram175.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram174_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram175_run (by decide +kernel)

private theorem box27034_10_gram176_run : box27034_10_gram174_right.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram174_right :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram174_right

private def box27034_10_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram174_right 0 0 4 6 (-139059443395828) false).map Grid.toRows)
private def box27034_10_gram176_left : Option (Grid 12) := box27034_10_gram176_leftRows.map Grid.ofRows
private theorem box27034_10_gram176_left_eq : splitChild? row27034Orientation.signs box27034_10_gram174_right 0 0 4 6 (-139059443395828) false = box27034_10_gram176_left := by decide +kernel

private def box27034_10_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram174_right 0 0 4 6 (-139059443395828) true).map Grid.toRows)
private def box27034_10_gram176_right : Option (Grid 12) := box27034_10_gram176_rightRows.map Grid.ofRows
private theorem box27034_10_gram176_right_eq : splitChild? row27034Orientation.signs box27034_10_gram174_right 0 0 4 6 (-139059443395828) true = box27034_10_gram176_right := by decide +kernel

private def box27034_10_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram176_left.bind (run row27034Orientation.signs 3 0x64b0b460b496))).map Grid.toRows)
private def box27034_10_gram177_run0 : Option (Grid 12) := box27034_10_gram177_run0Rows.map Grid.ofRows
private theorem box27034_10_gram177_run0_eq : (box27034_10_gram176_left.bind (run row27034Orientation.signs 3 0x64b0b460b496)) = box27034_10_gram177_run0 := by decide +kernel

private theorem box27034_10_gram177_run : box27034_10_gram176_left.bind (run row27034Orientation.signs 3 0x64b0b460b496) = box27034_10_gram177_run0 :=
  box27034_10_gram177_run0_eq

def box27034_10_gram177 : Tree 12 := .close 3 0x64b0b460b496
private theorem box27034_10_gram177_checked : box27034_10_gram177.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram176_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram177_run (by decide +kernel)

private def box27034_10_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram176_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_10_gram178_run0 : Option (Grid 12) := box27034_10_gram178_run0Rows.map Grid.ofRows
private theorem box27034_10_gram178_run0_eq : (box27034_10_gram176_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_10_gram178_run0 := by decide +kernel

private theorem box27034_10_gram178_run : box27034_10_gram176_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_10_gram178_run0 :=
  box27034_10_gram178_run0_eq

def box27034_10_gram178 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_10_gram178_checked : box27034_10_gram178.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram176_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram178_run (by decide +kernel)

def box27034_10_gram176 : Tree 12 := .split 0 0x0 4 6 (-139059443395828) box27034_10_gram177 box27034_10_gram178
private theorem box27034_10_gram176_checked : box27034_10_gram176.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram174_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram176_run box27034_10_gram176_left_eq box27034_10_gram176_right_eq box27034_10_gram177_checked box27034_10_gram178_checked

def box27034_10_gram174 : Tree 12 := .split 2 0xb130b410 0 6 (47336463770565) box27034_10_gram175 box27034_10_gram176
private theorem box27034_10_gram174_checked : box27034_10_gram174.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram170_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram174_run box27034_10_gram174_left_eq box27034_10_gram174_right_eq box27034_10_gram175_checked box27034_10_gram176_checked

def box27034_10_gram170 : Tree 12 := .split 0 0x0 0 11 (90626253487275) box27034_10_gram171 box27034_10_gram174
private theorem box27034_10_gram170_checked : box27034_10_gram170.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram158_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram170_run box27034_10_gram170_left_eq box27034_10_gram170_right_eq box27034_10_gram171_checked box27034_10_gram174_checked

def box27034_10_gram158 : Tree 12 := .split 0 0x0 4 6 (-161990188302143) box27034_10_gram159 box27034_10_gram170
private theorem box27034_10_gram158_checked : box27034_10_gram158.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram157_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram158_run box27034_10_gram158_left_eq box27034_10_gram158_right_eq box27034_10_gram159_checked box27034_10_gram170_checked

private theorem box27034_10_gram179_run : box27034_10_gram157_right.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram157_right :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram157_right

private def box27034_10_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram157_right 0 0 4 6 (-161990188302143) false).map Grid.toRows)
private def box27034_10_gram179_left : Option (Grid 12) := box27034_10_gram179_leftRows.map Grid.ofRows
private theorem box27034_10_gram179_left_eq : splitChild? row27034Orientation.signs box27034_10_gram157_right 0 0 4 6 (-161990188302143) false = box27034_10_gram179_left := by decide +kernel

private def box27034_10_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram157_right 0 0 4 6 (-161990188302143) true).map Grid.toRows)
private def box27034_10_gram179_right : Option (Grid 12) := box27034_10_gram179_rightRows.map Grid.ofRows
private theorem box27034_10_gram179_right_eq : splitChild? row27034Orientation.signs box27034_10_gram157_right 0 0 4 6 (-161990188302143) true = box27034_10_gram179_right := by decide +kernel

private def box27034_10_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram179_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_10_gram180_run0 : Option (Grid 12) := box27034_10_gram180_run0Rows.map Grid.ofRows
private theorem box27034_10_gram180_run0_eq : (box27034_10_gram179_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_10_gram180_run0 := by decide +kernel

private theorem box27034_10_gram180_run : box27034_10_gram179_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_10_gram180_run0 :=
  box27034_10_gram180_run0_eq

private def box27034_10_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram180_run0 0 0 0 11 (90626253487275) false).map Grid.toRows)
private def box27034_10_gram180_left : Option (Grid 12) := box27034_10_gram180_leftRows.map Grid.ofRows
private theorem box27034_10_gram180_left_eq : splitChild? row27034Orientation.signs box27034_10_gram180_run0 0 0 0 11 (90626253487275) false = box27034_10_gram180_left := by decide +kernel

private def box27034_10_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram180_run0 0 0 0 11 (90626253487275) true).map Grid.toRows)
private def box27034_10_gram180_right : Option (Grid 12) := box27034_10_gram180_rightRows.map Grid.ofRows
private theorem box27034_10_gram180_right_eq : splitChild? row27034Orientation.signs box27034_10_gram180_run0 0 0 0 11 (90626253487275) true = box27034_10_gram180_right := by decide +kernel

private def box27034_10_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram180_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_10_gram181_run0 : Option (Grid 12) := box27034_10_gram181_run0Rows.map Grid.ofRows
private theorem box27034_10_gram181_run0_eq : (box27034_10_gram180_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_10_gram181_run0 := by decide +kernel

private theorem box27034_10_gram181_run : box27034_10_gram180_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_10_gram181_run0 :=
  box27034_10_gram181_run0_eq

private def box27034_10_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram181_run0 0 0 0 6 (93197953583196) false).map Grid.toRows)
private def box27034_10_gram181_left : Option (Grid 12) := box27034_10_gram181_leftRows.map Grid.ofRows
private theorem box27034_10_gram181_left_eq : splitChild? row27034Orientation.signs box27034_10_gram181_run0 0 0 0 6 (93197953583196) false = box27034_10_gram181_left := by decide +kernel

private def box27034_10_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram181_run0 0 0 0 6 (93197953583196) true).map Grid.toRows)
private def box27034_10_gram181_right : Option (Grid 12) := box27034_10_gram181_rightRows.map Grid.ofRows
private theorem box27034_10_gram181_right_eq : splitChild? row27034Orientation.signs box27034_10_gram181_run0 0 0 0 6 (93197953583196) true = box27034_10_gram181_right := by decide +kernel

private def box27034_10_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram181_left.bind (run row27034Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box27034_10_gram182_run0 : Option (Grid 12) := box27034_10_gram182_run0Rows.map Grid.ofRows
private theorem box27034_10_gram182_run0_eq : (box27034_10_gram181_left.bind (run row27034Orientation.signs 1 0x90b6)) = box27034_10_gram182_run0 := by decide +kernel

private theorem box27034_10_gram182_run : box27034_10_gram181_left.bind (run row27034Orientation.signs 1 0x90b6) = box27034_10_gram182_run0 :=
  box27034_10_gram182_run0_eq

private def box27034_10_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram182_run0 0 0 4 6 (-184920933208459) false).map Grid.toRows)
private def box27034_10_gram182_left : Option (Grid 12) := box27034_10_gram182_leftRows.map Grid.ofRows
private theorem box27034_10_gram182_left_eq : splitChild? row27034Orientation.signs box27034_10_gram182_run0 0 0 4 6 (-184920933208459) false = box27034_10_gram182_left := by decide +kernel

private def box27034_10_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram182_run0 0 0 4 6 (-184920933208459) true).map Grid.toRows)
private def box27034_10_gram182_right : Option (Grid 12) := box27034_10_gram182_rightRows.map Grid.ofRows
private theorem box27034_10_gram182_right_eq : splitChild? row27034Orientation.signs box27034_10_gram182_run0 0 0 4 6 (-184920933208459) true = box27034_10_gram182_right := by decide +kernel

private def box27034_10_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram182_left.bind (run row27034Orientation.signs 4 0xb964b940b496b460))).map Grid.toRows)
private def box27034_10_gram183_run0 : Option (Grid 12) := box27034_10_gram183_run0Rows.map Grid.ofRows
private theorem box27034_10_gram183_run0_eq : (box27034_10_gram182_left.bind (run row27034Orientation.signs 4 0xb964b940b496b460)) = box27034_10_gram183_run0 := by decide +kernel

private theorem box27034_10_gram183_run : box27034_10_gram182_left.bind (run row27034Orientation.signs 4 0xb964b940b496b460) = box27034_10_gram183_run0 :=
  box27034_10_gram183_run0_eq

def box27034_10_gram183 : Tree 12 := .close 4 0xb964b940b496b460
private theorem box27034_10_gram183_checked : box27034_10_gram183.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram182_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram183_run (by decide +kernel)

private def box27034_10_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram182_right.bind (run row27034Orientation.signs 6 0x30949364906464b0b4606340))).map Grid.toRows)
private def box27034_10_gram184_run0 : Option (Grid 12) := box27034_10_gram184_run0Rows.map Grid.ofRows
private theorem box27034_10_gram184_run0_eq : (box27034_10_gram182_right.bind (run row27034Orientation.signs 6 0x30949364906464b0b4606340)) = box27034_10_gram184_run0 := by decide +kernel

private theorem box27034_10_gram184_run : box27034_10_gram182_right.bind (run row27034Orientation.signs 6 0x30949364906464b0b4606340) = box27034_10_gram184_run0 :=
  box27034_10_gram184_run0_eq

def box27034_10_gram184 : Tree 12 := .close 6 0x30949364906464b0b4606340
private theorem box27034_10_gram184_checked : box27034_10_gram184.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram182_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram184_run (by decide +kernel)

def box27034_10_gram182 : Tree 12 := .split 1 0x90b6 4 6 (-184920933208459) box27034_10_gram183 box27034_10_gram184
private theorem box27034_10_gram182_checked : box27034_10_gram182.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram181_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram182_run box27034_10_gram182_left_eq box27034_10_gram182_right_eq box27034_10_gram183_checked box27034_10_gram184_checked

private def box27034_10_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram181_right.bind (run row27034Orientation.signs 2 0x90b6b260))).map Grid.toRows)
private def box27034_10_gram185_run0 : Option (Grid 12) := box27034_10_gram185_run0Rows.map Grid.ofRows
private theorem box27034_10_gram185_run0_eq : (box27034_10_gram181_right.bind (run row27034Orientation.signs 2 0x90b6b260)) = box27034_10_gram185_run0 := by decide +kernel

private theorem box27034_10_gram185_run : box27034_10_gram181_right.bind (run row27034Orientation.signs 2 0x90b6b260) = box27034_10_gram185_run0 :=
  box27034_10_gram185_run0_eq

private def box27034_10_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram185_run0 0 0 4 6 (-184920933208459) false).map Grid.toRows)
private def box27034_10_gram185_left : Option (Grid 12) := box27034_10_gram185_leftRows.map Grid.ofRows
private theorem box27034_10_gram185_left_eq : splitChild? row27034Orientation.signs box27034_10_gram185_run0 0 0 4 6 (-184920933208459) false = box27034_10_gram185_left := by decide +kernel

private def box27034_10_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram185_run0 0 0 4 6 (-184920933208459) true).map Grid.toRows)
private def box27034_10_gram185_right : Option (Grid 12) := box27034_10_gram185_rightRows.map Grid.ofRows
private theorem box27034_10_gram185_right_eq : splitChild? row27034Orientation.signs box27034_10_gram185_run0 0 0 4 6 (-184920933208459) true = box27034_10_gram185_right := by decide +kernel

private def box27034_10_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram185_left.bind (run row27034Orientation.signs 13 0x9064906292319031906391433210936421b0b140b49663946340))).map Grid.toRows)
private def box27034_10_gram186_run0 : Option (Grid 12) := box27034_10_gram186_run0Rows.map Grid.ofRows
private theorem box27034_10_gram186_run0_eq : (box27034_10_gram185_left.bind (run row27034Orientation.signs 13 0x9064906292319031906391433210936421b0b140b49663946340)) = box27034_10_gram186_run0 := by decide +kernel

private theorem box27034_10_gram186_run : box27034_10_gram185_left.bind (run row27034Orientation.signs 13 0x9064906292319031906391433210936421b0b140b49663946340) = box27034_10_gram186_run0 :=
  box27034_10_gram186_run0_eq

def box27034_10_gram186 : Tree 12 := .close 13 0x9064906292319031906391433210936421b0b140b49663946340
private theorem box27034_10_gram186_checked : box27034_10_gram186.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram185_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram186_run (by decide +kernel)

private def box27034_10_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram185_right.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b460))).map Grid.toRows)
private def box27034_10_gram187_run0 : Option (Grid 12) := box27034_10_gram187_run0Rows.map Grid.ofRows
private theorem box27034_10_gram187_run0_eq : (box27034_10_gram185_right.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b460)) = box27034_10_gram187_run0 := by decide +kernel

private theorem box27034_10_gram187_run : box27034_10_gram185_right.bind (run row27034Orientation.signs 6 0x209692b490b4b96442b0b460) = box27034_10_gram187_run0 :=
  box27034_10_gram187_run0_eq

def box27034_10_gram187 : Tree 12 := .close 6 0x209692b490b4b96442b0b460
private theorem box27034_10_gram187_checked : box27034_10_gram187.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram185_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram187_run (by decide +kernel)

def box27034_10_gram185 : Tree 12 := .split 2 0x90b6b260 4 6 (-184920933208459) box27034_10_gram186 box27034_10_gram187
private theorem box27034_10_gram185_checked : box27034_10_gram185.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram181_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram185_run box27034_10_gram185_left_eq box27034_10_gram185_right_eq box27034_10_gram186_checked box27034_10_gram187_checked

def box27034_10_gram181 : Tree 12 := .split 1 0xb410 0 6 (93197953583196) box27034_10_gram182 box27034_10_gram185
private theorem box27034_10_gram181_checked : box27034_10_gram181.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram180_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram181_run box27034_10_gram181_left_eq box27034_10_gram181_right_eq box27034_10_gram182_checked box27034_10_gram185_checked

private def box27034_10_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram180_right.bind (run row27034Orientation.signs 2 0xb140b310))).map Grid.toRows)
private def box27034_10_gram188_run0 : Option (Grid 12) := box27034_10_gram188_run0Rows.map Grid.ofRows
private theorem box27034_10_gram188_run0_eq : (box27034_10_gram180_right.bind (run row27034Orientation.signs 2 0xb140b310)) = box27034_10_gram188_run0 := by decide +kernel

private theorem box27034_10_gram188_run : box27034_10_gram180_right.bind (run row27034Orientation.signs 2 0xb140b310) = box27034_10_gram188_run0 :=
  box27034_10_gram188_run0_eq

private def box27034_10_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram188_run0 0 0 0 6 (93197953583196) false).map Grid.toRows)
private def box27034_10_gram188_left : Option (Grid 12) := box27034_10_gram188_leftRows.map Grid.ofRows
private theorem box27034_10_gram188_left_eq : splitChild? row27034Orientation.signs box27034_10_gram188_run0 0 0 0 6 (93197953583196) false = box27034_10_gram188_left := by decide +kernel

private def box27034_10_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram188_run0 0 0 0 6 (93197953583196) true).map Grid.toRows)
private def box27034_10_gram188_right : Option (Grid 12) := box27034_10_gram188_rightRows.map Grid.ofRows
private theorem box27034_10_gram188_right_eq : splitChild? row27034Orientation.signs box27034_10_gram188_run0 0 0 0 6 (93197953583196) true = box27034_10_gram188_right := by decide +kernel

private theorem box27034_10_gram189_run : box27034_10_gram188_left.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram188_left :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram188_left

private def box27034_10_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram188_left 0 0 4 6 (-184920933208459) false).map Grid.toRows)
private def box27034_10_gram189_left : Option (Grid 12) := box27034_10_gram189_leftRows.map Grid.ofRows
private theorem box27034_10_gram189_left_eq : splitChild? row27034Orientation.signs box27034_10_gram188_left 0 0 4 6 (-184920933208459) false = box27034_10_gram189_left := by decide +kernel

private def box27034_10_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram188_left 0 0 4 6 (-184920933208459) true).map Grid.toRows)
private def box27034_10_gram189_right : Option (Grid 12) := box27034_10_gram189_rightRows.map Grid.ofRows
private theorem box27034_10_gram189_right_eq : splitChild? row27034Orientation.signs box27034_10_gram188_left 0 0 4 6 (-184920933208459) true = box27034_10_gram189_right := by decide +kernel

private def box27034_10_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram189_left.bind (run row27034Orientation.signs 9 0x60949064904390b6b96493646340b4966394))).map Grid.toRows)
private def box27034_10_gram190_run0 : Option (Grid 12) := box27034_10_gram190_run0Rows.map Grid.ofRows
private theorem box27034_10_gram190_run0_eq : (box27034_10_gram189_left.bind (run row27034Orientation.signs 9 0x60949064904390b6b96493646340b4966394)) = box27034_10_gram190_run0 := by decide +kernel

private theorem box27034_10_gram190_run : box27034_10_gram189_left.bind (run row27034Orientation.signs 9 0x60949064904390b6b96493646340b4966394) = box27034_10_gram190_run0 :=
  box27034_10_gram190_run0_eq

def box27034_10_gram190 : Tree 12 := .close 9 0x60949064904390b6b96493646340b4966394
private theorem box27034_10_gram190_checked : box27034_10_gram190.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram189_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram190_run (by decide +kernel)

private def box27034_10_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram189_right.bind (run row27034Orientation.signs 3 0xb064b4636340))).map Grid.toRows)
private def box27034_10_gram191_run0 : Option (Grid 12) := box27034_10_gram191_run0Rows.map Grid.ofRows
private theorem box27034_10_gram191_run0_eq : (box27034_10_gram189_right.bind (run row27034Orientation.signs 3 0xb064b4636340)) = box27034_10_gram191_run0 := by decide +kernel

private theorem box27034_10_gram191_run : box27034_10_gram189_right.bind (run row27034Orientation.signs 3 0xb064b4636340) = box27034_10_gram191_run0 :=
  box27034_10_gram191_run0_eq

def box27034_10_gram191 : Tree 12 := .close 3 0xb064b4636340
private theorem box27034_10_gram191_checked : box27034_10_gram191.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram189_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram191_run (by decide +kernel)

def box27034_10_gram189 : Tree 12 := .split 0 0x0 4 6 (-184920933208459) box27034_10_gram190 box27034_10_gram191
private theorem box27034_10_gram189_checked : box27034_10_gram189.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram188_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram189_run box27034_10_gram189_left_eq box27034_10_gram189_right_eq box27034_10_gram190_checked box27034_10_gram191_checked

private def box27034_10_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram188_right.bind (run row27034Orientation.signs 3 0x321021b0b260))).map Grid.toRows)
private def box27034_10_gram192_run0 : Option (Grid 12) := box27034_10_gram192_run0Rows.map Grid.ofRows
private theorem box27034_10_gram192_run0_eq : (box27034_10_gram188_right.bind (run row27034Orientation.signs 3 0x321021b0b260)) = box27034_10_gram192_run0 := by decide +kernel

private theorem box27034_10_gram192_run : box27034_10_gram188_right.bind (run row27034Orientation.signs 3 0x321021b0b260) = box27034_10_gram192_run0 :=
  box27034_10_gram192_run0_eq

private def box27034_10_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram192_run0 0 0 4 6 (-184920933208459) false).map Grid.toRows)
private def box27034_10_gram192_left : Option (Grid 12) := box27034_10_gram192_leftRows.map Grid.ofRows
private theorem box27034_10_gram192_left_eq : splitChild? row27034Orientation.signs box27034_10_gram192_run0 0 0 4 6 (-184920933208459) false = box27034_10_gram192_left := by decide +kernel

private def box27034_10_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram192_run0 0 0 4 6 (-184920933208459) true).map Grid.toRows)
private def box27034_10_gram192_right : Option (Grid 12) := box27034_10_gram192_rightRows.map Grid.ofRows
private theorem box27034_10_gram192_right_eq : splitChild? row27034Orientation.signs box27034_10_gram192_run0 0 0 4 6 (-184920933208459) true = box27034_10_gram192_right := by decide +kernel

private def box27034_10_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram192_left.bind (run row27034Orientation.signs 16 0x604242606420429692b3b9634260b31032109364423121b0b140b49663946340))).map Grid.toRows)
private def box27034_10_gram193_run0 : Option (Grid 12) := box27034_10_gram193_run0Rows.map Grid.ofRows
private theorem box27034_10_gram193_run0_eq : (box27034_10_gram192_left.bind (run row27034Orientation.signs 16 0x604242606420429692b3b9634260b31032109364423121b0b140b49663946340)) = box27034_10_gram193_run0 := by decide +kernel

private theorem box27034_10_gram193_run : box27034_10_gram192_left.bind (run row27034Orientation.signs 16 0x604242606420429692b3b9634260b31032109364423121b0b140b49663946340) = box27034_10_gram193_run0 :=
  box27034_10_gram193_run0_eq

def box27034_10_gram193 : Tree 12 := .close 16 0x604242606420429692b3b9634260b31032109364423121b0b140b49663946340
private theorem box27034_10_gram193_checked : box27034_10_gram193.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram192_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram193_run (by decide +kernel)

private def box27034_10_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram192_right.bind (run row27034Orientation.signs 7 0x60949064906390b6b96493646340))).map Grid.toRows)
private def box27034_10_gram194_run0 : Option (Grid 12) := box27034_10_gram194_run0Rows.map Grid.ofRows
private theorem box27034_10_gram194_run0_eq : (box27034_10_gram192_right.bind (run row27034Orientation.signs 7 0x60949064906390b6b96493646340)) = box27034_10_gram194_run0 := by decide +kernel

private theorem box27034_10_gram194_run : box27034_10_gram192_right.bind (run row27034Orientation.signs 7 0x60949064906390b6b96493646340) = box27034_10_gram194_run0 :=
  box27034_10_gram194_run0_eq

def box27034_10_gram194 : Tree 12 := .close 7 0x60949064906390b6b96493646340
private theorem box27034_10_gram194_checked : box27034_10_gram194.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram192_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram194_run (by decide +kernel)

def box27034_10_gram192 : Tree 12 := .split 3 0x321021b0b260 4 6 (-184920933208459) box27034_10_gram193 box27034_10_gram194
private theorem box27034_10_gram192_checked : box27034_10_gram192.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram188_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram192_run box27034_10_gram192_left_eq box27034_10_gram192_right_eq box27034_10_gram193_checked box27034_10_gram194_checked

def box27034_10_gram188 : Tree 12 := .split 2 0xb140b310 0 6 (93197953583196) box27034_10_gram189 box27034_10_gram192
private theorem box27034_10_gram188_checked : box27034_10_gram188.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram180_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram188_run box27034_10_gram188_left_eq box27034_10_gram188_right_eq box27034_10_gram189_checked box27034_10_gram192_checked

def box27034_10_gram180 : Tree 12 := .split 2 0xb4966394 0 11 (90626253487275) box27034_10_gram181 box27034_10_gram188
private theorem box27034_10_gram180_checked : box27034_10_gram180.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram179_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram180_run box27034_10_gram180_left_eq box27034_10_gram180_right_eq box27034_10_gram181_checked box27034_10_gram188_checked

private theorem box27034_10_gram195_run : box27034_10_gram179_right.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram179_right :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram179_right

private def box27034_10_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram179_right 0 0 0 11 (90626253487275) false).map Grid.toRows)
private def box27034_10_gram195_left : Option (Grid 12) := box27034_10_gram195_leftRows.map Grid.ofRows
private theorem box27034_10_gram195_left_eq : splitChild? row27034Orientation.signs box27034_10_gram179_right 0 0 0 11 (90626253487275) false = box27034_10_gram195_left := by decide +kernel

private def box27034_10_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram179_right 0 0 0 11 (90626253487275) true).map Grid.toRows)
private def box27034_10_gram195_right : Option (Grid 12) := box27034_10_gram195_rightRows.map Grid.ofRows
private theorem box27034_10_gram195_right_eq : splitChild? row27034Orientation.signs box27034_10_gram179_right 0 0 0 11 (90626253487275) true = box27034_10_gram195_right := by decide +kernel

private def box27034_10_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram195_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_10_gram196_run0 : Option (Grid 12) := box27034_10_gram196_run0Rows.map Grid.ofRows
private theorem box27034_10_gram196_run0_eq : (box27034_10_gram195_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_10_gram196_run0 := by decide +kernel

private theorem box27034_10_gram196_run : box27034_10_gram195_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_10_gram196_run0 :=
  box27034_10_gram196_run0_eq

private def box27034_10_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram196_run0 0 0 0 6 (93197953583196) false).map Grid.toRows)
private def box27034_10_gram196_left : Option (Grid 12) := box27034_10_gram196_leftRows.map Grid.ofRows
private theorem box27034_10_gram196_left_eq : splitChild? row27034Orientation.signs box27034_10_gram196_run0 0 0 0 6 (93197953583196) false = box27034_10_gram196_left := by decide +kernel

private def box27034_10_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram196_run0 0 0 0 6 (93197953583196) true).map Grid.toRows)
private def box27034_10_gram196_right : Option (Grid 12) := box27034_10_gram196_rightRows.map Grid.ofRows
private theorem box27034_10_gram196_right_eq : splitChild? row27034Orientation.signs box27034_10_gram196_run0 0 0 0 6 (93197953583196) true = box27034_10_gram196_right := by decide +kernel

private def box27034_10_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram196_left.bind (run row27034Orientation.signs 6 0xb46064b9b496b96464b0b460))).map Grid.toRows)
private def box27034_10_gram197_run0 : Option (Grid 12) := box27034_10_gram197_run0Rows.map Grid.ofRows
private theorem box27034_10_gram197_run0_eq : (box27034_10_gram196_left.bind (run row27034Orientation.signs 6 0xb46064b9b496b96464b0b460)) = box27034_10_gram197_run0 := by decide +kernel

private theorem box27034_10_gram197_run : box27034_10_gram196_left.bind (run row27034Orientation.signs 6 0xb46064b9b496b96464b0b460) = box27034_10_gram197_run0 :=
  box27034_10_gram197_run0_eq

def box27034_10_gram197 : Tree 12 := .close 6 0xb46064b9b496b96464b0b460
private theorem box27034_10_gram197_checked : box27034_10_gram197.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram196_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram197_run (by decide +kernel)

private def box27034_10_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram196_right.bind (run row27034Orientation.signs 16 0x6420429692b3b963b940b3406340324064b990b663b4936442b0b460b2606340))).map Grid.toRows)
private def box27034_10_gram198_run0 : Option (Grid 12) := box27034_10_gram198_run0Rows.map Grid.ofRows
private theorem box27034_10_gram198_run0_eq : (box27034_10_gram196_right.bind (run row27034Orientation.signs 16 0x6420429692b3b963b940b3406340324064b990b663b4936442b0b460b2606340)) = box27034_10_gram198_run0 := by decide +kernel

private theorem box27034_10_gram198_run : box27034_10_gram196_right.bind (run row27034Orientation.signs 16 0x6420429692b3b963b940b3406340324064b990b663b4936442b0b460b2606340) = box27034_10_gram198_run0 :=
  box27034_10_gram198_run0_eq

def box27034_10_gram198 : Tree 12 := .close 16 0x6420429692b3b963b940b3406340324064b990b663b4936442b0b460b2606340
private theorem box27034_10_gram198_checked : box27034_10_gram198.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram196_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram198_run (by decide +kernel)

def box27034_10_gram196 : Tree 12 := .split 1 0xb410 0 6 (93197953583196) box27034_10_gram197 box27034_10_gram198
private theorem box27034_10_gram196_checked : box27034_10_gram196.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram195_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram196_run box27034_10_gram196_left_eq box27034_10_gram196_right_eq box27034_10_gram197_checked box27034_10_gram198_checked

private def box27034_10_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram195_right.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_10_gram199_run0 : Option (Grid 12) := box27034_10_gram199_run0Rows.map Grid.ofRows
private theorem box27034_10_gram199_run0_eq : (box27034_10_gram195_right.bind (run row27034Orientation.signs 1 0xb310)) = box27034_10_gram199_run0 := by decide +kernel

private theorem box27034_10_gram199_run : box27034_10_gram195_right.bind (run row27034Orientation.signs 1 0xb310) = box27034_10_gram199_run0 :=
  box27034_10_gram199_run0_eq

private def box27034_10_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram199_run0 0 0 0 6 (93197953583196) false).map Grid.toRows)
private def box27034_10_gram199_left : Option (Grid 12) := box27034_10_gram199_leftRows.map Grid.ofRows
private theorem box27034_10_gram199_left_eq : splitChild? row27034Orientation.signs box27034_10_gram199_run0 0 0 0 6 (93197953583196) false = box27034_10_gram199_left := by decide +kernel

private def box27034_10_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram199_run0 0 0 0 6 (93197953583196) true).map Grid.toRows)
private def box27034_10_gram199_right : Option (Grid 12) := box27034_10_gram199_rightRows.map Grid.ofRows
private theorem box27034_10_gram199_right_eq : splitChild? row27034Orientation.signs box27034_10_gram199_run0 0 0 0 6 (93197953583196) true = box27034_10_gram199_right := by decide +kernel

private def box27034_10_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram199_left.bind (run row27034Orientation.signs 1 0x61b0))).map Grid.toRows)
private def box27034_10_gram200_run0 : Option (Grid 12) := box27034_10_gram200_run0Rows.map Grid.ofRows
private theorem box27034_10_gram200_run0_eq : (box27034_10_gram199_left.bind (run row27034Orientation.signs 1 0x61b0)) = box27034_10_gram200_run0 := by decide +kernel

private theorem box27034_10_gram200_run : box27034_10_gram199_left.bind (run row27034Orientation.signs 1 0x61b0) = box27034_10_gram200_run0 :=
  box27034_10_gram200_run0_eq

private def box27034_10_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram200_run0 0 0 4 6 (-139059443395828) false).map Grid.toRows)
private def box27034_10_gram200_left : Option (Grid 12) := box27034_10_gram200_leftRows.map Grid.ofRows
private theorem box27034_10_gram200_left_eq : splitChild? row27034Orientation.signs box27034_10_gram200_run0 0 0 4 6 (-139059443395828) false = box27034_10_gram200_left := by decide +kernel

private def box27034_10_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram200_run0 0 0 4 6 (-139059443395828) true).map Grid.toRows)
private def box27034_10_gram200_right : Option (Grid 12) := box27034_10_gram200_rightRows.map Grid.ofRows
private theorem box27034_10_gram200_right_eq : splitChild? row27034Orientation.signs box27034_10_gram200_run0 0 0 4 6 (-139059443395828) true = box27034_10_gram200_right := by decide +kernel

private def box27034_10_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram200_left.bind (run row27034Orientation.signs 3 0x64b0b460b496))).map Grid.toRows)
private def box27034_10_gram201_run0 : Option (Grid 12) := box27034_10_gram201_run0Rows.map Grid.ofRows
private theorem box27034_10_gram201_run0_eq : (box27034_10_gram200_left.bind (run row27034Orientation.signs 3 0x64b0b460b496)) = box27034_10_gram201_run0 := by decide +kernel

private theorem box27034_10_gram201_run : box27034_10_gram200_left.bind (run row27034Orientation.signs 3 0x64b0b460b496) = box27034_10_gram201_run0 :=
  box27034_10_gram201_run0_eq

def box27034_10_gram201 : Tree 12 := .close 3 0x64b0b460b496
private theorem box27034_10_gram201_checked : box27034_10_gram201.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram200_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram201_run (by decide +kernel)

private def box27034_10_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram200_right.bind (run row27034Orientation.signs 6 0xb064b4636340631061436340))).map Grid.toRows)
private def box27034_10_gram202_run0 : Option (Grid 12) := box27034_10_gram202_run0Rows.map Grid.ofRows
private theorem box27034_10_gram202_run0_eq : (box27034_10_gram200_right.bind (run row27034Orientation.signs 6 0xb064b4636340631061436340)) = box27034_10_gram202_run0 := by decide +kernel

private theorem box27034_10_gram202_run : box27034_10_gram200_right.bind (run row27034Orientation.signs 6 0xb064b4636340631061436340) = box27034_10_gram202_run0 :=
  box27034_10_gram202_run0_eq

def box27034_10_gram202 : Tree 12 := .close 6 0xb064b4636340631061436340
private theorem box27034_10_gram202_checked : box27034_10_gram202.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram200_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram202_run (by decide +kernel)

def box27034_10_gram200 : Tree 12 := .split 1 0x61b0 4 6 (-139059443395828) box27034_10_gram201 box27034_10_gram202
private theorem box27034_10_gram200_checked : box27034_10_gram200.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram199_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram200_run box27034_10_gram200_left_eq box27034_10_gram200_right_eq box27034_10_gram201_checked box27034_10_gram202_checked

private def box27034_10_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram199_right.bind (run row27034Orientation.signs 3 0x631061406120))).map Grid.toRows)
private def box27034_10_gram203_run0 : Option (Grid 12) := box27034_10_gram203_run0Rows.map Grid.ofRows
private theorem box27034_10_gram203_run0_eq : (box27034_10_gram199_right.bind (run row27034Orientation.signs 3 0x631061406120)) = box27034_10_gram203_run0 := by decide +kernel

private theorem box27034_10_gram203_run : box27034_10_gram199_right.bind (run row27034Orientation.signs 3 0x631061406120) = box27034_10_gram203_run0 :=
  box27034_10_gram203_run0_eq

private def box27034_10_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram203_run0 0 0 4 6 (-139059443395828) false).map Grid.toRows)
private def box27034_10_gram203_left : Option (Grid 12) := box27034_10_gram203_leftRows.map Grid.ofRows
private theorem box27034_10_gram203_left_eq : splitChild? row27034Orientation.signs box27034_10_gram203_run0 0 0 4 6 (-139059443395828) false = box27034_10_gram203_left := by decide +kernel

private def box27034_10_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram203_run0 0 0 4 6 (-139059443395828) true).map Grid.toRows)
private def box27034_10_gram203_right : Option (Grid 12) := box27034_10_gram203_rightRows.map Grid.ofRows
private theorem box27034_10_gram203_right_eq : splitChild? row27034Orientation.signs box27034_10_gram203_run0 0 0 4 6 (-139059443395828) true = box27034_10_gram203_right := by decide +kernel

private def box27034_10_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram203_left.bind (run row27034Orientation.signs 11 0x9064904364b0b46090b6b9649364b4636340b4966394))).map Grid.toRows)
private def box27034_10_gram204_run0 : Option (Grid 12) := box27034_10_gram204_run0Rows.map Grid.ofRows
private theorem box27034_10_gram204_run0_eq : (box27034_10_gram203_left.bind (run row27034Orientation.signs 11 0x9064904364b0b46090b6b9649364b4636340b4966394)) = box27034_10_gram204_run0 := by decide +kernel

private theorem box27034_10_gram204_run : box27034_10_gram203_left.bind (run row27034Orientation.signs 11 0x9064904364b0b46090b6b9649364b4636340b4966394) = box27034_10_gram204_run0 :=
  box27034_10_gram204_run0_eq

def box27034_10_gram204 : Tree 12 := .close 11 0x9064904364b0b46090b6b9649364b4636340b4966394
private theorem box27034_10_gram204_checked : box27034_10_gram204.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram203_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram204_run (by decide +kernel)

private def box27034_10_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram203_right.bind (run row27034Orientation.signs 9 0x9064904364b0b46090b6b9649364b4636340))).map Grid.toRows)
private def box27034_10_gram205_run0 : Option (Grid 12) := box27034_10_gram205_run0Rows.map Grid.ofRows
private theorem box27034_10_gram205_run0_eq : (box27034_10_gram203_right.bind (run row27034Orientation.signs 9 0x9064904364b0b46090b6b9649364b4636340)) = box27034_10_gram205_run0 := by decide +kernel

private theorem box27034_10_gram205_run : box27034_10_gram203_right.bind (run row27034Orientation.signs 9 0x9064904364b0b46090b6b9649364b4636340) = box27034_10_gram205_run0 :=
  box27034_10_gram205_run0_eq

def box27034_10_gram205 : Tree 12 := .close 9 0x9064904364b0b46090b6b9649364b4636340
private theorem box27034_10_gram205_checked : box27034_10_gram205.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram203_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram205_run (by decide +kernel)

def box27034_10_gram203 : Tree 12 := .split 3 0x631061406120 4 6 (-139059443395828) box27034_10_gram204 box27034_10_gram205
private theorem box27034_10_gram203_checked : box27034_10_gram203.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram199_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram203_run box27034_10_gram203_left_eq box27034_10_gram203_right_eq box27034_10_gram204_checked box27034_10_gram205_checked

def box27034_10_gram199 : Tree 12 := .split 1 0xb310 0 6 (93197953583196) box27034_10_gram200 box27034_10_gram203
private theorem box27034_10_gram199_checked : box27034_10_gram199.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram195_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram199_run box27034_10_gram199_left_eq box27034_10_gram199_right_eq box27034_10_gram200_checked box27034_10_gram203_checked

def box27034_10_gram195 : Tree 12 := .split 0 0x0 0 11 (90626253487275) box27034_10_gram196 box27034_10_gram199
private theorem box27034_10_gram195_checked : box27034_10_gram195.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram179_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram195_run box27034_10_gram195_left_eq box27034_10_gram195_right_eq box27034_10_gram196_checked box27034_10_gram199_checked

def box27034_10_gram179 : Tree 12 := .split 0 0x0 4 6 (-161990188302143) box27034_10_gram180 box27034_10_gram195
private theorem box27034_10_gram179_checked : box27034_10_gram179.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram157_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram179_run box27034_10_gram179_left_eq box27034_10_gram179_right_eq box27034_10_gram180_checked box27034_10_gram195_checked

def box27034_10_gram157 : Tree 12 := .split 0 0x0 0 6 (70267208676881) box27034_10_gram158 box27034_10_gram179
private theorem box27034_10_gram157_checked : box27034_10_gram157.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram135_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram157_run box27034_10_gram157_left_eq box27034_10_gram157_right_eq box27034_10_gram158_checked box27034_10_gram179_checked

def box27034_10_gram135 : Tree 12 := .split 2 0xb4966394 0 11 (67181168561775) box27034_10_gram136 box27034_10_gram157
private theorem box27034_10_gram135_checked : box27034_10_gram135.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram134_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram135_run box27034_10_gram135_left_eq box27034_10_gram135_right_eq box27034_10_gram136_checked box27034_10_gram157_checked

private theorem box27034_10_gram206_run : box27034_10_gram134_right.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram134_right :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram134_right

private def box27034_10_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram134_right 0 0 0 11 (67181168561775) false).map Grid.toRows)
private def box27034_10_gram206_left : Option (Grid 12) := box27034_10_gram206_leftRows.map Grid.ofRows
private theorem box27034_10_gram206_left_eq : splitChild? row27034Orientation.signs box27034_10_gram134_right 0 0 0 11 (67181168561775) false = box27034_10_gram206_left := by decide +kernel

private def box27034_10_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram134_right 0 0 0 11 (67181168561775) true).map Grid.toRows)
private def box27034_10_gram206_right : Option (Grid 12) := box27034_10_gram206_rightRows.map Grid.ofRows
private theorem box27034_10_gram206_right_eq : splitChild? row27034Orientation.signs box27034_10_gram134_right 0 0 0 11 (67181168561775) true = box27034_10_gram206_right := by decide +kernel

private def box27034_10_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram206_left.bind (run row27034Orientation.signs 2 0xb430b310))).map Grid.toRows)
private def box27034_10_gram207_run0 : Option (Grid 12) := box27034_10_gram207_run0Rows.map Grid.ofRows
private theorem box27034_10_gram207_run0_eq : (box27034_10_gram206_left.bind (run row27034Orientation.signs 2 0xb430b310)) = box27034_10_gram207_run0 := by decide +kernel

private theorem box27034_10_gram207_run : box27034_10_gram206_left.bind (run row27034Orientation.signs 2 0xb430b310) = box27034_10_gram207_run0 :=
  box27034_10_gram207_run0_eq

private def box27034_10_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram207_run0 0 0 0 6 (70267208676881) false).map Grid.toRows)
private def box27034_10_gram207_left : Option (Grid 12) := box27034_10_gram207_leftRows.map Grid.ofRows
private theorem box27034_10_gram207_left_eq : splitChild? row27034Orientation.signs box27034_10_gram207_run0 0 0 0 6 (70267208676881) false = box27034_10_gram207_left := by decide +kernel

private def box27034_10_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram207_run0 0 0 0 6 (70267208676881) true).map Grid.toRows)
private def box27034_10_gram207_right : Option (Grid 12) := box27034_10_gram207_rightRows.map Grid.ofRows
private theorem box27034_10_gram207_right_eq : splitChild? row27034Orientation.signs box27034_10_gram207_run0 0 0 0 6 (70267208676881) true = box27034_10_gram207_right := by decide +kernel

private def box27034_10_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram207_left.bind (run row27034Orientation.signs 15 0x40b5504154b0b460b41050b1b16061406143634063106143634061406320))).map Grid.toRows)
private def box27034_10_gram208_run0 : Option (Grid 12) := box27034_10_gram208_run0Rows.map Grid.ofRows
private theorem box27034_10_gram208_run0_eq : (box27034_10_gram207_left.bind (run row27034Orientation.signs 15 0x40b5504154b0b460b41050b1b16061406143634063106143634061406320)) = box27034_10_gram208_run0 := by decide +kernel

private theorem box27034_10_gram208_run : box27034_10_gram207_left.bind (run row27034Orientation.signs 15 0x40b5504154b0b460b41050b1b16061406143634063106143634061406320) = box27034_10_gram208_run0 :=
  box27034_10_gram208_run0_eq

def box27034_10_gram208 : Tree 12 := .close 15 0x40b5504154b0b460b41050b1b16061406143634063106143634061406320
private theorem box27034_10_gram208_checked : box27034_10_gram208.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram207_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram208_run (by decide +kernel)

private def box27034_10_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram207_right.bind (run row27034Orientation.signs 2 0x61406320))).map Grid.toRows)
private def box27034_10_gram209_run0 : Option (Grid 12) := box27034_10_gram209_run0Rows.map Grid.ofRows
private theorem box27034_10_gram209_run0_eq : (box27034_10_gram207_right.bind (run row27034Orientation.signs 2 0x61406320)) = box27034_10_gram209_run0 := by decide +kernel

private theorem box27034_10_gram209_run : box27034_10_gram207_right.bind (run row27034Orientation.signs 2 0x61406320) = box27034_10_gram209_run0 :=
  box27034_10_gram209_run0_eq

private def box27034_10_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram209_run0 0 0 4 6 (-70267208676881) false).map Grid.toRows)
private def box27034_10_gram209_left : Option (Grid 12) := box27034_10_gram209_leftRows.map Grid.ofRows
private theorem box27034_10_gram209_left_eq : splitChild? row27034Orientation.signs box27034_10_gram209_run0 0 0 4 6 (-70267208676881) false = box27034_10_gram209_left := by decide +kernel

private def box27034_10_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram209_run0 0 0 4 6 (-70267208676881) true).map Grid.toRows)
private def box27034_10_gram209_right : Option (Grid 12) := box27034_10_gram209_rightRows.map Grid.ofRows
private theorem box27034_10_gram209_right_eq : splitChild? row27034Orientation.signs box27034_10_gram209_run0 0 0 4 6 (-70267208676881) true = box27034_10_gram209_right := by decide +kernel

private def box27034_10_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram209_left.bind (run row27034Orientation.signs 2 0x93646340))).map Grid.toRows)
private def box27034_10_gram210_run0 : Option (Grid 12) := box27034_10_gram210_run0Rows.map Grid.ofRows
private theorem box27034_10_gram210_run0_eq : (box27034_10_gram209_left.bind (run row27034Orientation.signs 2 0x93646340)) = box27034_10_gram210_run0 := by decide +kernel

private theorem box27034_10_gram210_run : box27034_10_gram209_left.bind (run row27034Orientation.signs 2 0x93646340) = box27034_10_gram210_run0 :=
  box27034_10_gram210_run0_eq

private def box27034_10_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram210_run0 0 0 0 11 (43736083636275) false).map Grid.toRows)
private def box27034_10_gram210_left : Option (Grid 12) := box27034_10_gram210_leftRows.map Grid.ofRows
private theorem box27034_10_gram210_left_eq : splitChild? row27034Orientation.signs box27034_10_gram210_run0 0 0 0 11 (43736083636275) false = box27034_10_gram210_left := by decide +kernel

private def box27034_10_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram210_run0 0 0 0 11 (43736083636275) true).map Grid.toRows)
private def box27034_10_gram210_right : Option (Grid 12) := box27034_10_gram210_rightRows.map Grid.ofRows
private theorem box27034_10_gram210_right_eq : splitChild? row27034Orientation.signs box27034_10_gram210_run0 0 0 0 11 (43736083636275) true = box27034_10_gram210_right := by decide +kernel

private def box27034_10_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram210_left.bind (run row27034Orientation.signs 18 0xb460b4506420429692b3504154b042b0936450b132b0b340b14063b4b964b460b260b410))).map Grid.toRows)
private def box27034_10_gram211_run0 : Option (Grid 12) := box27034_10_gram211_run0Rows.map Grid.ofRows
private theorem box27034_10_gram211_run0_eq : (box27034_10_gram210_left.bind (run row27034Orientation.signs 18 0xb460b4506420429692b3504154b042b0936450b132b0b340b14063b4b964b460b260b410)) = box27034_10_gram211_run0 := by decide +kernel

private theorem box27034_10_gram211_run : box27034_10_gram210_left.bind (run row27034Orientation.signs 18 0xb460b4506420429692b3504154b042b0936450b132b0b340b14063b4b964b460b260b410) = box27034_10_gram211_run0 :=
  box27034_10_gram211_run0_eq

def box27034_10_gram211 : Tree 12 := .close 18 0xb460b4506420429692b3504154b042b0936450b132b0b340b14063b4b964b460b260b410
private theorem box27034_10_gram211_checked : box27034_10_gram211.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram210_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram211_run (by decide +kernel)

private def box27034_10_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram210_right.bind (run row27034Orientation.signs 23 0xb094b964b06490649062604264b042b0b4505410429692b350b350b132b0b340b14093b4b964b460b260b430b410))).map Grid.toRows)
private def box27034_10_gram212_run0 : Option (Grid 12) := box27034_10_gram212_run0Rows.map Grid.ofRows
private theorem box27034_10_gram212_run0_eq : (box27034_10_gram210_right.bind (run row27034Orientation.signs 23 0xb094b964b06490649062604264b042b0b4505410429692b350b350b132b0b340b14093b4b964b460b260b430b410)) = box27034_10_gram212_run0 := by decide +kernel

private theorem box27034_10_gram212_run : box27034_10_gram210_right.bind (run row27034Orientation.signs 23 0xb094b964b06490649062604264b042b0b4505410429692b350b350b132b0b340b14093b4b964b460b260b430b410) = box27034_10_gram212_run0 :=
  box27034_10_gram212_run0_eq

def box27034_10_gram212 : Tree 12 := .close 23 0xb094b964b06490649062604264b042b0b4505410429692b350b350b132b0b340b14093b4b964b460b260b430b410
private theorem box27034_10_gram212_checked : box27034_10_gram212.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram210_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram212_run (by decide +kernel)

def box27034_10_gram210 : Tree 12 := .split 2 0x93646340 0 11 (43736083636275) box27034_10_gram211 box27034_10_gram212
private theorem box27034_10_gram210_checked : box27034_10_gram210.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram209_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram210_run box27034_10_gram210_left_eq box27034_10_gram210_right_eq box27034_10_gram211_checked box27034_10_gram212_checked

private def box27034_10_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram209_right.bind (run row27034Orientation.signs 15 0x503153b0b34050b4b04350b1b460b1606140b46361436340631061436340))).map Grid.toRows)
private def box27034_10_gram213_run0 : Option (Grid 12) := box27034_10_gram213_run0Rows.map Grid.ofRows
private theorem box27034_10_gram213_run0_eq : (box27034_10_gram209_right.bind (run row27034Orientation.signs 15 0x503153b0b34050b4b04350b1b460b1606140b46361436340631061436340)) = box27034_10_gram213_run0 := by decide +kernel

private theorem box27034_10_gram213_run : box27034_10_gram209_right.bind (run row27034Orientation.signs 15 0x503153b0b34050b4b04350b1b460b1606140b46361436340631061436340) = box27034_10_gram213_run0 :=
  box27034_10_gram213_run0_eq

def box27034_10_gram213 : Tree 12 := .close 15 0x503153b0b34050b4b04350b1b460b1606140b46361436340631061436340
private theorem box27034_10_gram213_checked : box27034_10_gram213.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram209_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram213_run (by decide +kernel)

def box27034_10_gram209 : Tree 12 := .split 2 0x61406320 4 6 (-70267208676881) box27034_10_gram210 box27034_10_gram213
private theorem box27034_10_gram209_checked : box27034_10_gram209.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram207_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram209_run box27034_10_gram209_left_eq box27034_10_gram209_right_eq box27034_10_gram210_checked box27034_10_gram213_checked

def box27034_10_gram207 : Tree 12 := .split 2 0xb430b310 0 6 (70267208676881) box27034_10_gram208 box27034_10_gram209
private theorem box27034_10_gram207_checked : box27034_10_gram207.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram206_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram207_run box27034_10_gram207_left_eq box27034_10_gram207_right_eq box27034_10_gram208_checked box27034_10_gram209_checked

private def box27034_10_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram206_right.bind (run row27034Orientation.signs 1 0xb430))).map Grid.toRows)
private def box27034_10_gram214_run0 : Option (Grid 12) := box27034_10_gram214_run0Rows.map Grid.ofRows
private theorem box27034_10_gram214_run0_eq : (box27034_10_gram206_right.bind (run row27034Orientation.signs 1 0xb430)) = box27034_10_gram214_run0 := by decide +kernel

private theorem box27034_10_gram214_run : box27034_10_gram206_right.bind (run row27034Orientation.signs 1 0xb430) = box27034_10_gram214_run0 :=
  box27034_10_gram214_run0_eq

private def box27034_10_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram214_run0 0 0 0 6 (70267208676881) false).map Grid.toRows)
private def box27034_10_gram214_left : Option (Grid 12) := box27034_10_gram214_leftRows.map Grid.ofRows
private theorem box27034_10_gram214_left_eq : splitChild? row27034Orientation.signs box27034_10_gram214_run0 0 0 0 6 (70267208676881) false = box27034_10_gram214_left := by decide +kernel

private def box27034_10_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram214_run0 0 0 0 6 (70267208676881) true).map Grid.toRows)
private def box27034_10_gram214_right : Option (Grid 12) := box27034_10_gram214_rightRows.map Grid.ofRows
private theorem box27034_10_gram214_right_eq : splitChild? row27034Orientation.signs box27034_10_gram214_run0 0 0 0 6 (70267208676881) true = box27034_10_gram214_right := by decide +kernel

private def box27034_10_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram214_left.bind (run row27034Orientation.signs 13 0xb064b043b460b410b16061406143634063106143634061406320))).map Grid.toRows)
private def box27034_10_gram215_run0 : Option (Grid 12) := box27034_10_gram215_run0Rows.map Grid.ofRows
private theorem box27034_10_gram215_run0_eq : (box27034_10_gram214_left.bind (run row27034Orientation.signs 13 0xb064b043b460b410b16061406143634063106143634061406320)) = box27034_10_gram215_run0 := by decide +kernel

private theorem box27034_10_gram215_run : box27034_10_gram214_left.bind (run row27034Orientation.signs 13 0xb064b043b460b410b16061406143634063106143634061406320) = box27034_10_gram215_run0 :=
  box27034_10_gram215_run0_eq

def box27034_10_gram215 : Tree 12 := .close 13 0xb064b043b460b410b16061406143634063106143634061406320
private theorem box27034_10_gram215_checked : box27034_10_gram215.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram214_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram215_run (by decide +kernel)

private def box27034_10_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram214_right.bind (run row27034Orientation.signs 1 0x6320))).map Grid.toRows)
private def box27034_10_gram216_run0 : Option (Grid 12) := box27034_10_gram216_run0Rows.map Grid.ofRows
private theorem box27034_10_gram216_run0_eq : (box27034_10_gram214_right.bind (run row27034Orientation.signs 1 0x6320)) = box27034_10_gram216_run0 := by decide +kernel

private theorem box27034_10_gram216_run : box27034_10_gram214_right.bind (run row27034Orientation.signs 1 0x6320) = box27034_10_gram216_run0 :=
  box27034_10_gram216_run0_eq

private def box27034_10_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram216_run0 0 0 4 6 (-70267208676881) false).map Grid.toRows)
private def box27034_10_gram216_left : Option (Grid 12) := box27034_10_gram216_leftRows.map Grid.ofRows
private theorem box27034_10_gram216_left_eq : splitChild? row27034Orientation.signs box27034_10_gram216_run0 0 0 4 6 (-70267208676881) false = box27034_10_gram216_left := by decide +kernel

private def box27034_10_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram216_run0 0 0 4 6 (-70267208676881) true).map Grid.toRows)
private def box27034_10_gram216_right : Option (Grid 12) := box27034_10_gram216_rightRows.map Grid.ofRows
private theorem box27034_10_gram216_right_eq : splitChild? row27034Orientation.signs box27034_10_gram216_run0 0 0 4 6 (-70267208676881) true = box27034_10_gram216_right := by decide +kernel

private theorem box27034_10_gram217_run : box27034_10_gram216_left.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram216_left :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram216_left

private def box27034_10_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram216_left 0 0 0 11 (90626253487275) false).map Grid.toRows)
private def box27034_10_gram217_left : Option (Grid 12) := box27034_10_gram217_leftRows.map Grid.ofRows
private theorem box27034_10_gram217_left_eq : splitChild? row27034Orientation.signs box27034_10_gram216_left 0 0 0 11 (90626253487275) false = box27034_10_gram217_left := by decide +kernel

private def box27034_10_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram216_left 0 0 0 11 (90626253487275) true).map Grid.toRows)
private def box27034_10_gram217_right : Option (Grid 12) := box27034_10_gram217_rightRows.map Grid.ofRows
private theorem box27034_10_gram217_right_eq : splitChild? row27034Orientation.signs box27034_10_gram216_left 0 0 0 11 (90626253487275) true = box27034_10_gram217_right := by decide +kernel

private def box27034_10_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram217_left.bind (run row27034Orientation.signs 3 0xb430b410b310))).map Grid.toRows)
private def box27034_10_gram218_run0 : Option (Grid 12) := box27034_10_gram218_run0Rows.map Grid.ofRows
private theorem box27034_10_gram218_run0_eq : (box27034_10_gram217_left.bind (run row27034Orientation.signs 3 0xb430b410b310)) = box27034_10_gram218_run0 := by decide +kernel

private theorem box27034_10_gram218_run : box27034_10_gram217_left.bind (run row27034Orientation.signs 3 0xb430b410b310) = box27034_10_gram218_run0 :=
  box27034_10_gram218_run0_eq

private def box27034_10_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram218_run0 0 0 0 6 (93197953583196) false).map Grid.toRows)
private def box27034_10_gram218_left : Option (Grid 12) := box27034_10_gram218_leftRows.map Grid.ofRows
private theorem box27034_10_gram218_left_eq : splitChild? row27034Orientation.signs box27034_10_gram218_run0 0 0 0 6 (93197953583196) false = box27034_10_gram218_left := by decide +kernel

private def box27034_10_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram218_run0 0 0 0 6 (93197953583196) true).map Grid.toRows)
private def box27034_10_gram218_right : Option (Grid 12) := box27034_10_gram218_rightRows.map Grid.ofRows
private theorem box27034_10_gram218_right_eq : splitChild? row27034Orientation.signs box27034_10_gram218_run0 0 0 0 6 (93197953583196) true = box27034_10_gram218_right := by decide +kernel

private def box27034_10_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram218_left.bind (run row27034Orientation.signs 2 0xb064b460))).map Grid.toRows)
private def box27034_10_gram219_run0 : Option (Grid 12) := box27034_10_gram219_run0Rows.map Grid.ofRows
private theorem box27034_10_gram219_run0_eq : (box27034_10_gram218_left.bind (run row27034Orientation.signs 2 0xb064b460)) = box27034_10_gram219_run0 := by decide +kernel

private theorem box27034_10_gram219_run : box27034_10_gram218_left.bind (run row27034Orientation.signs 2 0xb064b460) = box27034_10_gram219_run0 :=
  box27034_10_gram219_run0_eq

def box27034_10_gram219 : Tree 12 := .close 2 0xb064b460
private theorem box27034_10_gram219_checked : box27034_10_gram219.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram218_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram219_run (by decide +kernel)

private def box27034_10_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram218_right.bind (run row27034Orientation.signs 11 0x4296926464b042b0b460b4636340631061b0b2606120))).map Grid.toRows)
private def box27034_10_gram220_run0 : Option (Grid 12) := box27034_10_gram220_run0Rows.map Grid.ofRows
private theorem box27034_10_gram220_run0_eq : (box27034_10_gram218_right.bind (run row27034Orientation.signs 11 0x4296926464b042b0b460b4636340631061b0b2606120)) = box27034_10_gram220_run0 := by decide +kernel

private theorem box27034_10_gram220_run : box27034_10_gram218_right.bind (run row27034Orientation.signs 11 0x4296926464b042b0b460b4636340631061b0b2606120) = box27034_10_gram220_run0 :=
  box27034_10_gram220_run0_eq

def box27034_10_gram220 : Tree 12 := .close 11 0x4296926464b042b0b460b4636340631061b0b2606120
private theorem box27034_10_gram220_checked : box27034_10_gram220.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram218_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram220_run (by decide +kernel)

def box27034_10_gram218 : Tree 12 := .split 3 0xb430b410b310 0 6 (93197953583196) box27034_10_gram219 box27034_10_gram220
private theorem box27034_10_gram218_checked : box27034_10_gram218.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram217_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram218_run box27034_10_gram218_left_eq box27034_10_gram218_right_eq box27034_10_gram219_checked box27034_10_gram220_checked

private def box27034_10_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram217_right.bind (run row27034Orientation.signs 9 0x60b46054504165b064b054b0b460b430b410))).map Grid.toRows)
private def box27034_10_gram221_run0 : Option (Grid 12) := box27034_10_gram221_run0Rows.map Grid.ofRows
private theorem box27034_10_gram221_run0_eq : (box27034_10_gram217_right.bind (run row27034Orientation.signs 9 0x60b46054504165b064b054b0b460b430b410)) = box27034_10_gram221_run0 := by decide +kernel

private theorem box27034_10_gram221_run : box27034_10_gram217_right.bind (run row27034Orientation.signs 9 0x60b46054504165b064b054b0b460b430b410) = box27034_10_gram221_run0 :=
  box27034_10_gram221_run0_eq

def box27034_10_gram221 : Tree 12 := .close 9 0x60b46054504165b064b054b0b460b430b410
private theorem box27034_10_gram221_checked : box27034_10_gram221.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram217_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram221_run (by decide +kernel)

def box27034_10_gram217 : Tree 12 := .split 0 0x0 0 11 (90626253487275) box27034_10_gram218 box27034_10_gram221
private theorem box27034_10_gram217_checked : box27034_10_gram217.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram216_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram217_run box27034_10_gram217_left_eq box27034_10_gram217_right_eq box27034_10_gram218_checked box27034_10_gram221_checked

private def box27034_10_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram216_right.bind (run row27034Orientation.signs 6 0x643161b0b1406143b4606340))).map Grid.toRows)
private def box27034_10_gram222_run0 : Option (Grid 12) := box27034_10_gram222_run0Rows.map Grid.ofRows
private theorem box27034_10_gram222_run0_eq : (box27034_10_gram216_right.bind (run row27034Orientation.signs 6 0x643161b0b1406143b4606340)) = box27034_10_gram222_run0 := by decide +kernel

private theorem box27034_10_gram222_run : box27034_10_gram216_right.bind (run row27034Orientation.signs 6 0x643161b0b1406143b4606340) = box27034_10_gram222_run0 :=
  box27034_10_gram222_run0_eq

def box27034_10_gram222 : Tree 12 := .close 6 0x643161b0b1406143b4606340
private theorem box27034_10_gram222_checked : box27034_10_gram222.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram216_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram222_run (by decide +kernel)

def box27034_10_gram216 : Tree 12 := .split 1 0x6320 4 6 (-70267208676881) box27034_10_gram217 box27034_10_gram222
private theorem box27034_10_gram216_checked : box27034_10_gram216.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram214_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram216_run box27034_10_gram216_left_eq box27034_10_gram216_right_eq box27034_10_gram217_checked box27034_10_gram222_checked

def box27034_10_gram214 : Tree 12 := .split 1 0xb430 0 6 (70267208676881) box27034_10_gram215 box27034_10_gram216
private theorem box27034_10_gram214_checked : box27034_10_gram214.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram206_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram214_run box27034_10_gram214_left_eq box27034_10_gram214_right_eq box27034_10_gram215_checked box27034_10_gram216_checked

def box27034_10_gram206 : Tree 12 := .split 0 0x0 0 11 (67181168561775) box27034_10_gram207 box27034_10_gram214
private theorem box27034_10_gram206_checked : box27034_10_gram206.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram134_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram206_run box27034_10_gram206_left_eq box27034_10_gram206_right_eq box27034_10_gram207_checked box27034_10_gram214_checked

def box27034_10_gram134 : Tree 12 := .split 0 0x0 4 6 (-116128698489512) box27034_10_gram135 box27034_10_gram206
theorem box27034_10_gram134_checked : box27034_10_gram134.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram133_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram134_run box27034_10_gram134_left_eq box27034_10_gram134_right_eq box27034_10_gram135_checked box27034_10_gram206_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
