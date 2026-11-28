module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box15.Bounds

/-! # Gram checks for row 27034 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27034_15_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram255_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_15_gram256_run0 : Option (Grid 12) := box27034_15_gram256_run0Rows.map Grid.ofRows
private theorem box27034_15_gram256_run0_eq : (box27034_15_gram255_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_15_gram256_run0 := by decide +kernel

private theorem box27034_15_gram256_run : box27034_15_gram255_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_15_gram256_run0 :=
  box27034_15_gram256_run0_eq

private def box27034_15_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram256_run0 0 0 0 11 (70647831499352) false).map Grid.toRows)
private def box27034_15_gram256_left : Option (Grid 12) := box27034_15_gram256_leftRows.map Grid.ofRows
private theorem box27034_15_gram256_left_eq : splitChild? row27034Orientation.signs box27034_15_gram256_run0 0 0 0 11 (70647831499352) false = box27034_15_gram256_left := by decide +kernel

private def box27034_15_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram256_run0 0 0 0 11 (70647831499352) true).map Grid.toRows)
private def box27034_15_gram256_right : Option (Grid 12) := box27034_15_gram256_rightRows.map Grid.ofRows
private theorem box27034_15_gram256_right_eq : splitChild? row27034Orientation.signs box27034_15_gram256_run0 0 0 0 11 (70647831499352) true = box27034_15_gram256_right := by decide +kernel

private theorem box27034_15_gram257_run : box27034_15_gram256_left.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram256_left :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram256_left

private def box27034_15_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram256_left 0 0 0 6 (164743236225479) false).map Grid.toRows)
private def box27034_15_gram257_left : Option (Grid 12) := box27034_15_gram257_leftRows.map Grid.ofRows
private theorem box27034_15_gram257_left_eq : splitChild? row27034Orientation.signs box27034_15_gram256_left 0 0 0 6 (164743236225479) false = box27034_15_gram257_left := by decide +kernel

private def box27034_15_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram256_left 0 0 0 6 (164743236225479) true).map Grid.toRows)
private def box27034_15_gram257_right : Option (Grid 12) := box27034_15_gram257_rightRows.map Grid.ofRows
private theorem box27034_15_gram257_right_eq : splitChild? row27034Orientation.signs box27034_15_gram256_left 0 0 0 6 (164743236225479) true = box27034_15_gram257_right := by decide +kernel

private def box27034_15_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram257_left.bind (run row27034Orientation.signs 1 0x9062))).map Grid.toRows)
private def box27034_15_gram258_run0 : Option (Grid 12) := box27034_15_gram258_run0Rows.map Grid.ofRows
private theorem box27034_15_gram258_run0_eq : (box27034_15_gram257_left.bind (run row27034Orientation.signs 1 0x9062)) = box27034_15_gram258_run0 := by decide +kernel

private theorem box27034_15_gram258_run : box27034_15_gram257_left.bind (run row27034Orientation.signs 1 0x9062) = box27034_15_gram258_run0 :=
  box27034_15_gram258_run0_eq

private def box27034_15_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram258_run0 0 0 4 6 (-164743236225480) false).map Grid.toRows)
private def box27034_15_gram258_left : Option (Grid 12) := box27034_15_gram258_leftRows.map Grid.ofRows
private theorem box27034_15_gram258_left_eq : splitChild? row27034Orientation.signs box27034_15_gram258_run0 0 0 4 6 (-164743236225480) false = box27034_15_gram258_left := by decide +kernel

private def box27034_15_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram258_run0 0 0 4 6 (-164743236225480) true).map Grid.toRows)
private def box27034_15_gram258_right : Option (Grid 12) := box27034_15_gram258_rightRows.map Grid.ofRows
private theorem box27034_15_gram258_right_eq : splitChild? row27034Orientation.signs box27034_15_gram258_run0 0 0 4 6 (-164743236225480) true = box27034_15_gram258_right := by decide +kernel

private def box27034_15_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram258_left.bind (run row27034Orientation.signs 5 0x9364b496639442606340))).map Grid.toRows)
private def box27034_15_gram259_run0 : Option (Grid 12) := box27034_15_gram259_run0Rows.map Grid.ofRows
private theorem box27034_15_gram259_run0_eq : (box27034_15_gram258_left.bind (run row27034Orientation.signs 5 0x9364b496639442606340)) = box27034_15_gram259_run0 := by decide +kernel

private theorem box27034_15_gram259_run : box27034_15_gram258_left.bind (run row27034Orientation.signs 5 0x9364b496639442606340) = box27034_15_gram259_run0 :=
  box27034_15_gram259_run0_eq

private def box27034_15_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram259_run0 0 0 0 11 (47472660474338) false).map Grid.toRows)
private def box27034_15_gram259_left : Option (Grid 12) := box27034_15_gram259_leftRows.map Grid.ofRows
private theorem box27034_15_gram259_left_eq : splitChild? row27034Orientation.signs box27034_15_gram259_run0 0 0 0 11 (47472660474338) false = box27034_15_gram259_left := by decide +kernel

private def box27034_15_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram259_run0 0 0 0 11 (47472660474338) true).map Grid.toRows)
private def box27034_15_gram259_right : Option (Grid 12) := box27034_15_gram259_rightRows.map Grid.ofRows
private theorem box27034_15_gram259_right_eq : splitChild? row27034Orientation.signs box27034_15_gram259_run0 0 0 0 11 (47472660474338) true = box27034_15_gram259_right := by decide +kernel

private def box27034_15_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram259_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_15_gram260_run0 : Option (Grid 12) := box27034_15_gram260_run0Rows.map Grid.ofRows
private theorem box27034_15_gram260_run0_eq : (box27034_15_gram259_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_15_gram260_run0 := by decide +kernel

private theorem box27034_15_gram260_run : box27034_15_gram259_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_15_gram260_run0 :=
  box27034_15_gram260_run0_eq

private def box27034_15_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram260_run0 0 0 0 6 (142265425513499) false).map Grid.toRows)
private def box27034_15_gram260_left : Option (Grid 12) := box27034_15_gram260_leftRows.map Grid.ofRows
private theorem box27034_15_gram260_left_eq : splitChild? row27034Orientation.signs box27034_15_gram260_run0 0 0 0 6 (142265425513499) false = box27034_15_gram260_left := by decide +kernel

private def box27034_15_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram260_run0 0 0 0 6 (142265425513499) true).map Grid.toRows)
private def box27034_15_gram260_right : Option (Grid 12) := box27034_15_gram260_rightRows.map Grid.ofRows
private theorem box27034_15_gram260_right_eq : splitChild? row27034Orientation.signs box27034_15_gram260_run0 0 0 0 6 (142265425513499) true = box27034_15_gram260_right := by decide +kernel

private def box27034_15_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram260_left.bind (run row27034Orientation.signs 3 0x42b0b460b260))).map Grid.toRows)
private def box27034_15_gram261_run0 : Option (Grid 12) := box27034_15_gram261_run0Rows.map Grid.ofRows
private theorem box27034_15_gram261_run0_eq : (box27034_15_gram260_left.bind (run row27034Orientation.signs 3 0x42b0b460b260)) = box27034_15_gram261_run0 := by decide +kernel

private theorem box27034_15_gram261_run : box27034_15_gram260_left.bind (run row27034Orientation.signs 3 0x42b0b460b260) = box27034_15_gram261_run0 :=
  box27034_15_gram261_run0_eq

private def box27034_15_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram261_run0 0 0 4 6 (-187221046937460) false).map Grid.toRows)
private def box27034_15_gram261_left : Option (Grid 12) := box27034_15_gram261_leftRows.map Grid.ofRows
private theorem box27034_15_gram261_left_eq : splitChild? row27034Orientation.signs box27034_15_gram261_run0 0 0 4 6 (-187221046937460) false = box27034_15_gram261_left := by decide +kernel

private def box27034_15_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram261_run0 0 0 4 6 (-187221046937460) true).map Grid.toRows)
private def box27034_15_gram261_right : Option (Grid 12) := box27034_15_gram261_rightRows.map Grid.ofRows
private theorem box27034_15_gram261_right_eq : splitChild? row27034Orientation.signs box27034_15_gram261_run0 0 0 4 6 (-187221046937460) true = box27034_15_gram261_right := by decide +kernel

private def box27034_15_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram261_left.bind (run row27034Orientation.signs 7 0xb041b420429692b4b964b4604260))).map Grid.toRows)
private def box27034_15_gram262_run0 : Option (Grid 12) := box27034_15_gram262_run0Rows.map Grid.ofRows
private theorem box27034_15_gram262_run0_eq : (box27034_15_gram261_left.bind (run row27034Orientation.signs 7 0xb041b420429692b4b964b4604260)) = box27034_15_gram262_run0 := by decide +kernel

private theorem box27034_15_gram262_run : box27034_15_gram261_left.bind (run row27034Orientation.signs 7 0xb041b420429692b4b964b4604260) = box27034_15_gram262_run0 :=
  box27034_15_gram262_run0_eq

def box27034_15_gram262 : Tree 12 := .close 7 0xb041b420429692b4b964b4604260
private theorem box27034_15_gram262_checked : box27034_15_gram262.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram261_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram262_run (by decide +kernel)

private def box27034_15_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram261_right.bind (run row27034Orientation.signs 6 0x429692b092b690b4b9649063))).map Grid.toRows)
private def box27034_15_gram263_run0 : Option (Grid 12) := box27034_15_gram263_run0Rows.map Grid.ofRows
private theorem box27034_15_gram263_run0_eq : (box27034_15_gram261_right.bind (run row27034Orientation.signs 6 0x429692b092b690b4b9649063)) = box27034_15_gram263_run0 := by decide +kernel

private theorem box27034_15_gram263_run : box27034_15_gram261_right.bind (run row27034Orientation.signs 6 0x429692b092b690b4b9649063) = box27034_15_gram263_run0 :=
  box27034_15_gram263_run0_eq

def box27034_15_gram263 : Tree 12 := .close 6 0x429692b092b690b4b9649063
private theorem box27034_15_gram263_checked : box27034_15_gram263.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram261_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram263_run (by decide +kernel)

def box27034_15_gram261 : Tree 12 := .split 3 0x42b0b460b260 4 6 (-187221046937460) box27034_15_gram262 box27034_15_gram263
private theorem box27034_15_gram261_checked : box27034_15_gram261.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram260_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram261_run box27034_15_gram261_left_eq box27034_15_gram261_right_eq box27034_15_gram262_checked box27034_15_gram263_checked

private def box27034_15_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram260_right.bind (run row27034Orientation.signs 9 0xb940906292b092b690b4b9649063b460b260))).map Grid.toRows)
private def box27034_15_gram264_run0 : Option (Grid 12) := box27034_15_gram264_run0Rows.map Grid.ofRows
private theorem box27034_15_gram264_run0_eq : (box27034_15_gram260_right.bind (run row27034Orientation.signs 9 0xb940906292b092b690b4b9649063b460b260)) = box27034_15_gram264_run0 := by decide +kernel

private theorem box27034_15_gram264_run : box27034_15_gram260_right.bind (run row27034Orientation.signs 9 0xb940906292b092b690b4b9649063b460b260) = box27034_15_gram264_run0 :=
  box27034_15_gram264_run0_eq

def box27034_15_gram264 : Tree 12 := .close 9 0xb940906292b092b690b4b9649063b460b260
private theorem box27034_15_gram264_checked : box27034_15_gram264.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram260_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram264_run (by decide +kernel)

def box27034_15_gram260 : Tree 12 := .split 1 0xb410 0 6 (142265425513499) box27034_15_gram261 box27034_15_gram264
private theorem box27034_15_gram260_checked : box27034_15_gram260.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram259_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram260_run box27034_15_gram260_left_eq box27034_15_gram260_right_eq box27034_15_gram261_checked box27034_15_gram264_checked

private def box27034_15_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram259_right.bind (run row27034Orientation.signs 3 0xb310b140b410))).map Grid.toRows)
private def box27034_15_gram265_run0 : Option (Grid 12) := box27034_15_gram265_run0Rows.map Grid.ofRows
private theorem box27034_15_gram265_run0_eq : (box27034_15_gram259_right.bind (run row27034Orientation.signs 3 0xb310b140b410)) = box27034_15_gram265_run0 := by decide +kernel

private theorem box27034_15_gram265_run : box27034_15_gram259_right.bind (run row27034Orientation.signs 3 0xb310b140b410) = box27034_15_gram265_run0 :=
  box27034_15_gram265_run0_eq

private def box27034_15_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram265_run0 0 0 0 6 (142265425513499) false).map Grid.toRows)
private def box27034_15_gram265_left : Option (Grid 12) := box27034_15_gram265_leftRows.map Grid.ofRows
private theorem box27034_15_gram265_left_eq : splitChild? row27034Orientation.signs box27034_15_gram265_run0 0 0 0 6 (142265425513499) false = box27034_15_gram265_left := by decide +kernel

private def box27034_15_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram265_run0 0 0 0 6 (142265425513499) true).map Grid.toRows)
private def box27034_15_gram265_right : Option (Grid 12) := box27034_15_gram265_rightRows.map Grid.ofRows
private theorem box27034_15_gram265_right_eq : splitChild? row27034Orientation.signs box27034_15_gram265_run0 0 0 0 6 (142265425513499) true = box27034_15_gram265_right := by decide +kernel

private def box27034_15_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram265_left.bind (run row27034Orientation.signs 8 0x90b6b96332109062423142b021b0b260))).map Grid.toRows)
private def box27034_15_gram266_run0 : Option (Grid 12) := box27034_15_gram266_run0Rows.map Grid.ofRows
private theorem box27034_15_gram266_run0_eq : (box27034_15_gram265_left.bind (run row27034Orientation.signs 8 0x90b6b96332109062423142b021b0b260)) = box27034_15_gram266_run0 := by decide +kernel

private theorem box27034_15_gram266_run : box27034_15_gram265_left.bind (run row27034Orientation.signs 8 0x90b6b96332109062423142b021b0b260) = box27034_15_gram266_run0 :=
  box27034_15_gram266_run0_eq

private def box27034_15_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram266_run0 0 0 4 6 (-187221046937460) false).map Grid.toRows)
private def box27034_15_gram266_left : Option (Grid 12) := box27034_15_gram266_leftRows.map Grid.ofRows
private theorem box27034_15_gram266_left_eq : splitChild? row27034Orientation.signs box27034_15_gram266_run0 0 0 4 6 (-187221046937460) false = box27034_15_gram266_left := by decide +kernel

private def box27034_15_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram266_run0 0 0 4 6 (-187221046937460) true).map Grid.toRows)
private def box27034_15_gram266_right : Option (Grid 12) := box27034_15_gram266_rightRows.map Grid.ofRows
private theorem box27034_15_gram266_right_eq : splitChild? row27034Orientation.signs box27034_15_gram266_run0 0 0 4 6 (-187221046937460) true = box27034_15_gram266_right := by decide +kernel

private def box27034_15_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram266_left.bind (run row27034Orientation.signs 9 0x3194916292b021b0b14090b4b964b4606140))).map Grid.toRows)
private def box27034_15_gram267_run0 : Option (Grid 12) := box27034_15_gram267_run0Rows.map Grid.ofRows
private theorem box27034_15_gram267_run0_eq : (box27034_15_gram266_left.bind (run row27034Orientation.signs 9 0x3194916292b021b0b14090b4b964b4606140)) = box27034_15_gram267_run0 := by decide +kernel

private theorem box27034_15_gram267_run : box27034_15_gram266_left.bind (run row27034Orientation.signs 9 0x3194916292b021b0b14090b4b964b4606140) = box27034_15_gram267_run0 :=
  box27034_15_gram267_run0_eq

def box27034_15_gram267 : Tree 12 := .close 9 0x3194916292b021b0b14090b4b964b4606140
private theorem box27034_15_gram267_checked : box27034_15_gram267.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram266_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram267_run (by decide +kernel)

private def box27034_15_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram266_right.bind (run row27034Orientation.signs 10 0x32404296329692b492b3b9639364b46042606340))).map Grid.toRows)
private def box27034_15_gram268_run0 : Option (Grid 12) := box27034_15_gram268_run0Rows.map Grid.ofRows
private theorem box27034_15_gram268_run0_eq : (box27034_15_gram266_right.bind (run row27034Orientation.signs 10 0x32404296329692b492b3b9639364b46042606340)) = box27034_15_gram268_run0 := by decide +kernel

private theorem box27034_15_gram268_run : box27034_15_gram266_right.bind (run row27034Orientation.signs 10 0x32404296329692b492b3b9639364b46042606340) = box27034_15_gram268_run0 :=
  box27034_15_gram268_run0_eq

def box27034_15_gram268 : Tree 12 := .close 10 0x32404296329692b492b3b9639364b46042606340
private theorem box27034_15_gram268_checked : box27034_15_gram268.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram266_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram268_run (by decide +kernel)

def box27034_15_gram266 : Tree 12 := .split 8 0x90b6b96332109062423142b021b0b260 4 6 (-187221046937460) box27034_15_gram267 box27034_15_gram268
private theorem box27034_15_gram266_checked : box27034_15_gram266.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram265_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram266_run box27034_15_gram266_left_eq box27034_15_gram266_right_eq box27034_15_gram267_checked box27034_15_gram268_checked

private def box27034_15_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram265_right.bind (run row27034Orientation.signs 16 0x319491b0b940b140b4204296906292b0906292b690b4b9639063b460b2606340))).map Grid.toRows)
private def box27034_15_gram269_run0 : Option (Grid 12) := box27034_15_gram269_run0Rows.map Grid.ofRows
private theorem box27034_15_gram269_run0_eq : (box27034_15_gram265_right.bind (run row27034Orientation.signs 16 0x319491b0b940b140b4204296906292b0906292b690b4b9639063b460b2606340)) = box27034_15_gram269_run0 := by decide +kernel

private theorem box27034_15_gram269_run : box27034_15_gram265_right.bind (run row27034Orientation.signs 16 0x319491b0b940b140b4204296906292b0906292b690b4b9639063b460b2606340) = box27034_15_gram269_run0 :=
  box27034_15_gram269_run0_eq

def box27034_15_gram269 : Tree 12 := .close 16 0x319491b0b940b140b4204296906292b0906292b690b4b9639063b460b2606340
private theorem box27034_15_gram269_checked : box27034_15_gram269.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram265_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram269_run (by decide +kernel)

def box27034_15_gram265 : Tree 12 := .split 3 0xb310b140b410 0 6 (142265425513499) box27034_15_gram266 box27034_15_gram269
private theorem box27034_15_gram265_checked : box27034_15_gram265.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram259_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram265_run box27034_15_gram265_left_eq box27034_15_gram265_right_eq box27034_15_gram266_checked box27034_15_gram269_checked

def box27034_15_gram259 : Tree 12 := .split 5 0x9364b496639442606340 0 11 (47472660474338) box27034_15_gram260 box27034_15_gram265
private theorem box27034_15_gram259_checked : box27034_15_gram259.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram258_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram259_run box27034_15_gram259_left_eq box27034_15_gram259_right_eq box27034_15_gram260_checked box27034_15_gram265_checked

private theorem box27034_15_gram270_run : box27034_15_gram258_right.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram258_right :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram258_right

private def box27034_15_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram258_right 0 0 0 11 (47472660474338) false).map Grid.toRows)
private def box27034_15_gram270_left : Option (Grid 12) := box27034_15_gram270_leftRows.map Grid.ofRows
private theorem box27034_15_gram270_left_eq : splitChild? row27034Orientation.signs box27034_15_gram258_right 0 0 0 11 (47472660474338) false = box27034_15_gram270_left := by decide +kernel

private def box27034_15_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram258_right 0 0 0 11 (47472660474338) true).map Grid.toRows)
private def box27034_15_gram270_right : Option (Grid 12) := box27034_15_gram270_rightRows.map Grid.ofRows
private theorem box27034_15_gram270_right_eq : splitChild? row27034Orientation.signs box27034_15_gram258_right 0 0 0 11 (47472660474338) true = box27034_15_gram270_right := by decide +kernel

private def box27034_15_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram270_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_15_gram271_run0 : Option (Grid 12) := box27034_15_gram271_run0Rows.map Grid.ofRows
private theorem box27034_15_gram271_run0_eq : (box27034_15_gram270_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_15_gram271_run0 := by decide +kernel

private theorem box27034_15_gram271_run : box27034_15_gram270_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_15_gram271_run0 :=
  box27034_15_gram271_run0_eq

private def box27034_15_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram271_run0 0 0 0 6 (142265425513499) false).map Grid.toRows)
private def box27034_15_gram271_left : Option (Grid 12) := box27034_15_gram271_leftRows.map Grid.ofRows
private theorem box27034_15_gram271_left_eq : splitChild? row27034Orientation.signs box27034_15_gram271_run0 0 0 0 6 (142265425513499) false = box27034_15_gram271_left := by decide +kernel

private def box27034_15_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram271_run0 0 0 0 6 (142265425513499) true).map Grid.toRows)
private def box27034_15_gram271_right : Option (Grid 12) := box27034_15_gram271_rightRows.map Grid.ofRows
private theorem box27034_15_gram271_right_eq : splitChild? row27034Orientation.signs box27034_15_gram271_run0 0 0 0 6 (142265425513499) true = box27034_15_gram271_right := by decide +kernel

private def box27034_15_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram271_left.bind (run row27034Orientation.signs 8 0x9364631061b0b140b460b26063406140))).map Grid.toRows)
private def box27034_15_gram272_run0 : Option (Grid 12) := box27034_15_gram272_run0Rows.map Grid.ofRows
private theorem box27034_15_gram272_run0_eq : (box27034_15_gram271_left.bind (run row27034Orientation.signs 8 0x9364631061b0b140b460b26063406140)) = box27034_15_gram272_run0 := by decide +kernel

private theorem box27034_15_gram272_run : box27034_15_gram271_left.bind (run row27034Orientation.signs 8 0x9364631061b0b140b460b26063406140) = box27034_15_gram272_run0 :=
  box27034_15_gram272_run0_eq

private def box27034_15_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram272_run0 0 0 4 6 (-142265425513501) false).map Grid.toRows)
private def box27034_15_gram272_left : Option (Grid 12) := box27034_15_gram272_leftRows.map Grid.ofRows
private theorem box27034_15_gram272_left_eq : splitChild? row27034Orientation.signs box27034_15_gram272_run0 0 0 4 6 (-142265425513501) false = box27034_15_gram272_left := by decide +kernel

private def box27034_15_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram272_run0 0 0 4 6 (-142265425513501) true).map Grid.toRows)
private def box27034_15_gram272_right : Option (Grid 12) := box27034_15_gram272_rightRows.map Grid.ofRows
private theorem box27034_15_gram272_right_eq : splitChild? row27034Orientation.signs box27034_15_gram272_run0 0 0 4 6 (-142265425513501) true = box27034_15_gram272_right := by decide +kernel

private def box27034_15_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram272_left.bind (run row27034Orientation.signs 6 0xb0949064906292b6b964b460))).map Grid.toRows)
private def box27034_15_gram273_run0 : Option (Grid 12) := box27034_15_gram273_run0Rows.map Grid.ofRows
private theorem box27034_15_gram273_run0_eq : (box27034_15_gram272_left.bind (run row27034Orientation.signs 6 0xb0949064906292b6b964b460)) = box27034_15_gram273_run0 := by decide +kernel

private theorem box27034_15_gram273_run : box27034_15_gram272_left.bind (run row27034Orientation.signs 6 0xb0949064906292b6b964b460) = box27034_15_gram273_run0 :=
  box27034_15_gram273_run0_eq

def box27034_15_gram273 : Tree 12 := .close 6 0xb0949064906292b6b964b460
private theorem box27034_15_gram273_checked : box27034_15_gram273.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram272_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram273_run (by decide +kernel)

private def box27034_15_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram272_right.bind (run row27034Orientation.signs 8 0x9064906292b690b4b9649063b4606340))).map Grid.toRows)
private def box27034_15_gram274_run0 : Option (Grid 12) := box27034_15_gram274_run0Rows.map Grid.ofRows
private theorem box27034_15_gram274_run0_eq : (box27034_15_gram272_right.bind (run row27034Orientation.signs 8 0x9064906292b690b4b9649063b4606340)) = box27034_15_gram274_run0 := by decide +kernel

private theorem box27034_15_gram274_run : box27034_15_gram272_right.bind (run row27034Orientation.signs 8 0x9064906292b690b4b9649063b4606340) = box27034_15_gram274_run0 :=
  box27034_15_gram274_run0_eq

def box27034_15_gram274 : Tree 12 := .close 8 0x9064906292b690b4b9649063b4606340
private theorem box27034_15_gram274_checked : box27034_15_gram274.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram272_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram274_run (by decide +kernel)

def box27034_15_gram272 : Tree 12 := .split 8 0x9364631061b0b140b460b26063406140 4 6 (-142265425513501) box27034_15_gram273 box27034_15_gram274
private theorem box27034_15_gram272_checked : box27034_15_gram272.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram271_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram272_run box27034_15_gram272_left_eq box27034_15_gram272_right_eq box27034_15_gram273_checked box27034_15_gram274_checked

private def box27034_15_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram271_right.bind (run row27034Orientation.signs 2 0x90b6b260))).map Grid.toRows)
private def box27034_15_gram275_run0 : Option (Grid 12) := box27034_15_gram275_run0Rows.map Grid.ofRows
private theorem box27034_15_gram275_run0_eq : (box27034_15_gram271_right.bind (run row27034Orientation.signs 2 0x90b6b260)) = box27034_15_gram275_run0 := by decide +kernel

private theorem box27034_15_gram275_run : box27034_15_gram271_right.bind (run row27034Orientation.signs 2 0x90b6b260) = box27034_15_gram275_run0 :=
  box27034_15_gram275_run0_eq

private def box27034_15_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram275_run0 0 0 4 6 (-142265425513501) false).map Grid.toRows)
private def box27034_15_gram275_left : Option (Grid 12) := box27034_15_gram275_leftRows.map Grid.ofRows
private theorem box27034_15_gram275_left_eq : splitChild? row27034Orientation.signs box27034_15_gram275_run0 0 0 4 6 (-142265425513501) false = box27034_15_gram275_left := by decide +kernel

private def box27034_15_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram275_run0 0 0 4 6 (-142265425513501) true).map Grid.toRows)
private def box27034_15_gram275_right : Option (Grid 12) := box27034_15_gram275_rightRows.map Grid.ofRows
private theorem box27034_15_gram275_right_eq : splitChild? row27034Orientation.signs box27034_15_gram275_run0 0 0 4 6 (-142265425513501) true = box27034_15_gram275_right := by decide +kernel

private def box27034_15_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram275_left.bind (run row27034Orientation.signs 7 0x429692b092b690b4b96442b0b460))).map Grid.toRows)
private def box27034_15_gram276_run0 : Option (Grid 12) := box27034_15_gram276_run0Rows.map Grid.ofRows
private theorem box27034_15_gram276_run0_eq : (box27034_15_gram275_left.bind (run row27034Orientation.signs 7 0x429692b092b690b4b96442b0b460)) = box27034_15_gram276_run0 := by decide +kernel

private theorem box27034_15_gram276_run : box27034_15_gram275_left.bind (run row27034Orientation.signs 7 0x429692b092b690b4b96442b0b460) = box27034_15_gram276_run0 :=
  box27034_15_gram276_run0_eq

def box27034_15_gram276 : Tree 12 := .close 7 0x429692b092b690b4b96442b0b460
private theorem box27034_15_gram276_checked : box27034_15_gram276.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram275_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram276_run (by decide +kernel)

private def box27034_15_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram275_right.bind (run row27034Orientation.signs 5 0x429692b6b96442b0b460))).map Grid.toRows)
private def box27034_15_gram277_run0 : Option (Grid 12) := box27034_15_gram277_run0Rows.map Grid.ofRows
private theorem box27034_15_gram277_run0_eq : (box27034_15_gram275_right.bind (run row27034Orientation.signs 5 0x429692b6b96442b0b460)) = box27034_15_gram277_run0 := by decide +kernel

private theorem box27034_15_gram277_run : box27034_15_gram275_right.bind (run row27034Orientation.signs 5 0x429692b6b96442b0b460) = box27034_15_gram277_run0 :=
  box27034_15_gram277_run0_eq

def box27034_15_gram277 : Tree 12 := .close 5 0x429692b6b96442b0b460
private theorem box27034_15_gram277_checked : box27034_15_gram277.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram275_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram277_run (by decide +kernel)

def box27034_15_gram275 : Tree 12 := .split 2 0x90b6b260 4 6 (-142265425513501) box27034_15_gram276 box27034_15_gram277
private theorem box27034_15_gram275_checked : box27034_15_gram275.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram271_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram275_run box27034_15_gram275_left_eq box27034_15_gram275_right_eq box27034_15_gram276_checked box27034_15_gram277_checked

def box27034_15_gram271 : Tree 12 := .split 1 0xb410 0 6 (142265425513499) box27034_15_gram272 box27034_15_gram275
private theorem box27034_15_gram271_checked : box27034_15_gram271.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram270_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram271_run box27034_15_gram271_left_eq box27034_15_gram271_right_eq box27034_15_gram272_checked box27034_15_gram275_checked

private def box27034_15_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram270_right.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_15_gram278_run0 : Option (Grid 12) := box27034_15_gram278_run0Rows.map Grid.ofRows
private theorem box27034_15_gram278_run0_eq : (box27034_15_gram270_right.bind (run row27034Orientation.signs 1 0xb410)) = box27034_15_gram278_run0 := by decide +kernel

private theorem box27034_15_gram278_run : box27034_15_gram270_right.bind (run row27034Orientation.signs 1 0xb410) = box27034_15_gram278_run0 :=
  box27034_15_gram278_run0_eq

private def box27034_15_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram278_run0 0 0 0 6 (142265425513499) false).map Grid.toRows)
private def box27034_15_gram278_left : Option (Grid 12) := box27034_15_gram278_leftRows.map Grid.ofRows
private theorem box27034_15_gram278_left_eq : splitChild? row27034Orientation.signs box27034_15_gram278_run0 0 0 0 6 (142265425513499) false = box27034_15_gram278_left := by decide +kernel

private def box27034_15_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram278_run0 0 0 0 6 (142265425513499) true).map Grid.toRows)
private def box27034_15_gram278_right : Option (Grid 12) := box27034_15_gram278_rightRows.map Grid.ofRows
private theorem box27034_15_gram278_right_eq : splitChild? row27034Orientation.signs box27034_15_gram278_run0 0 0 0 6 (142265425513499) true = box27034_15_gram278_right := by decide +kernel

private def box27034_15_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram278_left.bind (run row27034Orientation.signs 3 0x9364b2606340))).map Grid.toRows)
private def box27034_15_gram279_run0 : Option (Grid 12) := box27034_15_gram279_run0Rows.map Grid.ofRows
private theorem box27034_15_gram279_run0_eq : (box27034_15_gram278_left.bind (run row27034Orientation.signs 3 0x9364b2606340)) = box27034_15_gram279_run0 := by decide +kernel

private theorem box27034_15_gram279_run : box27034_15_gram278_left.bind (run row27034Orientation.signs 3 0x9364b2606340) = box27034_15_gram279_run0 :=
  box27034_15_gram279_run0_eq

private def box27034_15_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram279_run0 0 0 4 6 (-142265425513501) false).map Grid.toRows)
private def box27034_15_gram279_left : Option (Grid 12) := box27034_15_gram279_leftRows.map Grid.ofRows
private theorem box27034_15_gram279_left_eq : splitChild? row27034Orientation.signs box27034_15_gram279_run0 0 0 4 6 (-142265425513501) false = box27034_15_gram279_left := by decide +kernel

private def box27034_15_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram279_run0 0 0 4 6 (-142265425513501) true).map Grid.toRows)
private def box27034_15_gram279_right : Option (Grid 12) := box27034_15_gram279_rightRows.map Grid.ofRows
private theorem box27034_15_gram279_right_eq : splitChild? row27034Orientation.signs box27034_15_gram279_run0 0 0 4 6 (-142265425513501) true = box27034_15_gram279_right := by decide +kernel

private def box27034_15_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram279_left.bind (run row27034Orientation.signs 6 0x6420429642b092b6b964b460))).map Grid.toRows)
private def box27034_15_gram280_run0 : Option (Grid 12) := box27034_15_gram280_run0Rows.map Grid.ofRows
private theorem box27034_15_gram280_run0_eq : (box27034_15_gram279_left.bind (run row27034Orientation.signs 6 0x6420429642b092b6b964b460)) = box27034_15_gram280_run0 := by decide +kernel

private theorem box27034_15_gram280_run : box27034_15_gram279_left.bind (run row27034Orientation.signs 6 0x6420429642b092b6b964b460) = box27034_15_gram280_run0 :=
  box27034_15_gram280_run0_eq

def box27034_15_gram280 : Tree 12 := .close 6 0x6420429642b092b6b964b460
private theorem box27034_15_gram280_checked : box27034_15_gram280.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram279_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram280_run (by decide +kernel)

private def box27034_15_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram279_right.bind (run row27034Orientation.signs 7 0x906292b090b4b9649063b4606340))).map Grid.toRows)
private def box27034_15_gram281_run0 : Option (Grid 12) := box27034_15_gram281_run0Rows.map Grid.ofRows
private theorem box27034_15_gram281_run0_eq : (box27034_15_gram279_right.bind (run row27034Orientation.signs 7 0x906292b090b4b9649063b4606340)) = box27034_15_gram281_run0 := by decide +kernel

private theorem box27034_15_gram281_run : box27034_15_gram279_right.bind (run row27034Orientation.signs 7 0x906292b090b4b9649063b4606340) = box27034_15_gram281_run0 :=
  box27034_15_gram281_run0_eq

def box27034_15_gram281 : Tree 12 := .close 7 0x906292b090b4b9649063b4606340
private theorem box27034_15_gram281_checked : box27034_15_gram281.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram279_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram281_run (by decide +kernel)

def box27034_15_gram279 : Tree 12 := .split 3 0x9364b2606340 4 6 (-142265425513501) box27034_15_gram280 box27034_15_gram281
private theorem box27034_15_gram279_checked : box27034_15_gram279.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram278_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram279_run box27034_15_gram279_left_eq box27034_15_gram279_right_eq box27034_15_gram280_checked box27034_15_gram281_checked

private def box27034_15_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram278_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_15_gram282_run0 : Option (Grid 12) := box27034_15_gram282_run0Rows.map Grid.ofRows
private theorem box27034_15_gram282_run0_eq : (box27034_15_gram278_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_15_gram282_run0 := by decide +kernel

private theorem box27034_15_gram282_run : box27034_15_gram278_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_15_gram282_run0 :=
  box27034_15_gram282_run0_eq

private def box27034_15_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram282_run0 0 0 4 6 (-142265425513501) false).map Grid.toRows)
private def box27034_15_gram282_left : Option (Grid 12) := box27034_15_gram282_leftRows.map Grid.ofRows
private theorem box27034_15_gram282_left_eq : splitChild? row27034Orientation.signs box27034_15_gram282_run0 0 0 4 6 (-142265425513501) false = box27034_15_gram282_left := by decide +kernel

private def box27034_15_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram282_run0 0 0 4 6 (-142265425513501) true).map Grid.toRows)
private def box27034_15_gram282_right : Option (Grid 12) := box27034_15_gram282_rightRows.map Grid.ofRows
private theorem box27034_15_gram282_right_eq : splitChild? row27034Orientation.signs box27034_15_gram282_run0 0 0 4 6 (-142265425513501) true = box27034_15_gram282_right := by decide +kernel

private def box27034_15_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram282_left.bind (run row27034Orientation.signs 8 0x429692b4b420429692b6b96442b0b460))).map Grid.toRows)
private def box27034_15_gram283_run0 : Option (Grid 12) := box27034_15_gram283_run0Rows.map Grid.ofRows
private theorem box27034_15_gram283_run0_eq : (box27034_15_gram282_left.bind (run row27034Orientation.signs 8 0x429692b4b420429692b6b96442b0b460)) = box27034_15_gram283_run0 := by decide +kernel

private theorem box27034_15_gram283_run : box27034_15_gram282_left.bind (run row27034Orientation.signs 8 0x429692b4b420429692b6b96442b0b460) = box27034_15_gram283_run0 :=
  box27034_15_gram283_run0_eq

def box27034_15_gram283 : Tree 12 := .close 8 0x429692b4b420429692b6b96442b0b460
private theorem box27034_15_gram283_checked : box27034_15_gram283.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram282_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram283_run (by decide +kernel)

private def box27034_15_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram282_right.bind (run row27034Orientation.signs 5 0x429692b6b96442b0b460))).map Grid.toRows)
private def box27034_15_gram284_run0 : Option (Grid 12) := box27034_15_gram284_run0Rows.map Grid.ofRows
private theorem box27034_15_gram284_run0_eq : (box27034_15_gram282_right.bind (run row27034Orientation.signs 5 0x429692b6b96442b0b460)) = box27034_15_gram284_run0 := by decide +kernel

private theorem box27034_15_gram284_run : box27034_15_gram282_right.bind (run row27034Orientation.signs 5 0x429692b6b96442b0b460) = box27034_15_gram284_run0 :=
  box27034_15_gram284_run0_eq

def box27034_15_gram284 : Tree 12 := .close 5 0x429692b6b96442b0b460
private theorem box27034_15_gram284_checked : box27034_15_gram284.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram282_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram284_run (by decide +kernel)

def box27034_15_gram282 : Tree 12 := .split 1 0xb260 4 6 (-142265425513501) box27034_15_gram283 box27034_15_gram284
private theorem box27034_15_gram282_checked : box27034_15_gram282.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram278_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram282_run box27034_15_gram282_left_eq box27034_15_gram282_right_eq box27034_15_gram283_checked box27034_15_gram284_checked

def box27034_15_gram278 : Tree 12 := .split 1 0xb410 0 6 (142265425513499) box27034_15_gram279 box27034_15_gram282
private theorem box27034_15_gram278_checked : box27034_15_gram278.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram270_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram278_run box27034_15_gram278_left_eq box27034_15_gram278_right_eq box27034_15_gram279_checked box27034_15_gram282_checked

def box27034_15_gram270 : Tree 12 := .split 0 0x0 0 11 (47472660474338) box27034_15_gram271 box27034_15_gram278
private theorem box27034_15_gram270_checked : box27034_15_gram270.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram258_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram270_run box27034_15_gram270_left_eq box27034_15_gram270_right_eq box27034_15_gram271_checked box27034_15_gram278_checked

def box27034_15_gram258 : Tree 12 := .split 1 0x9062 4 6 (-164743236225480) box27034_15_gram259 box27034_15_gram270
private theorem box27034_15_gram258_checked : box27034_15_gram258.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram257_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram258_run box27034_15_gram258_left_eq box27034_15_gram258_right_eq box27034_15_gram259_checked box27034_15_gram270_checked

private def box27034_15_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram257_right.bind (run row27034Orientation.signs 3 0x426161406120))).map Grid.toRows)
private def box27034_15_gram285_run0 : Option (Grid 12) := box27034_15_gram285_run0Rows.map Grid.ofRows
private theorem box27034_15_gram285_run0_eq : (box27034_15_gram257_right.bind (run row27034Orientation.signs 3 0x426161406120)) = box27034_15_gram285_run0 := by decide +kernel

private theorem box27034_15_gram285_run : box27034_15_gram257_right.bind (run row27034Orientation.signs 3 0x426161406120) = box27034_15_gram285_run0 :=
  box27034_15_gram285_run0_eq

private def box27034_15_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram285_run0 0 0 4 6 (-164743236225480) false).map Grid.toRows)
private def box27034_15_gram285_left : Option (Grid 12) := box27034_15_gram285_leftRows.map Grid.ofRows
private theorem box27034_15_gram285_left_eq : splitChild? row27034Orientation.signs box27034_15_gram285_run0 0 0 4 6 (-164743236225480) false = box27034_15_gram285_left := by decide +kernel

private def box27034_15_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram285_run0 0 0 4 6 (-164743236225480) true).map Grid.toRows)
private def box27034_15_gram285_right : Option (Grid 12) := box27034_15_gram285_rightRows.map Grid.ofRows
private theorem box27034_15_gram285_right_eq : splitChild? row27034Orientation.signs box27034_15_gram285_run0 0 0 4 6 (-164743236225480) true = box27034_15_gram285_right := by decide +kernel

private def box27034_15_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram285_left.bind (run row27034Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27034_15_gram286_run0 : Option (Grid 12) := box27034_15_gram286_run0Rows.map Grid.ofRows
private theorem box27034_15_gram286_run0_eq : (box27034_15_gram285_left.bind (run row27034Orientation.signs 1 0x6041)) = box27034_15_gram286_run0 := by decide +kernel

private theorem box27034_15_gram286_run : box27034_15_gram285_left.bind (run row27034Orientation.signs 1 0x6041) = box27034_15_gram286_run0 :=
  box27034_15_gram286_run0_eq

def box27034_15_gram286 : Tree 12 := .close 1 0x6041
private theorem box27034_15_gram286_checked : box27034_15_gram286.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram285_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram286_run (by decide +kernel)

private theorem box27034_15_gram287_run : box27034_15_gram285_right.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram285_right :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram285_right

private def box27034_15_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram285_right 0 0 0 6 (187221046937459) false).map Grid.toRows)
private def box27034_15_gram287_left : Option (Grid 12) := box27034_15_gram287_leftRows.map Grid.ofRows
private theorem box27034_15_gram287_left_eq : splitChild? row27034Orientation.signs box27034_15_gram285_right 0 0 0 6 (187221046937459) false = box27034_15_gram287_left := by decide +kernel

private def box27034_15_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram285_right 0 0 0 6 (187221046937459) true).map Grid.toRows)
private def box27034_15_gram287_right : Option (Grid 12) := box27034_15_gram287_rightRows.map Grid.ofRows
private theorem box27034_15_gram287_right_eq : splitChild? row27034Orientation.signs box27034_15_gram285_right 0 0 0 6 (187221046937459) true = box27034_15_gram287_right := by decide +kernel

private def box27034_15_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram287_left.bind (run row27034Orientation.signs 10 0x42b0b260b4103210b0624231b460b26021606140))).map Grid.toRows)
private def box27034_15_gram288_run0 : Option (Grid 12) := box27034_15_gram288_run0Rows.map Grid.ofRows
private theorem box27034_15_gram288_run0_eq : (box27034_15_gram287_left.bind (run row27034Orientation.signs 10 0x42b0b260b4103210b0624231b460b26021606140)) = box27034_15_gram288_run0 := by decide +kernel

private theorem box27034_15_gram288_run : box27034_15_gram287_left.bind (run row27034Orientation.signs 10 0x42b0b260b4103210b0624231b460b26021606140) = box27034_15_gram288_run0 :=
  box27034_15_gram288_run0_eq

private def box27034_15_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram288_run0 0 0 4 6 (-142265425513501) false).map Grid.toRows)
private def box27034_15_gram288_left : Option (Grid 12) := box27034_15_gram288_leftRows.map Grid.ofRows
private theorem box27034_15_gram288_left_eq : splitChild? row27034Orientation.signs box27034_15_gram288_run0 0 0 4 6 (-142265425513501) false = box27034_15_gram288_left := by decide +kernel

private def box27034_15_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram288_run0 0 0 4 6 (-142265425513501) true).map Grid.toRows)
private def box27034_15_gram288_right : Option (Grid 12) := box27034_15_gram288_rightRows.map Grid.ofRows
private theorem box27034_15_gram288_right_eq : splitChild? row27034Orientation.signs box27034_15_gram288_run0 0 0 4 6 (-142265425513501) true = box27034_15_gram288_right := by decide +kernel

private def box27034_15_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram288_left.bind (run row27034Orientation.signs 20 0x423032104296329692b4b2614231b1402140b420b41042969364b06292b66394b964b46063406140))).map Grid.toRows)
private def box27034_15_gram289_run0 : Option (Grid 12) := box27034_15_gram289_run0Rows.map Grid.ofRows
private theorem box27034_15_gram289_run0_eq : (box27034_15_gram288_left.bind (run row27034Orientation.signs 20 0x423032104296329692b4b2614231b1402140b420b41042969364b06292b66394b964b46063406140)) = box27034_15_gram289_run0 := by decide +kernel

private theorem box27034_15_gram289_run : box27034_15_gram288_left.bind (run row27034Orientation.signs 20 0x423032104296329692b4b2614231b1402140b420b41042969364b06292b66394b964b46063406140) = box27034_15_gram289_run0 :=
  box27034_15_gram289_run0_eq

def box27034_15_gram289 : Tree 12 := .close 20 0x423032104296329692b4b2614231b1402140b420b41042969364b06292b66394b964b46063406140
private theorem box27034_15_gram289_checked : box27034_15_gram289.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram288_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram289_run (by decide +kernel)

private def box27034_15_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram288_right.bind (run row27034Orientation.signs 10 0x6240429692b4b964b42042969231914393646340))).map Grid.toRows)
private def box27034_15_gram290_run0 : Option (Grid 12) := box27034_15_gram290_run0Rows.map Grid.ofRows
private theorem box27034_15_gram290_run0_eq : (box27034_15_gram288_right.bind (run row27034Orientation.signs 10 0x6240429692b4b964b42042969231914393646340)) = box27034_15_gram290_run0 := by decide +kernel

private theorem box27034_15_gram290_run : box27034_15_gram288_right.bind (run row27034Orientation.signs 10 0x6240429692b4b964b42042969231914393646340) = box27034_15_gram290_run0 :=
  box27034_15_gram290_run0_eq

def box27034_15_gram290 : Tree 12 := .close 10 0x6240429692b4b964b42042969231914393646340
private theorem box27034_15_gram290_checked : box27034_15_gram290.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram288_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram290_run (by decide +kernel)

def box27034_15_gram288 : Tree 12 := .split 10 0x42b0b260b4103210b0624231b460b26021606140 4 6 (-142265425513501) box27034_15_gram289 box27034_15_gram290
private theorem box27034_15_gram288_checked : box27034_15_gram288.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram287_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram288_run box27034_15_gram288_left_eq box27034_15_gram288_right_eq box27034_15_gram289_checked box27034_15_gram290_checked

private def box27034_15_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram287_right.bind (run row27034Orientation.signs 15 0x429692b4b96442b0b460b260b410641060b2b062b261b160216061406120))).map Grid.toRows)
private def box27034_15_gram291_run0 : Option (Grid 12) := box27034_15_gram291_run0Rows.map Grid.ofRows
private theorem box27034_15_gram291_run0_eq : (box27034_15_gram287_right.bind (run row27034Orientation.signs 15 0x429692b4b96442b0b460b260b410641060b2b062b261b160216061406120)) = box27034_15_gram291_run0 := by decide +kernel

private theorem box27034_15_gram291_run : box27034_15_gram287_right.bind (run row27034Orientation.signs 15 0x429692b4b96442b0b460b260b410641060b2b062b261b160216061406120) = box27034_15_gram291_run0 :=
  box27034_15_gram291_run0_eq

def box27034_15_gram291 : Tree 12 := .close 15 0x429692b4b96442b0b460b260b410641060b2b062b261b160216061406120
private theorem box27034_15_gram291_checked : box27034_15_gram291.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram287_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram291_run (by decide +kernel)

def box27034_15_gram287 : Tree 12 := .split 0 0x0 0 6 (187221046937459) box27034_15_gram288 box27034_15_gram291
private theorem box27034_15_gram287_checked : box27034_15_gram287.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram285_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram287_run box27034_15_gram287_left_eq box27034_15_gram287_right_eq box27034_15_gram288_checked box27034_15_gram291_checked

def box27034_15_gram285 : Tree 12 := .split 3 0x426161406120 4 6 (-164743236225480) box27034_15_gram286 box27034_15_gram287
private theorem box27034_15_gram285_checked : box27034_15_gram285.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram257_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram285_run box27034_15_gram285_left_eq box27034_15_gram285_right_eq box27034_15_gram286_checked box27034_15_gram287_checked

def box27034_15_gram257 : Tree 12 := .split 0 0x0 0 6 (164743236225479) box27034_15_gram258 box27034_15_gram285
private theorem box27034_15_gram257_checked : box27034_15_gram257.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram256_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram257_run box27034_15_gram257_left_eq box27034_15_gram257_right_eq box27034_15_gram258_checked box27034_15_gram285_checked

private theorem box27034_15_gram292_run : box27034_15_gram256_right.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram256_right :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram256_right

private def box27034_15_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram256_right 0 0 0 6 (164743236225479) false).map Grid.toRows)
private def box27034_15_gram292_left : Option (Grid 12) := box27034_15_gram292_leftRows.map Grid.ofRows
private theorem box27034_15_gram292_left_eq : splitChild? row27034Orientation.signs box27034_15_gram256_right 0 0 0 6 (164743236225479) false = box27034_15_gram292_left := by decide +kernel

private def box27034_15_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram256_right 0 0 0 6 (164743236225479) true).map Grid.toRows)
private def box27034_15_gram292_right : Option (Grid 12) := box27034_15_gram292_rightRows.map Grid.ofRows
private theorem box27034_15_gram292_right_eq : splitChild? row27034Orientation.signs box27034_15_gram256_right 0 0 0 6 (164743236225479) true = box27034_15_gram292_right := by decide +kernel

private theorem box27034_15_gram293_run : box27034_15_gram292_left.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram292_left :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram292_left

private def box27034_15_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram292_left 0 0 4 6 (-164743236225480) false).map Grid.toRows)
private def box27034_15_gram293_left : Option (Grid 12) := box27034_15_gram293_leftRows.map Grid.ofRows
private theorem box27034_15_gram293_left_eq : splitChild? row27034Orientation.signs box27034_15_gram292_left 0 0 4 6 (-164743236225480) false = box27034_15_gram293_left := by decide +kernel

private def box27034_15_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram292_left 0 0 4 6 (-164743236225480) true).map Grid.toRows)
private def box27034_15_gram293_right : Option (Grid 12) := box27034_15_gram293_rightRows.map Grid.ofRows
private theorem box27034_15_gram293_right_eq : splitChild? row27034Orientation.signs box27034_15_gram292_left 0 0 4 6 (-164743236225480) true = box27034_15_gram293_right := by decide +kernel

private def box27034_15_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram293_left.bind (run row27034Orientation.signs 5 0x9364b496639442606340))).map Grid.toRows)
private def box27034_15_gram294_run0 : Option (Grid 12) := box27034_15_gram294_run0Rows.map Grid.ofRows
private theorem box27034_15_gram294_run0_eq : (box27034_15_gram293_left.bind (run row27034Orientation.signs 5 0x9364b496639442606340)) = box27034_15_gram294_run0 := by decide +kernel

private theorem box27034_15_gram294_run : box27034_15_gram293_left.bind (run row27034Orientation.signs 5 0x9364b496639442606340) = box27034_15_gram294_run0 :=
  box27034_15_gram294_run0_eq

private def box27034_15_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram294_run0 0 0 0 11 (93823002524366) false).map Grid.toRows)
private def box27034_15_gram294_left : Option (Grid 12) := box27034_15_gram294_leftRows.map Grid.ofRows
private theorem box27034_15_gram294_left_eq : splitChild? row27034Orientation.signs box27034_15_gram294_run0 0 0 0 11 (93823002524366) false = box27034_15_gram294_left := by decide +kernel

private def box27034_15_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram294_run0 0 0 0 11 (93823002524366) true).map Grid.toRows)
private def box27034_15_gram294_right : Option (Grid 12) := box27034_15_gram294_rightRows.map Grid.ofRows
private theorem box27034_15_gram294_right_eq : splitChild? row27034Orientation.signs box27034_15_gram294_run0 0 0 0 11 (93823002524366) true = box27034_15_gram294_right := by decide +kernel

private def box27034_15_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram294_left.bind (run row27034Orientation.signs 3 0xb310b140b410))).map Grid.toRows)
private def box27034_15_gram295_run0 : Option (Grid 12) := box27034_15_gram295_run0Rows.map Grid.ofRows
private theorem box27034_15_gram295_run0_eq : (box27034_15_gram294_left.bind (run row27034Orientation.signs 3 0xb310b140b410)) = box27034_15_gram295_run0 := by decide +kernel

private theorem box27034_15_gram295_run : box27034_15_gram294_left.bind (run row27034Orientation.signs 3 0xb310b140b410) = box27034_15_gram295_run0 :=
  box27034_15_gram295_run0_eq

private def box27034_15_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram295_run0 0 0 0 6 (142265425513499) false).map Grid.toRows)
private def box27034_15_gram295_left : Option (Grid 12) := box27034_15_gram295_leftRows.map Grid.ofRows
private theorem box27034_15_gram295_left_eq : splitChild? row27034Orientation.signs box27034_15_gram295_run0 0 0 0 6 (142265425513499) false = box27034_15_gram295_left := by decide +kernel

private def box27034_15_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram295_run0 0 0 0 6 (142265425513499) true).map Grid.toRows)
private def box27034_15_gram295_right : Option (Grid 12) := box27034_15_gram295_rightRows.map Grid.ofRows
private theorem box27034_15_gram295_right_eq : splitChild? row27034Orientation.signs box27034_15_gram295_run0 0 0 0 6 (142265425513499) true = box27034_15_gram295_right := by decide +kernel

private def box27034_15_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram295_left.bind (run row27034Orientation.signs 4 0x4231321021b0b260))).map Grid.toRows)
private def box27034_15_gram296_run0 : Option (Grid 12) := box27034_15_gram296_run0Rows.map Grid.ofRows
private theorem box27034_15_gram296_run0_eq : (box27034_15_gram295_left.bind (run row27034Orientation.signs 4 0x4231321021b0b260)) = box27034_15_gram296_run0 := by decide +kernel

private theorem box27034_15_gram296_run : box27034_15_gram295_left.bind (run row27034Orientation.signs 4 0x4231321021b0b260) = box27034_15_gram296_run0 :=
  box27034_15_gram296_run0_eq

private def box27034_15_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram296_run0 0 0 4 6 (-187221046937460) false).map Grid.toRows)
private def box27034_15_gram296_left : Option (Grid 12) := box27034_15_gram296_leftRows.map Grid.ofRows
private theorem box27034_15_gram296_left_eq : splitChild? row27034Orientation.signs box27034_15_gram296_run0 0 0 4 6 (-187221046937460) false = box27034_15_gram296_left := by decide +kernel

private def box27034_15_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram296_run0 0 0 4 6 (-187221046937460) true).map Grid.toRows)
private def box27034_15_gram296_right : Option (Grid 12) := box27034_15_gram296_rightRows.map Grid.ofRows
private theorem box27034_15_gram296_right_eq : splitChild? row27034Orientation.signs box27034_15_gram296_run0 0 0 4 6 (-187221046937460) true = box27034_15_gram296_right := by decide +kernel

private def box27034_15_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram296_left.bind (run row27034Orientation.signs 15 0x3194916292b0b9639063906221b0b14092b6b49663949364b96363406140))).map Grid.toRows)
private def box27034_15_gram297_run0 : Option (Grid 12) := box27034_15_gram297_run0Rows.map Grid.ofRows
private theorem box27034_15_gram297_run0_eq : (box27034_15_gram296_left.bind (run row27034Orientation.signs 15 0x3194916292b0b9639063906221b0b14092b6b49663949364b96363406140)) = box27034_15_gram297_run0 := by decide +kernel

private theorem box27034_15_gram297_run : box27034_15_gram296_left.bind (run row27034Orientation.signs 15 0x3194916292b0b9639063906221b0b14092b6b49663949364b96363406140) = box27034_15_gram297_run0 :=
  box27034_15_gram297_run0_eq

def box27034_15_gram297 : Tree 12 := .close 15 0x3194916292b0b9639063906221b0b14092b6b49663949364b96363406140
private theorem box27034_15_gram297_checked : box27034_15_gram297.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram296_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram297_run (by decide +kernel)

private def box27034_15_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram296_right.bind (run row27034Orientation.signs 7 0x43213240429692b3b96393646340))).map Grid.toRows)
private def box27034_15_gram298_run0 : Option (Grid 12) := box27034_15_gram298_run0Rows.map Grid.ofRows
private theorem box27034_15_gram298_run0_eq : (box27034_15_gram296_right.bind (run row27034Orientation.signs 7 0x43213240429692b3b96393646340)) = box27034_15_gram298_run0 := by decide +kernel

private theorem box27034_15_gram298_run : box27034_15_gram296_right.bind (run row27034Orientation.signs 7 0x43213240429692b3b96393646340) = box27034_15_gram298_run0 :=
  box27034_15_gram298_run0_eq

def box27034_15_gram298 : Tree 12 := .close 7 0x43213240429692b3b96393646340
private theorem box27034_15_gram298_checked : box27034_15_gram298.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram296_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram298_run (by decide +kernel)

def box27034_15_gram296 : Tree 12 := .split 4 0x4231321021b0b260 4 6 (-187221046937460) box27034_15_gram297 box27034_15_gram298
private theorem box27034_15_gram296_checked : box27034_15_gram296.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram295_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram296_run box27034_15_gram296_left_eq box27034_15_gram296_right_eq box27034_15_gram297_checked box27034_15_gram298_checked

private def box27034_15_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram295_right.bind (run row27034Orientation.signs 32 0x31949162613292413240214042303210429692b4916232412140429692b4b4904296906292b0b9639063906242316310321092b69364b96321b0b260634061406120))).map Grid.toRows)
private def box27034_15_gram299_run0 : Option (Grid 12) := box27034_15_gram299_run0Rows.map Grid.ofRows
private theorem box27034_15_gram299_run0_eq : (box27034_15_gram295_right.bind (run row27034Orientation.signs 32 0x31949162613292413240214042303210429692b4916232412140429692b4b4904296906292b0b9639063906242316310321092b69364b96321b0b260634061406120)) = box27034_15_gram299_run0 := by decide +kernel

private def box27034_15_gram299_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram299_run0.bind (run row27034Orientation.signs 1 0x3194))).map Grid.toRows)
private def box27034_15_gram299_run32 : Option (Grid 12) := box27034_15_gram299_run32Rows.map Grid.ofRows
private theorem box27034_15_gram299_run32_eq : (box27034_15_gram299_run0.bind (run row27034Orientation.signs 1 0x3194)) = box27034_15_gram299_run32 := by decide +kernel

private theorem box27034_15_gram299_run : box27034_15_gram295_right.bind (run row27034Orientation.signs 33 0x31949162613292413240214042303210429692b4916232412140429692b4b4904296906292b0b9639063906242316310321092b69364b96321b0b260634061406120) = box27034_15_gram299_run32 :=
  run_from_eq row27034Orientation.signs 32 1 0x31949162613292413240214042303210429692b4916232412140429692b4b4904296906292b0b9639063906242316310321092b69364b96321b0b260634061406120 box27034_15_gram299_run0_eq (box27034_15_gram299_run32_eq)

def box27034_15_gram299 : Tree 12 := .close 33 0x31949162613292413240214042303210429692b4916232412140429692b4b4904296906292b0b9639063906242316310321092b69364b96321b0b260634061406120
private theorem box27034_15_gram299_checked : box27034_15_gram299.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram295_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram299_run (by decide +kernel)

def box27034_15_gram295 : Tree 12 := .split 3 0xb310b140b410 0 6 (142265425513499) box27034_15_gram296 box27034_15_gram299
private theorem box27034_15_gram295_checked : box27034_15_gram295.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram294_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram295_run box27034_15_gram295_left_eq box27034_15_gram295_right_eq box27034_15_gram296_checked box27034_15_gram299_checked

private def box27034_15_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram294_right.bind (run row27034Orientation.signs 1 0xb140))).map Grid.toRows)
private def box27034_15_gram300_run0 : Option (Grid 12) := box27034_15_gram300_run0Rows.map Grid.ofRows
private theorem box27034_15_gram300_run0_eq : (box27034_15_gram294_right.bind (run row27034Orientation.signs 1 0xb140)) = box27034_15_gram300_run0 := by decide +kernel

private theorem box27034_15_gram300_run : box27034_15_gram294_right.bind (run row27034Orientation.signs 1 0xb140) = box27034_15_gram300_run0 :=
  box27034_15_gram300_run0_eq

private def box27034_15_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram300_run0 0 0 0 6 (142265425513499) false).map Grid.toRows)
private def box27034_15_gram300_left : Option (Grid 12) := box27034_15_gram300_leftRows.map Grid.ofRows
private theorem box27034_15_gram300_left_eq : splitChild? row27034Orientation.signs box27034_15_gram300_run0 0 0 0 6 (142265425513499) false = box27034_15_gram300_left := by decide +kernel

private def box27034_15_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram300_run0 0 0 0 6 (142265425513499) true).map Grid.toRows)
private def box27034_15_gram300_right : Option (Grid 12) := box27034_15_gram300_rightRows.map Grid.ofRows
private theorem box27034_15_gram300_right_eq : splitChild? row27034Orientation.signs box27034_15_gram300_run0 0 0 0 6 (142265425513499) true = box27034_15_gram300_right := by decide +kernel

private def box27034_15_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram300_left.bind (run row27034Orientation.signs 8 0x92b6b9634231b310321021b0b2606340))).map Grid.toRows)
private def box27034_15_gram301_run0 : Option (Grid 12) := box27034_15_gram301_run0Rows.map Grid.ofRows
private theorem box27034_15_gram301_run0_eq : (box27034_15_gram300_left.bind (run row27034Orientation.signs 8 0x92b6b9634231b310321021b0b2606340)) = box27034_15_gram301_run0 := by decide +kernel

private theorem box27034_15_gram301_run : box27034_15_gram300_left.bind (run row27034Orientation.signs 8 0x92b6b9634231b310321021b0b2606340) = box27034_15_gram301_run0 :=
  box27034_15_gram301_run0_eq

private def box27034_15_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram301_run0 0 0 4 6 (-187221046937460) false).map Grid.toRows)
private def box27034_15_gram301_left : Option (Grid 12) := box27034_15_gram301_leftRows.map Grid.ofRows
private theorem box27034_15_gram301_left_eq : splitChild? row27034Orientation.signs box27034_15_gram301_run0 0 0 4 6 (-187221046937460) false = box27034_15_gram301_left := by decide +kernel

private def box27034_15_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram301_run0 0 0 4 6 (-187221046937460) true).map Grid.toRows)
private def box27034_15_gram301_right : Option (Grid 12) := box27034_15_gram301_rightRows.map Grid.ofRows
private theorem box27034_15_gram301_right_eq : splitChild? row27034Orientation.signs box27034_15_gram301_run0 0 0 4 6 (-187221046937460) true = box27034_15_gram301_right := by decide +kernel

private def box27034_15_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram301_left.bind (run row27034Orientation.signs 22 0x3194916292b02140429692b492b3b963b46390639062423121b0b14092b6b496429663949364b96363406140))).map Grid.toRows)
private def box27034_15_gram302_run0 : Option (Grid 12) := box27034_15_gram302_run0Rows.map Grid.ofRows
private theorem box27034_15_gram302_run0_eq : (box27034_15_gram301_left.bind (run row27034Orientation.signs 22 0x3194916292b02140429692b492b3b963b46390639062423121b0b14092b6b496429663949364b96363406140)) = box27034_15_gram302_run0 := by decide +kernel

private theorem box27034_15_gram302_run : box27034_15_gram301_left.bind (run row27034Orientation.signs 22 0x3194916292b02140429692b492b3b963b46390639062423121b0b14092b6b496429663949364b96363406140) = box27034_15_gram302_run0 :=
  box27034_15_gram302_run0_eq

def box27034_15_gram302 : Tree 12 := .close 22 0x3194916292b02140429692b492b3b963b46390639062423121b0b14092b6b496429663949364b96363406140
private theorem box27034_15_gram302_checked : box27034_15_gram302.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram301_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram302_run (by decide +kernel)

private def box27034_15_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram301_right.bind (run row27034Orientation.signs 8 0x62406420429692b3b963936442606340))).map Grid.toRows)
private def box27034_15_gram303_run0 : Option (Grid 12) := box27034_15_gram303_run0Rows.map Grid.ofRows
private theorem box27034_15_gram303_run0_eq : (box27034_15_gram301_right.bind (run row27034Orientation.signs 8 0x62406420429692b3b963936442606340)) = box27034_15_gram303_run0 := by decide +kernel

private theorem box27034_15_gram303_run : box27034_15_gram301_right.bind (run row27034Orientation.signs 8 0x62406420429692b3b963936442606340) = box27034_15_gram303_run0 :=
  box27034_15_gram303_run0_eq

def box27034_15_gram303 : Tree 12 := .close 8 0x62406420429692b3b963936442606340
private theorem box27034_15_gram303_checked : box27034_15_gram303.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram301_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram303_run (by decide +kernel)

def box27034_15_gram301 : Tree 12 := .split 8 0x92b6b9634231b310321021b0b2606340 4 6 (-187221046937460) box27034_15_gram302 box27034_15_gram303
private theorem box27034_15_gram301_checked : box27034_15_gram301.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram300_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram301_run box27034_15_gram301_left_eq box27034_15_gram301_right_eq box27034_15_gram302_checked box27034_15_gram303_checked

private def box27034_15_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram300_right.bind (run row27034Orientation.signs 32 0x31949162613292413240214042303210429692b491439162324142312140429692b44231b4103210429692b3b96321b0b120b31063103210936421b0b260b160634061406120))).map Grid.toRows)
private def box27034_15_gram304_run0 : Option (Grid 12) := box27034_15_gram304_run0Rows.map Grid.ofRows
private theorem box27034_15_gram304_run0_eq : (box27034_15_gram300_right.bind (run row27034Orientation.signs 32 0x31949162613292413240214042303210429692b491439162324142312140429692b44231b4103210429692b3b96321b0b120b31063103210936421b0b260b160634061406120)) = box27034_15_gram304_run0 := by decide +kernel

private def box27034_15_gram304_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram304_run0.bind (run row27034Orientation.signs 3 0x319491626132))).map Grid.toRows)
private def box27034_15_gram304_run32 : Option (Grid 12) := box27034_15_gram304_run32Rows.map Grid.ofRows
private theorem box27034_15_gram304_run32_eq : (box27034_15_gram304_run0.bind (run row27034Orientation.signs 3 0x319491626132)) = box27034_15_gram304_run32 := by decide +kernel

private theorem box27034_15_gram304_run : box27034_15_gram300_right.bind (run row27034Orientation.signs 35 0x31949162613292413240214042303210429692b491439162324142312140429692b44231b4103210429692b3b96321b0b120b31063103210936421b0b260b160634061406120) = box27034_15_gram304_run32 :=
  run_from_eq row27034Orientation.signs 32 3 0x31949162613292413240214042303210429692b491439162324142312140429692b44231b4103210429692b3b96321b0b120b31063103210936421b0b260b160634061406120 box27034_15_gram304_run0_eq (box27034_15_gram304_run32_eq)

def box27034_15_gram304 : Tree 12 := .close 35 0x31949162613292413240214042303210429692b491439162324142312140429692b44231b4103210429692b3b96321b0b120b31063103210936421b0b260b160634061406120
private theorem box27034_15_gram304_checked : box27034_15_gram304.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram300_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram304_run (by decide +kernel)

def box27034_15_gram300 : Tree 12 := .split 1 0xb140 0 6 (142265425513499) box27034_15_gram301 box27034_15_gram304
private theorem box27034_15_gram300_checked : box27034_15_gram300.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram294_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram300_run box27034_15_gram300_left_eq box27034_15_gram300_right_eq box27034_15_gram301_checked box27034_15_gram304_checked

def box27034_15_gram294 : Tree 12 := .split 5 0x9364b496639442606340 0 11 (93823002524366) box27034_15_gram295 box27034_15_gram300
private theorem box27034_15_gram294_checked : box27034_15_gram294.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram293_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram294_run box27034_15_gram294_left_eq box27034_15_gram294_right_eq box27034_15_gram295_checked box27034_15_gram300_checked

private theorem box27034_15_gram305_run : box27034_15_gram293_right.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram293_right :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram293_right

private def box27034_15_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram293_right 0 0 0 11 (93823002524366) false).map Grid.toRows)
private def box27034_15_gram305_left : Option (Grid 12) := box27034_15_gram305_leftRows.map Grid.ofRows
private theorem box27034_15_gram305_left_eq : splitChild? row27034Orientation.signs box27034_15_gram293_right 0 0 0 11 (93823002524366) false = box27034_15_gram305_left := by decide +kernel

private def box27034_15_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram293_right 0 0 0 11 (93823002524366) true).map Grid.toRows)
private def box27034_15_gram305_right : Option (Grid 12) := box27034_15_gram305_rightRows.map Grid.ofRows
private theorem box27034_15_gram305_right_eq : splitChild? row27034Orientation.signs box27034_15_gram293_right 0 0 0 11 (93823002524366) true = box27034_15_gram305_right := by decide +kernel

private def box27034_15_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram305_left.bind (run row27034Orientation.signs 6 0x421021b0b260b140b410b310))).map Grid.toRows)
private def box27034_15_gram306_run0 : Option (Grid 12) := box27034_15_gram306_run0Rows.map Grid.ofRows
private theorem box27034_15_gram306_run0_eq : (box27034_15_gram305_left.bind (run row27034Orientation.signs 6 0x421021b0b260b140b410b310)) = box27034_15_gram306_run0 := by decide +kernel

private theorem box27034_15_gram306_run : box27034_15_gram305_left.bind (run row27034Orientation.signs 6 0x421021b0b260b140b410b310) = box27034_15_gram306_run0 :=
  box27034_15_gram306_run0_eq

private def box27034_15_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram306_run0 0 0 0 6 (142265425513499) false).map Grid.toRows)
private def box27034_15_gram306_left : Option (Grid 12) := box27034_15_gram306_leftRows.map Grid.ofRows
private theorem box27034_15_gram306_left_eq : splitChild? row27034Orientation.signs box27034_15_gram306_run0 0 0 0 6 (142265425513499) false = box27034_15_gram306_left := by decide +kernel

private def box27034_15_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram306_run0 0 0 0 6 (142265425513499) true).map Grid.toRows)
private def box27034_15_gram306_right : Option (Grid 12) := box27034_15_gram306_rightRows.map Grid.ofRows
private theorem box27034_15_gram306_right_eq : splitChild? row27034Orientation.signs box27034_15_gram306_run0 0 0 0 6 (142265425513499) true = box27034_15_gram306_right := by decide +kernel

private def box27034_15_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram306_left.bind (run row27034Orientation.signs 2 0x90b6b260))).map Grid.toRows)
private def box27034_15_gram307_run0 : Option (Grid 12) := box27034_15_gram307_run0Rows.map Grid.ofRows
private theorem box27034_15_gram307_run0_eq : (box27034_15_gram306_left.bind (run row27034Orientation.signs 2 0x90b6b260)) = box27034_15_gram307_run0 := by decide +kernel

private theorem box27034_15_gram307_run : box27034_15_gram306_left.bind (run row27034Orientation.signs 2 0x90b6b260) = box27034_15_gram307_run0 :=
  box27034_15_gram307_run0_eq

private def box27034_15_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram307_run0 0 0 4 6 (-142265425513501) false).map Grid.toRows)
private def box27034_15_gram307_left : Option (Grid 12) := box27034_15_gram307_leftRows.map Grid.ofRows
private theorem box27034_15_gram307_left_eq : splitChild? row27034Orientation.signs box27034_15_gram307_run0 0 0 4 6 (-142265425513501) false = box27034_15_gram307_left := by decide +kernel

private def box27034_15_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram307_run0 0 0 4 6 (-142265425513501) true).map Grid.toRows)
private def box27034_15_gram307_right : Option (Grid 12) := box27034_15_gram307_rightRows.map Grid.ofRows
private theorem box27034_15_gram307_right_eq : splitChild? row27034Orientation.signs box27034_15_gram307_run0 0 0 4 6 (-142265425513501) true = box27034_15_gram307_right := by decide +kernel

private def box27034_15_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram307_left.bind (run row27034Orientation.signs 15 0x429692b4b96492b3b963b340634032406310b496936442b0b46063406140))).map Grid.toRows)
private def box27034_15_gram308_run0 : Option (Grid 12) := box27034_15_gram308_run0Rows.map Grid.ofRows
private theorem box27034_15_gram308_run0_eq : (box27034_15_gram307_left.bind (run row27034Orientation.signs 15 0x429692b4b96492b3b963b340634032406310b496936442b0b46063406140)) = box27034_15_gram308_run0 := by decide +kernel

private theorem box27034_15_gram308_run : box27034_15_gram307_left.bind (run row27034Orientation.signs 15 0x429692b4b96492b3b963b340634032406310b496936442b0b46063406140) = box27034_15_gram308_run0 :=
  box27034_15_gram308_run0_eq

def box27034_15_gram308 : Tree 12 := .close 15 0x429692b4b96492b3b963b340634032406310b496936442b0b46063406140
private theorem box27034_15_gram308_checked : box27034_15_gram308.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram307_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram308_run (by decide +kernel)

private def box27034_15_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram307_right.bind (run row27034Orientation.signs 5 0x906292b090b4b964b460))).map Grid.toRows)
private def box27034_15_gram309_run0 : Option (Grid 12) := box27034_15_gram309_run0Rows.map Grid.ofRows
private theorem box27034_15_gram309_run0_eq : (box27034_15_gram307_right.bind (run row27034Orientation.signs 5 0x906292b090b4b964b460)) = box27034_15_gram309_run0 := by decide +kernel

private theorem box27034_15_gram309_run : box27034_15_gram307_right.bind (run row27034Orientation.signs 5 0x906292b090b4b964b460) = box27034_15_gram309_run0 :=
  box27034_15_gram309_run0_eq

def box27034_15_gram309 : Tree 12 := .close 5 0x906292b090b4b964b460
private theorem box27034_15_gram309_checked : box27034_15_gram309.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram307_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram309_run (by decide +kernel)

def box27034_15_gram307 : Tree 12 := .split 2 0x90b6b260 4 6 (-142265425513501) box27034_15_gram308 box27034_15_gram309
private theorem box27034_15_gram307_checked : box27034_15_gram307.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram306_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram307_run box27034_15_gram307_left_eq box27034_15_gram307_right_eq box27034_15_gram308_checked box27034_15_gram309_checked

private def box27034_15_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram306_right.bind (run row27034Orientation.signs 4 0x4231321021b0b260))).map Grid.toRows)
private def box27034_15_gram310_run0 : Option (Grid 12) := box27034_15_gram310_run0Rows.map Grid.ofRows
private theorem box27034_15_gram310_run0_eq : (box27034_15_gram306_right.bind (run row27034Orientation.signs 4 0x4231321021b0b260)) = box27034_15_gram310_run0 := by decide +kernel

private theorem box27034_15_gram310_run : box27034_15_gram306_right.bind (run row27034Orientation.signs 4 0x4231321021b0b260) = box27034_15_gram310_run0 :=
  box27034_15_gram310_run0_eq

private def box27034_15_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram310_run0 0 0 4 6 (-142265425513501) false).map Grid.toRows)
private def box27034_15_gram310_left : Option (Grid 12) := box27034_15_gram310_leftRows.map Grid.ofRows
private theorem box27034_15_gram310_left_eq : splitChild? row27034Orientation.signs box27034_15_gram310_run0 0 0 4 6 (-142265425513501) false = box27034_15_gram310_left := by decide +kernel

private def box27034_15_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram310_run0 0 0 4 6 (-142265425513501) true).map Grid.toRows)
private def box27034_15_gram310_right : Option (Grid 12) := box27034_15_gram310_rightRows.map Grid.ofRows
private theorem box27034_15_gram310_right_eq : splitChild? row27034Orientation.signs box27034_15_gram310_run0 0 0 4 6 (-142265425513501) true = box27034_15_gram310_right := by decide +kernel

private def box27034_15_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram310_left.bind (run row27034Orientation.signs 8 0x6240429692b3b9639364639442606340))).map Grid.toRows)
private def box27034_15_gram311_run0 : Option (Grid 12) := box27034_15_gram311_run0Rows.map Grid.ofRows
private theorem box27034_15_gram311_run0_eq : (box27034_15_gram310_left.bind (run row27034Orientation.signs 8 0x6240429692b3b9639364639442606340)) = box27034_15_gram311_run0 := by decide +kernel

private theorem box27034_15_gram311_run : box27034_15_gram310_left.bind (run row27034Orientation.signs 8 0x6240429692b3b9639364639442606340) = box27034_15_gram311_run0 :=
  box27034_15_gram311_run0_eq

def box27034_15_gram311 : Tree 12 := .close 8 0x6240429692b3b9639364639442606340
private theorem box27034_15_gram311_checked : box27034_15_gram311.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram310_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram311_run (by decide +kernel)

private def box27034_15_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram310_right.bind (run row27034Orientation.signs 6 0x429692b3b963936442606340))).map Grid.toRows)
private def box27034_15_gram312_run0 : Option (Grid 12) := box27034_15_gram312_run0Rows.map Grid.ofRows
private theorem box27034_15_gram312_run0_eq : (box27034_15_gram310_right.bind (run row27034Orientation.signs 6 0x429692b3b963936442606340)) = box27034_15_gram312_run0 := by decide +kernel

private theorem box27034_15_gram312_run : box27034_15_gram310_right.bind (run row27034Orientation.signs 6 0x429692b3b963936442606340) = box27034_15_gram312_run0 :=
  box27034_15_gram312_run0_eq

def box27034_15_gram312 : Tree 12 := .close 6 0x429692b3b963936442606340
private theorem box27034_15_gram312_checked : box27034_15_gram312.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram310_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram312_run (by decide +kernel)

def box27034_15_gram310 : Tree 12 := .split 4 0x4231321021b0b260 4 6 (-142265425513501) box27034_15_gram311 box27034_15_gram312
private theorem box27034_15_gram310_checked : box27034_15_gram310.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram306_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram310_run box27034_15_gram310_left_eq box27034_15_gram310_right_eq box27034_15_gram311_checked box27034_15_gram312_checked

def box27034_15_gram306 : Tree 12 := .split 6 0x421021b0b260b140b410b310 0 6 (142265425513499) box27034_15_gram307 box27034_15_gram310
private theorem box27034_15_gram306_checked : box27034_15_gram306.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram305_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram306_run box27034_15_gram306_left_eq box27034_15_gram306_right_eq box27034_15_gram307_checked box27034_15_gram310_checked

private def box27034_15_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram305_right.bind (run row27034Orientation.signs 5 0x4210321021b0b260b130))).map Grid.toRows)
private def box27034_15_gram313_run0 : Option (Grid 12) := box27034_15_gram313_run0Rows.map Grid.ofRows
private theorem box27034_15_gram313_run0_eq : (box27034_15_gram305_right.bind (run row27034Orientation.signs 5 0x4210321021b0b260b130)) = box27034_15_gram313_run0 := by decide +kernel

private theorem box27034_15_gram313_run : box27034_15_gram305_right.bind (run row27034Orientation.signs 5 0x4210321021b0b260b130) = box27034_15_gram313_run0 :=
  box27034_15_gram313_run0_eq

private def box27034_15_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram313_run0 0 0 0 6 (142265425513499) false).map Grid.toRows)
private def box27034_15_gram313_left : Option (Grid 12) := box27034_15_gram313_leftRows.map Grid.ofRows
private theorem box27034_15_gram313_left_eq : splitChild? row27034Orientation.signs box27034_15_gram313_run0 0 0 0 6 (142265425513499) false = box27034_15_gram313_left := by decide +kernel

private def box27034_15_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram313_run0 0 0 0 6 (142265425513499) true).map Grid.toRows)
private def box27034_15_gram313_right : Option (Grid 12) := box27034_15_gram313_rightRows.map Grid.ofRows
private theorem box27034_15_gram313_right_eq : splitChild? row27034Orientation.signs box27034_15_gram313_run0 0 0 0 6 (142265425513499) true = box27034_15_gram313_right := by decide +kernel

private def box27034_15_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram313_left.bind (run row27034Orientation.signs 4 0xb310b12090b6b260))).map Grid.toRows)
private def box27034_15_gram314_run0 : Option (Grid 12) := box27034_15_gram314_run0Rows.map Grid.ofRows
private theorem box27034_15_gram314_run0_eq : (box27034_15_gram313_left.bind (run row27034Orientation.signs 4 0xb310b12090b6b260)) = box27034_15_gram314_run0 := by decide +kernel

private theorem box27034_15_gram314_run : box27034_15_gram313_left.bind (run row27034Orientation.signs 4 0xb310b12090b6b260) = box27034_15_gram314_run0 :=
  box27034_15_gram314_run0_eq

private def box27034_15_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram314_run0 0 0 4 6 (-142265425513501) false).map Grid.toRows)
private def box27034_15_gram314_left : Option (Grid 12) := box27034_15_gram314_leftRows.map Grid.ofRows
private theorem box27034_15_gram314_left_eq : splitChild? row27034Orientation.signs box27034_15_gram314_run0 0 0 4 6 (-142265425513501) false = box27034_15_gram314_left := by decide +kernel

private def box27034_15_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram314_run0 0 0 4 6 (-142265425513501) true).map Grid.toRows)
private def box27034_15_gram314_right : Option (Grid 12) := box27034_15_gram314_rightRows.map Grid.ofRows
private theorem box27034_15_gram314_right_eq : splitChild? row27034Orientation.signs box27034_15_gram314_run0 0 0 4 6 (-142265425513501) true = box27034_15_gram314_right := by decide +kernel

private def box27034_15_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram314_left.bind (run row27034Orientation.signs 16 0x209692b490b4b96492b3b96342b0b460b410b3106310b4969364b16063406140))).map Grid.toRows)
private def box27034_15_gram315_run0 : Option (Grid 12) := box27034_15_gram315_run0Rows.map Grid.ofRows
private theorem box27034_15_gram315_run0_eq : (box27034_15_gram314_left.bind (run row27034Orientation.signs 16 0x209692b490b4b96492b3b96342b0b460b410b3106310b4969364b16063406140)) = box27034_15_gram315_run0 := by decide +kernel

private theorem box27034_15_gram315_run : box27034_15_gram314_left.bind (run row27034Orientation.signs 16 0x209692b490b4b96492b3b96342b0b460b410b3106310b4969364b16063406140) = box27034_15_gram315_run0 :=
  box27034_15_gram315_run0_eq

def box27034_15_gram315 : Tree 12 := .close 16 0x209692b490b4b96492b3b96342b0b460b410b3106310b4969364b16063406140
private theorem box27034_15_gram315_checked : box27034_15_gram315.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram314_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram315_run (by decide +kernel)

private def box27034_15_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram314_right.bind (run row27034Orientation.signs 17 0x609490649053904390629541504154b0b46092b6b9649364b46350b1b16063406140))).map Grid.toRows)
private def box27034_15_gram316_run0 : Option (Grid 12) := box27034_15_gram316_run0Rows.map Grid.ofRows
private theorem box27034_15_gram316_run0_eq : (box27034_15_gram314_right.bind (run row27034Orientation.signs 17 0x609490649053904390629541504154b0b46092b6b9649364b46350b1b16063406140)) = box27034_15_gram316_run0 := by decide +kernel

private theorem box27034_15_gram316_run : box27034_15_gram314_right.bind (run row27034Orientation.signs 17 0x609490649053904390629541504154b0b46092b6b9649364b46350b1b16063406140) = box27034_15_gram316_run0 :=
  box27034_15_gram316_run0_eq

def box27034_15_gram316 : Tree 12 := .close 17 0x609490649053904390629541504154b0b46092b6b9649364b46350b1b16063406140
private theorem box27034_15_gram316_checked : box27034_15_gram316.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram314_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram316_run (by decide +kernel)

def box27034_15_gram314 : Tree 12 := .split 4 0xb310b12090b6b260 4 6 (-142265425513501) box27034_15_gram315 box27034_15_gram316
private theorem box27034_15_gram314_checked : box27034_15_gram314.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram313_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram314_run box27034_15_gram314_left_eq box27034_15_gram314_right_eq box27034_15_gram315_checked box27034_15_gram316_checked

private def box27034_15_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram313_right.bind (run row27034Orientation.signs 4 0xb310423121b0b260))).map Grid.toRows)
private def box27034_15_gram317_run0 : Option (Grid 12) := box27034_15_gram317_run0Rows.map Grid.ofRows
private theorem box27034_15_gram317_run0_eq : (box27034_15_gram313_right.bind (run row27034Orientation.signs 4 0xb310423121b0b260)) = box27034_15_gram317_run0 := by decide +kernel

private theorem box27034_15_gram317_run : box27034_15_gram313_right.bind (run row27034Orientation.signs 4 0xb310423121b0b260) = box27034_15_gram317_run0 :=
  box27034_15_gram317_run0_eq

private def box27034_15_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram317_run0 0 0 4 6 (-142265425513501) false).map Grid.toRows)
private def box27034_15_gram317_left : Option (Grid 12) := box27034_15_gram317_leftRows.map Grid.ofRows
private theorem box27034_15_gram317_left_eq : splitChild? row27034Orientation.signs box27034_15_gram317_run0 0 0 4 6 (-142265425513501) false = box27034_15_gram317_left := by decide +kernel

private def box27034_15_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram317_run0 0 0 4 6 (-142265425513501) true).map Grid.toRows)
private def box27034_15_gram317_right : Option (Grid 12) := box27034_15_gram317_rightRows.map Grid.ofRows
private theorem box27034_15_gram317_right_eq : splitChild? row27034Orientation.signs box27034_15_gram317_run0 0 0 4 6 (-142265425513501) true = box27034_15_gram317_right := by decide +kernel

private def box27034_15_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram317_left.bind (run row27034Orientation.signs 9 0x6420429692b3b96332109364634063944260))).map Grid.toRows)
private def box27034_15_gram318_run0 : Option (Grid 12) := box27034_15_gram318_run0Rows.map Grid.ofRows
private theorem box27034_15_gram318_run0_eq : (box27034_15_gram317_left.bind (run row27034Orientation.signs 9 0x6420429692b3b96332109364634063944260)) = box27034_15_gram318_run0 := by decide +kernel

private theorem box27034_15_gram318_run : box27034_15_gram317_left.bind (run row27034Orientation.signs 9 0x6420429692b3b96332109364634063944260) = box27034_15_gram318_run0 :=
  box27034_15_gram318_run0_eq

def box27034_15_gram318 : Tree 12 := .close 9 0x6420429692b3b96332109364634063944260
private theorem box27034_15_gram318_checked : box27034_15_gram318.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram317_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram318_run (by decide +kernel)

private def box27034_15_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram317_right.bind (run row27034Orientation.signs 6 0x429692b3b963936442606340))).map Grid.toRows)
private def box27034_15_gram319_run0 : Option (Grid 12) := box27034_15_gram319_run0Rows.map Grid.ofRows
private theorem box27034_15_gram319_run0_eq : (box27034_15_gram317_right.bind (run row27034Orientation.signs 6 0x429692b3b963936442606340)) = box27034_15_gram319_run0 := by decide +kernel

private theorem box27034_15_gram319_run : box27034_15_gram317_right.bind (run row27034Orientation.signs 6 0x429692b3b963936442606340) = box27034_15_gram319_run0 :=
  box27034_15_gram319_run0_eq

def box27034_15_gram319 : Tree 12 := .close 6 0x429692b3b963936442606340
private theorem box27034_15_gram319_checked : box27034_15_gram319.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram317_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram319_run (by decide +kernel)

def box27034_15_gram317 : Tree 12 := .split 4 0xb310423121b0b260 4 6 (-142265425513501) box27034_15_gram318 box27034_15_gram319
private theorem box27034_15_gram317_checked : box27034_15_gram317.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram313_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram317_run box27034_15_gram317_left_eq box27034_15_gram317_right_eq box27034_15_gram318_checked box27034_15_gram319_checked

def box27034_15_gram313 : Tree 12 := .split 5 0x4210321021b0b260b130 0 6 (142265425513499) box27034_15_gram314 box27034_15_gram317
private theorem box27034_15_gram313_checked : box27034_15_gram313.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram305_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram313_run box27034_15_gram313_left_eq box27034_15_gram313_right_eq box27034_15_gram314_checked box27034_15_gram317_checked

def box27034_15_gram305 : Tree 12 := .split 0 0x0 0 11 (93823002524366) box27034_15_gram306 box27034_15_gram313
private theorem box27034_15_gram305_checked : box27034_15_gram305.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram293_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram305_run box27034_15_gram305_left_eq box27034_15_gram305_right_eq box27034_15_gram306_checked box27034_15_gram313_checked

def box27034_15_gram293 : Tree 12 := .split 0 0x0 4 6 (-164743236225480) box27034_15_gram294 box27034_15_gram305
private theorem box27034_15_gram293_checked : box27034_15_gram293.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram292_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram293_run box27034_15_gram293_left_eq box27034_15_gram293_right_eq box27034_15_gram294_checked box27034_15_gram305_checked

private def box27034_15_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram292_right.bind (run row27034Orientation.signs 2 0x42606120))).map Grid.toRows)
private def box27034_15_gram320_run0 : Option (Grid 12) := box27034_15_gram320_run0Rows.map Grid.ofRows
private theorem box27034_15_gram320_run0_eq : (box27034_15_gram292_right.bind (run row27034Orientation.signs 2 0x42606120)) = box27034_15_gram320_run0 := by decide +kernel

private theorem box27034_15_gram320_run : box27034_15_gram292_right.bind (run row27034Orientation.signs 2 0x42606120) = box27034_15_gram320_run0 :=
  box27034_15_gram320_run0_eq

private def box27034_15_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram320_run0 0 0 4 6 (-164743236225480) false).map Grid.toRows)
private def box27034_15_gram320_left : Option (Grid 12) := box27034_15_gram320_leftRows.map Grid.ofRows
private theorem box27034_15_gram320_left_eq : splitChild? row27034Orientation.signs box27034_15_gram320_run0 0 0 4 6 (-164743236225480) false = box27034_15_gram320_left := by decide +kernel

private def box27034_15_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram320_run0 0 0 4 6 (-164743236225480) true).map Grid.toRows)
private def box27034_15_gram320_right : Option (Grid 12) := box27034_15_gram320_rightRows.map Grid.ofRows
private theorem box27034_15_gram320_right_eq : splitChild? row27034Orientation.signs box27034_15_gram320_run0 0 0 4 6 (-164743236225480) true = box27034_15_gram320_right := by decide +kernel

private def box27034_15_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram320_left.bind (run row27034Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27034_15_gram321_run0 : Option (Grid 12) := box27034_15_gram321_run0Rows.map Grid.ofRows
private theorem box27034_15_gram321_run0_eq : (box27034_15_gram320_left.bind (run row27034Orientation.signs 1 0x6041)) = box27034_15_gram321_run0 := by decide +kernel

private theorem box27034_15_gram321_run : box27034_15_gram320_left.bind (run row27034Orientation.signs 1 0x6041) = box27034_15_gram321_run0 :=
  box27034_15_gram321_run0_eq

def box27034_15_gram321 : Tree 12 := .close 1 0x6041
private theorem box27034_15_gram321_checked : box27034_15_gram321.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram320_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram321_run (by decide +kernel)

private theorem box27034_15_gram322_run : box27034_15_gram320_right.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram320_right :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram320_right

private def box27034_15_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram320_right 0 0 0 11 (93823002524366) false).map Grid.toRows)
private def box27034_15_gram322_left : Option (Grid 12) := box27034_15_gram322_leftRows.map Grid.ofRows
private theorem box27034_15_gram322_left_eq : splitChild? row27034Orientation.signs box27034_15_gram320_right 0 0 0 11 (93823002524366) false = box27034_15_gram322_left := by decide +kernel

private def box27034_15_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram320_right 0 0 0 11 (93823002524366) true).map Grid.toRows)
private def box27034_15_gram322_right : Option (Grid 12) := box27034_15_gram322_rightRows.map Grid.ofRows
private theorem box27034_15_gram322_right_eq : splitChild? row27034Orientation.signs box27034_15_gram320_right 0 0 0 11 (93823002524366) true = box27034_15_gram322_right := by decide +kernel

private def box27034_15_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram322_left.bind (run row27034Orientation.signs 2 0xb410b310))).map Grid.toRows)
private def box27034_15_gram323_run0 : Option (Grid 12) := box27034_15_gram323_run0Rows.map Grid.ofRows
private theorem box27034_15_gram323_run0_eq : (box27034_15_gram322_left.bind (run row27034Orientation.signs 2 0xb410b310)) = box27034_15_gram323_run0 := by decide +kernel

private theorem box27034_15_gram323_run : box27034_15_gram322_left.bind (run row27034Orientation.signs 2 0xb410b310) = box27034_15_gram323_run0 :=
  box27034_15_gram323_run0_eq

private def box27034_15_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram323_run0 0 0 0 6 (187221046937459) false).map Grid.toRows)
private def box27034_15_gram323_left : Option (Grid 12) := box27034_15_gram323_leftRows.map Grid.ofRows
private theorem box27034_15_gram323_left_eq : splitChild? row27034Orientation.signs box27034_15_gram323_run0 0 0 0 6 (187221046937459) false = box27034_15_gram323_left := by decide +kernel

private def box27034_15_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram323_run0 0 0 0 6 (187221046937459) true).map Grid.toRows)
private def box27034_15_gram323_right : Option (Grid 12) := box27034_15_gram323_rightRows.map Grid.ofRows
private theorem box27034_15_gram323_right_eq : splitChild? row27034Orientation.signs box27034_15_gram323_run0 0 0 0 6 (187221046937459) true = box27034_15_gram323_right := by decide +kernel

private def box27034_15_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram323_left.bind (run row27034Orientation.signs 4 0x321021b0b140b260))).map Grid.toRows)
private def box27034_15_gram324_run0 : Option (Grid 12) := box27034_15_gram324_run0Rows.map Grid.ofRows
private theorem box27034_15_gram324_run0_eq : (box27034_15_gram323_left.bind (run row27034Orientation.signs 4 0x321021b0b140b260)) = box27034_15_gram324_run0 := by decide +kernel

private theorem box27034_15_gram324_run : box27034_15_gram323_left.bind (run row27034Orientation.signs 4 0x321021b0b140b260) = box27034_15_gram324_run0 :=
  box27034_15_gram324_run0_eq

private def box27034_15_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram324_run0 0 0 4 6 (-142265425513501) false).map Grid.toRows)
private def box27034_15_gram324_left : Option (Grid 12) := box27034_15_gram324_leftRows.map Grid.ofRows
private theorem box27034_15_gram324_left_eq : splitChild? row27034Orientation.signs box27034_15_gram324_run0 0 0 4 6 (-142265425513501) false = box27034_15_gram324_left := by decide +kernel

private def box27034_15_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram324_run0 0 0 4 6 (-142265425513501) true).map Grid.toRows)
private def box27034_15_gram324_right : Option (Grid 12) := box27034_15_gram324_rightRows.map Grid.ofRows
private theorem box27034_15_gram324_right_eq : splitChild? row27034Orientation.signs box27034_15_gram324_run0 0 0 4 6 (-142265425513501) true = box27034_15_gram324_right := by decide +kernel

private def box27034_15_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram324_left.bind (run row27034Orientation.signs 13 0x42304296329692b3b96342313210936421b0b1406394b4606340))).map Grid.toRows)
private def box27034_15_gram325_run0 : Option (Grid 12) := box27034_15_gram325_run0Rows.map Grid.ofRows
private theorem box27034_15_gram325_run0_eq : (box27034_15_gram324_left.bind (run row27034Orientation.signs 13 0x42304296329692b3b96342313210936421b0b1406394b4606340)) = box27034_15_gram325_run0 := by decide +kernel

private theorem box27034_15_gram325_run : box27034_15_gram324_left.bind (run row27034Orientation.signs 13 0x42304296329692b3b96342313210936421b0b1406394b4606340) = box27034_15_gram325_run0 :=
  box27034_15_gram325_run0_eq

def box27034_15_gram325 : Tree 12 := .close 13 0x42304296329692b3b96342313210936421b0b1406394b4606340
private theorem box27034_15_gram325_checked : box27034_15_gram325.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram324_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram325_run (by decide +kernel)

private def box27034_15_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram324_right.bind (run row27034Orientation.signs 12 0x429692b4b964423121b0b140b420429692b3b96393646340))).map Grid.toRows)
private def box27034_15_gram326_run0 : Option (Grid 12) := box27034_15_gram326_run0Rows.map Grid.ofRows
private theorem box27034_15_gram326_run0_eq : (box27034_15_gram324_right.bind (run row27034Orientation.signs 12 0x429692b4b964423121b0b140b420429692b3b96393646340)) = box27034_15_gram326_run0 := by decide +kernel

private theorem box27034_15_gram326_run : box27034_15_gram324_right.bind (run row27034Orientation.signs 12 0x429692b4b964423121b0b140b420429692b3b96393646340) = box27034_15_gram326_run0 :=
  box27034_15_gram326_run0_eq

def box27034_15_gram326 : Tree 12 := .close 12 0x429692b4b964423121b0b140b420429692b3b96393646340
private theorem box27034_15_gram326_checked : box27034_15_gram326.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram324_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram326_run (by decide +kernel)

def box27034_15_gram324 : Tree 12 := .split 4 0x321021b0b140b260 4 6 (-142265425513501) box27034_15_gram325 box27034_15_gram326
private theorem box27034_15_gram324_checked : box27034_15_gram324.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram323_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram324_run box27034_15_gram324_left_eq box27034_15_gram324_right_eq box27034_15_gram325_checked box27034_15_gram326_checked

private def box27034_15_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram323_right.bind (run row27034Orientation.signs 16 0x32404296326192314231321093649164643121b0b1406310b460b26061406120))).map Grid.toRows)
private def box27034_15_gram327_run0 : Option (Grid 12) := box27034_15_gram327_run0Rows.map Grid.ofRows
private theorem box27034_15_gram327_run0_eq : (box27034_15_gram323_right.bind (run row27034Orientation.signs 16 0x32404296326192314231321093649164643121b0b1406310b460b26061406120)) = box27034_15_gram327_run0 := by decide +kernel

private theorem box27034_15_gram327_run : box27034_15_gram323_right.bind (run row27034Orientation.signs 16 0x32404296326192314231321093649164643121b0b1406310b460b26061406120) = box27034_15_gram327_run0 :=
  box27034_15_gram327_run0_eq

def box27034_15_gram327 : Tree 12 := .close 16 0x32404296326192314231321093649164643121b0b1406310b460b26061406120
private theorem box27034_15_gram327_checked : box27034_15_gram327.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram323_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram327_run (by decide +kernel)

def box27034_15_gram323 : Tree 12 := .split 2 0xb410b310 0 6 (187221046937459) box27034_15_gram324 box27034_15_gram327
private theorem box27034_15_gram323_checked : box27034_15_gram323.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram322_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram323_run box27034_15_gram323_left_eq box27034_15_gram323_right_eq box27034_15_gram324_checked box27034_15_gram327_checked

private def box27034_15_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram322_right.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_15_gram328_run0 : Option (Grid 12) := box27034_15_gram328_run0Rows.map Grid.ofRows
private theorem box27034_15_gram328_run0_eq : (box27034_15_gram322_right.bind (run row27034Orientation.signs 1 0xb130)) = box27034_15_gram328_run0 := by decide +kernel

private theorem box27034_15_gram328_run : box27034_15_gram322_right.bind (run row27034Orientation.signs 1 0xb130) = box27034_15_gram328_run0 :=
  box27034_15_gram328_run0_eq

private def box27034_15_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram328_run0 0 0 0 6 (187221046937459) false).map Grid.toRows)
private def box27034_15_gram328_left : Option (Grid 12) := box27034_15_gram328_leftRows.map Grid.ofRows
private theorem box27034_15_gram328_left_eq : splitChild? row27034Orientation.signs box27034_15_gram328_run0 0 0 0 6 (187221046937459) false = box27034_15_gram328_left := by decide +kernel

private def box27034_15_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram328_run0 0 0 0 6 (187221046937459) true).map Grid.toRows)
private def box27034_15_gram328_right : Option (Grid 12) := box27034_15_gram328_rightRows.map Grid.ofRows
private theorem box27034_15_gram328_right_eq : splitChild? row27034Orientation.signs box27034_15_gram328_run0 0 0 0 6 (187221046937459) true = box27034_15_gram328_right := by decide +kernel

private def box27034_15_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram328_left.bind (run row27034Orientation.signs 8 0x423142b0b410b310321021b0b120b260))).map Grid.toRows)
private def box27034_15_gram329_run0 : Option (Grid 12) := box27034_15_gram329_run0Rows.map Grid.ofRows
private theorem box27034_15_gram329_run0_eq : (box27034_15_gram328_left.bind (run row27034Orientation.signs 8 0x423142b0b410b310321021b0b120b260)) = box27034_15_gram329_run0 := by decide +kernel

private theorem box27034_15_gram329_run : box27034_15_gram328_left.bind (run row27034Orientation.signs 8 0x423142b0b410b310321021b0b120b260) = box27034_15_gram329_run0 :=
  box27034_15_gram329_run0_eq

private def box27034_15_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram329_run0 0 0 4 6 (-142265425513501) false).map Grid.toRows)
private def box27034_15_gram329_left : Option (Grid 12) := box27034_15_gram329_leftRows.map Grid.ofRows
private theorem box27034_15_gram329_left_eq : splitChild? row27034Orientation.signs box27034_15_gram329_run0 0 0 4 6 (-142265425513501) false = box27034_15_gram329_left := by decide +kernel

private def box27034_15_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram329_run0 0 0 4 6 (-142265425513501) true).map Grid.toRows)
private def box27034_15_gram329_right : Option (Grid 12) := box27034_15_gram329_rightRows.map Grid.ofRows
private theorem box27034_15_gram329_right_eq : splitChild? row27034Orientation.signs box27034_15_gram329_run0 0 0 4 6 (-142265425513501) true = box27034_15_gram329_right := by decide +kernel

private def box27034_15_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram329_left.bind (run row27034Orientation.signs 17 0x4296926492314231214032104296936492b3b96321b0b140639493649164b4606340))).map Grid.toRows)
private def box27034_15_gram330_run0 : Option (Grid 12) := box27034_15_gram330_run0Rows.map Grid.ofRows
private theorem box27034_15_gram330_run0_eq : (box27034_15_gram329_left.bind (run row27034Orientation.signs 17 0x4296926492314231214032104296936492b3b96321b0b140639493649164b4606340)) = box27034_15_gram330_run0 := by decide +kernel

private theorem box27034_15_gram330_run : box27034_15_gram329_left.bind (run row27034Orientation.signs 17 0x4296926492314231214032104296936492b3b96321b0b140639493649164b4606340) = box27034_15_gram330_run0 :=
  box27034_15_gram330_run0_eq

def box27034_15_gram330 : Tree 12 := .close 17 0x4296926492314231214032104296936492b3b96321b0b140639493649164b4606340
private theorem box27034_15_gram330_checked : box27034_15_gram330.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram329_left = true :=
  Tree.checkToFrom_close_eq box27034_15_gram330_run (by decide +kernel)

private def box27034_15_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram329_right.bind (run row27034Orientation.signs 6 0x6240429692b3b96393646340))).map Grid.toRows)
private def box27034_15_gram331_run0 : Option (Grid 12) := box27034_15_gram331_run0Rows.map Grid.ofRows
private theorem box27034_15_gram331_run0_eq : (box27034_15_gram329_right.bind (run row27034Orientation.signs 6 0x6240429692b3b96393646340)) = box27034_15_gram331_run0 := by decide +kernel

private theorem box27034_15_gram331_run : box27034_15_gram329_right.bind (run row27034Orientation.signs 6 0x6240429692b3b96393646340) = box27034_15_gram331_run0 :=
  box27034_15_gram331_run0_eq

def box27034_15_gram331 : Tree 12 := .close 6 0x6240429692b3b96393646340
private theorem box27034_15_gram331_checked : box27034_15_gram331.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram329_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram331_run (by decide +kernel)

def box27034_15_gram329 : Tree 12 := .split 8 0x423142b0b410b310321021b0b120b260 4 6 (-142265425513501) box27034_15_gram330 box27034_15_gram331
private theorem box27034_15_gram329_checked : box27034_15_gram329.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram328_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram329_run box27034_15_gram329_left_eq box27034_15_gram329_right_eq box27034_15_gram330_checked box27034_15_gram331_checked

private def box27034_15_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram328_right.bind (run row27034Orientation.signs 18 0x432132404296923142313210936491643261643121b0b140b1206310b460b26061406120))).map Grid.toRows)
private def box27034_15_gram332_run0 : Option (Grid 12) := box27034_15_gram332_run0Rows.map Grid.ofRows
private theorem box27034_15_gram332_run0_eq : (box27034_15_gram328_right.bind (run row27034Orientation.signs 18 0x432132404296923142313210936491643261643121b0b140b1206310b460b26061406120)) = box27034_15_gram332_run0 := by decide +kernel

private theorem box27034_15_gram332_run : box27034_15_gram328_right.bind (run row27034Orientation.signs 18 0x432132404296923142313210936491643261643121b0b140b1206310b460b26061406120) = box27034_15_gram332_run0 :=
  box27034_15_gram332_run0_eq

def box27034_15_gram332 : Tree 12 := .close 18 0x432132404296923142313210936491643261643121b0b140b1206310b460b26061406120
private theorem box27034_15_gram332_checked : box27034_15_gram332.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram328_right = true :=
  Tree.checkToFrom_close_eq box27034_15_gram332_run (by decide +kernel)

def box27034_15_gram328 : Tree 12 := .split 1 0xb130 0 6 (187221046937459) box27034_15_gram329 box27034_15_gram332
private theorem box27034_15_gram328_checked : box27034_15_gram328.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram322_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram328_run box27034_15_gram328_left_eq box27034_15_gram328_right_eq box27034_15_gram329_checked box27034_15_gram332_checked

def box27034_15_gram322 : Tree 12 := .split 0 0x0 0 11 (93823002524366) box27034_15_gram323 box27034_15_gram328
private theorem box27034_15_gram322_checked : box27034_15_gram322.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram320_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram322_run box27034_15_gram322_left_eq box27034_15_gram322_right_eq box27034_15_gram323_checked box27034_15_gram328_checked

def box27034_15_gram320 : Tree 12 := .split 2 0x42606120 4 6 (-164743236225480) box27034_15_gram321 box27034_15_gram322
private theorem box27034_15_gram320_checked : box27034_15_gram320.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram292_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram320_run box27034_15_gram320_left_eq box27034_15_gram320_right_eq box27034_15_gram321_checked box27034_15_gram322_checked

def box27034_15_gram292 : Tree 12 := .split 0 0x0 0 6 (164743236225479) box27034_15_gram293 box27034_15_gram320
private theorem box27034_15_gram292_checked : box27034_15_gram292.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram256_right = true :=
  Tree.checkToFrom_split_eq box27034_15_gram292_run box27034_15_gram292_left_eq box27034_15_gram292_right_eq box27034_15_gram293_checked box27034_15_gram320_checked

def box27034_15_gram256 : Tree 12 := .split 2 0xb4966394 0 11 (70647831499352) box27034_15_gram257 box27034_15_gram292
theorem box27034_15_gram256_checked : box27034_15_gram256.checkToFrom row27034Orientation.signs (fun _ => false) box27034_15_gram255_left = true :=
  Tree.checkToFrom_split_eq box27034_15_gram256_run box27034_15_gram256_left_eq box27034_15_gram256_right_eq box27034_15_gram257_checked box27034_15_gram292_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
