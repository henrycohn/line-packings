module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box01.Bounds

/-! # Gram checks for row 27034 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27034_1_gram257_run : box27034_1_gram181_right.bind (run row27034Orientation.signs 0 0x0) = box27034_1_gram181_right :=
  run_from_zero row27034Orientation.signs 0 box27034_1_gram181_right

private def box27034_1_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram181_right 0 0 0 11 (61158944150461) false).map Grid.toRows)
private def box27034_1_gram257_left : Option (Grid 12) := box27034_1_gram257_leftRows.map Grid.ofRows
private theorem box27034_1_gram257_left_eq : splitChild? row27034Orientation.signs box27034_1_gram181_right 0 0 0 11 (61158944150461) false = box27034_1_gram257_left := by decide +kernel

private def box27034_1_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram181_right 0 0 0 11 (61158944150461) true).map Grid.toRows)
private def box27034_1_gram257_right : Option (Grid 12) := box27034_1_gram257_rightRows.map Grid.ofRows
private theorem box27034_1_gram257_right_eq : splitChild? row27034Orientation.signs box27034_1_gram181_right 0 0 0 11 (61158944150461) true = box27034_1_gram257_right := by decide +kernel

private def box27034_1_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram257_left.bind (run row27034Orientation.signs 1 0xb430))).map Grid.toRows)
private def box27034_1_gram258_run0 : Option (Grid 12) := box27034_1_gram258_run0Rows.map Grid.ofRows
private theorem box27034_1_gram258_run0_eq : (box27034_1_gram257_left.bind (run row27034Orientation.signs 1 0xb430)) = box27034_1_gram258_run0 := by decide +kernel

private theorem box27034_1_gram258_run : box27034_1_gram257_left.bind (run row27034Orientation.signs 1 0xb430) = box27034_1_gram258_run0 :=
  box27034_1_gram258_run0_eq

private def box27034_1_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram258_run0 0 0 0 6 (157065249771694) false).map Grid.toRows)
private def box27034_1_gram258_left : Option (Grid 12) := box27034_1_gram258_leftRows.map Grid.ofRows
private theorem box27034_1_gram258_left_eq : splitChild? row27034Orientation.signs box27034_1_gram258_run0 0 0 0 6 (157065249771694) false = box27034_1_gram258_left := by decide +kernel

private def box27034_1_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram258_run0 0 0 0 6 (157065249771694) true).map Grid.toRows)
private def box27034_1_gram258_right : Option (Grid 12) := box27034_1_gram258_rightRows.map Grid.ofRows
private theorem box27034_1_gram258_right_eq : splitChild? row27034Orientation.signs box27034_1_gram258_run0 0 0 0 6 (157065249771694) true = box27034_1_gram258_right := by decide +kernel

private def box27034_1_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram258_left.bind (run row27034Orientation.signs 3 0xb26061406320))).map Grid.toRows)
private def box27034_1_gram259_run0 : Option (Grid 12) := box27034_1_gram259_run0Rows.map Grid.ofRows
private theorem box27034_1_gram259_run0_eq : (box27034_1_gram258_left.bind (run row27034Orientation.signs 3 0xb26061406320)) = box27034_1_gram259_run0 := by decide +kernel

private theorem box27034_1_gram259_run : box27034_1_gram258_left.bind (run row27034Orientation.signs 3 0xb26061406320) = box27034_1_gram259_run0 :=
  box27034_1_gram259_run0_eq

private def box27034_1_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram259_run0 0 0 4 6 (-62142239410325) false).map Grid.toRows)
private def box27034_1_gram259_left : Option (Grid 12) := box27034_1_gram259_leftRows.map Grid.ofRows
private theorem box27034_1_gram259_left_eq : splitChild? row27034Orientation.signs box27034_1_gram259_run0 0 0 4 6 (-62142239410325) false = box27034_1_gram259_left := by decide +kernel

private def box27034_1_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram259_run0 0 0 4 6 (-62142239410325) true).map Grid.toRows)
private def box27034_1_gram259_right : Option (Grid 12) := box27034_1_gram259_rightRows.map Grid.ofRows
private theorem box27034_1_gram259_right_eq : splitChild? row27034Orientation.signs box27034_1_gram259_run0 0 0 4 6 (-62142239410325) true = box27034_1_gram259_right := by decide +kernel

private theorem box27034_1_gram260_run : box27034_1_gram259_left.bind (run row27034Orientation.signs 0 0x0) = box27034_1_gram259_left :=
  run_from_zero row27034Orientation.signs 0 box27034_1_gram259_left

private def box27034_1_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram259_left 0 0 0 11 (37264309016808) false).map Grid.toRows)
private def box27034_1_gram260_left : Option (Grid 12) := box27034_1_gram260_leftRows.map Grid.ofRows
private theorem box27034_1_gram260_left_eq : splitChild? row27034Orientation.signs box27034_1_gram259_left 0 0 0 11 (37264309016808) false = box27034_1_gram260_left := by decide +kernel

private def box27034_1_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram259_left 0 0 0 11 (37264309016808) true).map Grid.toRows)
private def box27034_1_gram260_right : Option (Grid 12) := box27034_1_gram260_rightRows.map Grid.ofRows
private theorem box27034_1_gram260_right_eq : splitChild? row27034Orientation.signs box27034_1_gram259_left 0 0 0 11 (37264309016808) true = box27034_1_gram260_right := by decide +kernel

private def box27034_1_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram260_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_1_gram261_run0 : Option (Grid 12) := box27034_1_gram261_run0Rows.map Grid.ofRows
private theorem box27034_1_gram261_run0_eq : (box27034_1_gram260_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_1_gram261_run0 := by decide +kernel

private theorem box27034_1_gram261_run : box27034_1_gram260_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_1_gram261_run0 :=
  box27034_1_gram261_run0_eq

private def box27034_1_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram261_run0 0 0 0 6 (133334497181351) false).map Grid.toRows)
private def box27034_1_gram261_left : Option (Grid 12) := box27034_1_gram261_leftRows.map Grid.ofRows
private theorem box27034_1_gram261_left_eq : splitChild? row27034Orientation.signs box27034_1_gram261_run0 0 0 0 6 (133334497181351) false = box27034_1_gram261_left := by decide +kernel

private def box27034_1_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram261_run0 0 0 0 6 (133334497181351) true).map Grid.toRows)
private def box27034_1_gram261_right : Option (Grid 12) := box27034_1_gram261_rightRows.map Grid.ofRows
private theorem box27034_1_gram261_right_eq : splitChild? row27034Orientation.signs box27034_1_gram261_run0 0 0 0 6 (133334497181351) true = box27034_1_gram261_right := by decide +kernel

private def box27034_1_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram261_left.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260))).map Grid.toRows)
private def box27034_1_gram262_run0 : Option (Grid 12) := box27034_1_gram262_run0Rows.map Grid.ofRows
private theorem box27034_1_gram262_run0_eq : (box27034_1_gram261_left.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260)) = box27034_1_gram262_run0 := by decide +kernel

private theorem box27034_1_gram262_run : box27034_1_gram261_left.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260) = box27034_1_gram262_run0 :=
  box27034_1_gram262_run0_eq

def box27034_1_gram262 : Tree 12 := .close 6 0x64204296926442b0b460b260
private theorem box27034_1_gram262_checked : box27034_1_gram262.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram261_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram262_run (by decide +kernel)

private def box27034_1_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram261_right.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260))).map Grid.toRows)
private def box27034_1_gram263_run0 : Option (Grid 12) := box27034_1_gram263_run0Rows.map Grid.ofRows
private theorem box27034_1_gram263_run0_eq : (box27034_1_gram261_right.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260)) = box27034_1_gram263_run0 := by decide +kernel

private theorem box27034_1_gram263_run : box27034_1_gram261_right.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260) = box27034_1_gram263_run0 :=
  box27034_1_gram263_run0_eq

def box27034_1_gram263 : Tree 12 := .close 5 0x4296926442b0b460b260
private theorem box27034_1_gram263_checked : box27034_1_gram263.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram261_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram263_run (by decide +kernel)

def box27034_1_gram261 : Tree 12 := .split 1 0xb410 0 6 (133334497181351) box27034_1_gram262 box27034_1_gram263
private theorem box27034_1_gram261_checked : box27034_1_gram261.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram260_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram261_run box27034_1_gram261_left_eq box27034_1_gram261_right_eq box27034_1_gram262_checked box27034_1_gram263_checked

private def box27034_1_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram260_right.bind (run row27034Orientation.signs 6 0x421021b0b260b430b130b410))).map Grid.toRows)
private def box27034_1_gram264_run0 : Option (Grid 12) := box27034_1_gram264_run0Rows.map Grid.ofRows
private theorem box27034_1_gram264_run0_eq : (box27034_1_gram260_right.bind (run row27034Orientation.signs 6 0x421021b0b260b430b130b410)) = box27034_1_gram264_run0 := by decide +kernel

private theorem box27034_1_gram264_run : box27034_1_gram260_right.bind (run row27034Orientation.signs 6 0x421021b0b260b430b130b410) = box27034_1_gram264_run0 :=
  box27034_1_gram264_run0_eq

private def box27034_1_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram264_run0 0 0 0 6 (133334497181351) false).map Grid.toRows)
private def box27034_1_gram264_left : Option (Grid 12) := box27034_1_gram264_leftRows.map Grid.ofRows
private theorem box27034_1_gram264_left_eq : splitChild? row27034Orientation.signs box27034_1_gram264_run0 0 0 0 6 (133334497181351) false = box27034_1_gram264_left := by decide +kernel

private def box27034_1_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram264_run0 0 0 0 6 (133334497181351) true).map Grid.toRows)
private def box27034_1_gram264_right : Option (Grid 12) := box27034_1_gram264_rightRows.map Grid.ofRows
private theorem box27034_1_gram264_right_eq : splitChild? row27034Orientation.signs box27034_1_gram264_run0 0 0 0 6 (133334497181351) true = box27034_1_gram264_right := by decide +kernel

private def box27034_1_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram264_left.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260))).map Grid.toRows)
private def box27034_1_gram265_run0 : Option (Grid 12) := box27034_1_gram265_run0Rows.map Grid.ofRows
private theorem box27034_1_gram265_run0_eq : (box27034_1_gram264_left.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260)) = box27034_1_gram265_run0 := by decide +kernel

private theorem box27034_1_gram265_run : box27034_1_gram264_left.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260) = box27034_1_gram265_run0 :=
  box27034_1_gram265_run0_eq

def box27034_1_gram265 : Tree 12 := .close 5 0x4296926442b0b460b260
private theorem box27034_1_gram265_checked : box27034_1_gram265.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram264_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram265_run (by decide +kernel)

private def box27034_1_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram264_right.bind (run row27034Orientation.signs 6 0x642042969264426042b0b260))).map Grid.toRows)
private def box27034_1_gram266_run0 : Option (Grid 12) := box27034_1_gram266_run0Rows.map Grid.ofRows
private theorem box27034_1_gram266_run0_eq : (box27034_1_gram264_right.bind (run row27034Orientation.signs 6 0x642042969264426042b0b260)) = box27034_1_gram266_run0 := by decide +kernel

private theorem box27034_1_gram266_run : box27034_1_gram264_right.bind (run row27034Orientation.signs 6 0x642042969264426042b0b260) = box27034_1_gram266_run0 :=
  box27034_1_gram266_run0_eq

def box27034_1_gram266 : Tree 12 := .close 6 0x642042969264426042b0b260
private theorem box27034_1_gram266_checked : box27034_1_gram266.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram264_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram266_run (by decide +kernel)

def box27034_1_gram264 : Tree 12 := .split 6 0x421021b0b260b430b130b410 0 6 (133334497181351) box27034_1_gram265 box27034_1_gram266
private theorem box27034_1_gram264_checked : box27034_1_gram264.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram260_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram264_run box27034_1_gram264_left_eq box27034_1_gram264_right_eq box27034_1_gram265_checked box27034_1_gram266_checked

def box27034_1_gram260 : Tree 12 := .split 0 0x0 0 11 (37264309016808) box27034_1_gram261 box27034_1_gram264
private theorem box27034_1_gram260_checked : box27034_1_gram260.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram259_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram260_run box27034_1_gram260_left_eq box27034_1_gram260_right_eq box27034_1_gram261_checked box27034_1_gram264_checked

private def box27034_1_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram259_right.bind (run row27034Orientation.signs 22 0xb05454b0b460b4506042504154b042b0b460b4635041b31050b1b16061405463614363406310429661436340))).map Grid.toRows)
private def box27034_1_gram267_run0 : Option (Grid 12) := box27034_1_gram267_run0Rows.map Grid.ofRows
private theorem box27034_1_gram267_run0_eq : (box27034_1_gram259_right.bind (run row27034Orientation.signs 22 0xb05454b0b460b4506042504154b042b0b460b4635041b31050b1b16061405463614363406310429661436340)) = box27034_1_gram267_run0 := by decide +kernel

private theorem box27034_1_gram267_run : box27034_1_gram259_right.bind (run row27034Orientation.signs 22 0xb05454b0b460b4506042504154b042b0b460b4635041b31050b1b16061405463614363406310429661436340) = box27034_1_gram267_run0 :=
  box27034_1_gram267_run0_eq

def box27034_1_gram267 : Tree 12 := .close 22 0xb05454b0b460b4506042504154b042b0b460b4635041b31050b1b16061405463614363406310429661436340
private theorem box27034_1_gram267_checked : box27034_1_gram267.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram259_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram267_run (by decide +kernel)

def box27034_1_gram259 : Tree 12 := .split 3 0xb26061406320 4 6 (-62142239410325) box27034_1_gram260 box27034_1_gram267
private theorem box27034_1_gram259_checked : box27034_1_gram259.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram258_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram259_run box27034_1_gram259_left_eq box27034_1_gram259_right_eq box27034_1_gram260_checked box27034_1_gram267_checked

private def box27034_1_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram258_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_1_gram268_run0 : Option (Grid 12) := box27034_1_gram268_run0Rows.map Grid.ofRows
private theorem box27034_1_gram268_run0_eq : (box27034_1_gram258_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_1_gram268_run0 := by decide +kernel

private theorem box27034_1_gram268_run : box27034_1_gram258_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_1_gram268_run0 :=
  box27034_1_gram268_run0_eq

private def box27034_1_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram268_run0 0 0 4 6 (-62142239410325) false).map Grid.toRows)
private def box27034_1_gram268_left : Option (Grid 12) := box27034_1_gram268_leftRows.map Grid.ofRows
private theorem box27034_1_gram268_left_eq : splitChild? row27034Orientation.signs box27034_1_gram268_run0 0 0 4 6 (-62142239410325) false = box27034_1_gram268_left := by decide +kernel

private def box27034_1_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram268_run0 0 0 4 6 (-62142239410325) true).map Grid.toRows)
private def box27034_1_gram268_right : Option (Grid 12) := box27034_1_gram268_rightRows.map Grid.ofRows
private theorem box27034_1_gram268_right_eq : splitChild? row27034Orientation.signs box27034_1_gram268_run0 0 0 4 6 (-62142239410325) true = box27034_1_gram268_right := by decide +kernel

private def box27034_1_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram268_left.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_1_gram269_run0 : Option (Grid 12) := box27034_1_gram269_run0Rows.map Grid.ofRows
private theorem box27034_1_gram269_run0_eq : (box27034_1_gram268_left.bind (run row27034Orientation.signs 1 0x4296)) = box27034_1_gram269_run0 := by decide +kernel

private theorem box27034_1_gram269_run : box27034_1_gram268_left.bind (run row27034Orientation.signs 1 0x4296) = box27034_1_gram269_run0 :=
  box27034_1_gram269_run0_eq

private def box27034_1_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram269_run0 0 0 0 6 (180796002362036) false).map Grid.toRows)
private def box27034_1_gram269_left : Option (Grid 12) := box27034_1_gram269_leftRows.map Grid.ofRows
private theorem box27034_1_gram269_left_eq : splitChild? row27034Orientation.signs box27034_1_gram269_run0 0 0 0 6 (180796002362036) false = box27034_1_gram269_left := by decide +kernel

private def box27034_1_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram269_run0 0 0 0 6 (180796002362036) true).map Grid.toRows)
private def box27034_1_gram269_right : Option (Grid 12) := box27034_1_gram269_rightRows.map Grid.ofRows
private theorem box27034_1_gram269_right_eq : splitChild? row27034Orientation.signs box27034_1_gram269_run0 0 0 0 6 (180796002362036) true = box27034_1_gram269_right := by decide +kernel

private def box27034_1_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram269_left.bind (run row27034Orientation.signs 7 0x6420429692644260421021606140))).map Grid.toRows)
private def box27034_1_gram270_run0 : Option (Grid 12) := box27034_1_gram270_run0Rows.map Grid.ofRows
private theorem box27034_1_gram270_run0_eq : (box27034_1_gram269_left.bind (run row27034Orientation.signs 7 0x6420429692644260421021606140)) = box27034_1_gram270_run0 := by decide +kernel

private theorem box27034_1_gram270_run : box27034_1_gram269_left.bind (run row27034Orientation.signs 7 0x6420429692644260421021606140) = box27034_1_gram270_run0 :=
  box27034_1_gram270_run0_eq

def box27034_1_gram270 : Tree 12 := .close 7 0x6420429692644260421021606140
private theorem box27034_1_gram270_checked : box27034_1_gram270.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram269_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram270_run (by decide +kernel)

private def box27034_1_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram269_right.bind (run row27034Orientation.signs 12 0x42969276764242b0b460b260b41060b2b062b260b062b260))).map Grid.toRows)
private def box27034_1_gram271_run0 : Option (Grid 12) := box27034_1_gram271_run0Rows.map Grid.ofRows
private theorem box27034_1_gram271_run0_eq : (box27034_1_gram269_right.bind (run row27034Orientation.signs 12 0x42969276764242b0b460b260b41060b2b062b260b062b260)) = box27034_1_gram271_run0 := by decide +kernel

private theorem box27034_1_gram271_run : box27034_1_gram269_right.bind (run row27034Orientation.signs 12 0x42969276764242b0b460b260b41060b2b062b260b062b260) = box27034_1_gram271_run0 :=
  box27034_1_gram271_run0_eq

def box27034_1_gram271 : Tree 12 := .close 12 0x42969276764242b0b460b260b41060b2b062b260b062b260
private theorem box27034_1_gram271_checked : box27034_1_gram271.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram269_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram271_run (by decide +kernel)

def box27034_1_gram269 : Tree 12 := .split 1 0x4296 0 6 (180796002362036) box27034_1_gram270 box27034_1_gram271
private theorem box27034_1_gram269_checked : box27034_1_gram269.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram268_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram269_run box27034_1_gram269_left_eq box27034_1_gram269_right_eq box27034_1_gram270_checked box27034_1_gram271_checked

private def box27034_1_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram268_right.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_1_gram272_run0 : Option (Grid 12) := box27034_1_gram272_run0Rows.map Grid.ofRows
private theorem box27034_1_gram272_run0_eq : (box27034_1_gram268_right.bind (run row27034Orientation.signs 1 0x4296)) = box27034_1_gram272_run0 := by decide +kernel

private theorem box27034_1_gram272_run : box27034_1_gram268_right.bind (run row27034Orientation.signs 1 0x4296) = box27034_1_gram272_run0 :=
  box27034_1_gram272_run0_eq

private def box27034_1_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram272_run0 0 0 0 6 (180796002362036) false).map Grid.toRows)
private def box27034_1_gram272_left : Option (Grid 12) := box27034_1_gram272_leftRows.map Grid.ofRows
private theorem box27034_1_gram272_left_eq : splitChild? row27034Orientation.signs box27034_1_gram272_run0 0 0 0 6 (180796002362036) false = box27034_1_gram272_left := by decide +kernel

private def box27034_1_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram272_run0 0 0 0 6 (180796002362036) true).map Grid.toRows)
private def box27034_1_gram272_right : Option (Grid 12) := box27034_1_gram272_rightRows.map Grid.ofRows
private theorem box27034_1_gram272_right_eq : splitChild? row27034Orientation.signs box27034_1_gram272_run0 0 0 0 6 (180796002362036) true = box27034_1_gram272_right := by decide +kernel

private def box27034_1_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram272_left.bind (run row27034Orientation.signs 8 0x60424260421021606140614363406310))).map Grid.toRows)
private def box27034_1_gram273_run0 : Option (Grid 12) := box27034_1_gram273_run0Rows.map Grid.ofRows
private theorem box27034_1_gram273_run0_eq : (box27034_1_gram272_left.bind (run row27034Orientation.signs 8 0x60424260421021606140614363406310)) = box27034_1_gram273_run0 := by decide +kernel

private theorem box27034_1_gram273_run : box27034_1_gram272_left.bind (run row27034Orientation.signs 8 0x60424260421021606140614363406310) = box27034_1_gram273_run0 :=
  box27034_1_gram273_run0_eq

def box27034_1_gram273 : Tree 12 := .close 8 0x60424260421021606140614363406310
private theorem box27034_1_gram273_checked : box27034_1_gram273.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram272_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram273_run (by decide +kernel)

private def box27034_1_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram272_right.bind (run row27034Orientation.signs 10 0xb0626042b2604260421060b2b062b26021606120))).map Grid.toRows)
private def box27034_1_gram274_run0 : Option (Grid 12) := box27034_1_gram274_run0Rows.map Grid.ofRows
private theorem box27034_1_gram274_run0_eq : (box27034_1_gram272_right.bind (run row27034Orientation.signs 10 0xb0626042b2604260421060b2b062b26021606120)) = box27034_1_gram274_run0 := by decide +kernel

private theorem box27034_1_gram274_run : box27034_1_gram272_right.bind (run row27034Orientation.signs 10 0xb0626042b2604260421060b2b062b26021606120) = box27034_1_gram274_run0 :=
  box27034_1_gram274_run0_eq

def box27034_1_gram274 : Tree 12 := .close 10 0xb0626042b2604260421060b2b062b26021606120
private theorem box27034_1_gram274_checked : box27034_1_gram274.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram272_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram274_run (by decide +kernel)

def box27034_1_gram272 : Tree 12 := .split 1 0x4296 0 6 (180796002362036) box27034_1_gram273 box27034_1_gram274
private theorem box27034_1_gram272_checked : box27034_1_gram272.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram268_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram272_run box27034_1_gram272_left_eq box27034_1_gram272_right_eq box27034_1_gram273_checked box27034_1_gram274_checked

def box27034_1_gram268 : Tree 12 := .split 1 0x6120 4 6 (-62142239410325) box27034_1_gram269 box27034_1_gram272
private theorem box27034_1_gram268_checked : box27034_1_gram268.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram258_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram268_run box27034_1_gram268_left_eq box27034_1_gram268_right_eq box27034_1_gram269_checked box27034_1_gram272_checked

def box27034_1_gram258 : Tree 12 := .split 1 0xb430 0 6 (157065249771694) box27034_1_gram259 box27034_1_gram268
private theorem box27034_1_gram258_checked : box27034_1_gram258.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram257_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram258_run box27034_1_gram258_left_eq box27034_1_gram258_right_eq box27034_1_gram259_checked box27034_1_gram268_checked

private def box27034_1_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram257_right.bind (run row27034Orientation.signs 2 0xb430b310))).map Grid.toRows)
private def box27034_1_gram275_run0 : Option (Grid 12) := box27034_1_gram275_run0Rows.map Grid.ofRows
private theorem box27034_1_gram275_run0_eq : (box27034_1_gram257_right.bind (run row27034Orientation.signs 2 0xb430b310)) = box27034_1_gram275_run0 := by decide +kernel

private theorem box27034_1_gram275_run : box27034_1_gram257_right.bind (run row27034Orientation.signs 2 0xb430b310) = box27034_1_gram275_run0 :=
  box27034_1_gram275_run0_eq

private def box27034_1_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram275_run0 0 0 0 6 (157065249771694) false).map Grid.toRows)
private def box27034_1_gram275_left : Option (Grid 12) := box27034_1_gram275_leftRows.map Grid.ofRows
private theorem box27034_1_gram275_left_eq : splitChild? row27034Orientation.signs box27034_1_gram275_run0 0 0 0 6 (157065249771694) false = box27034_1_gram275_left := by decide +kernel

private def box27034_1_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram275_run0 0 0 0 6 (157065249771694) true).map Grid.toRows)
private def box27034_1_gram275_right : Option (Grid 12) := box27034_1_gram275_rightRows.map Grid.ofRows
private theorem box27034_1_gram275_right_eq : splitChild? row27034Orientation.signs box27034_1_gram275_run0 0 0 0 6 (157065249771694) true = box27034_1_gram275_right := by decide +kernel

private def box27034_1_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram275_left.bind (run row27034Orientation.signs 2 0x61406320))).map Grid.toRows)
private def box27034_1_gram276_run0 : Option (Grid 12) := box27034_1_gram276_run0Rows.map Grid.ofRows
private theorem box27034_1_gram276_run0_eq : (box27034_1_gram275_left.bind (run row27034Orientation.signs 2 0x61406320)) = box27034_1_gram276_run0 := by decide +kernel

private theorem box27034_1_gram276_run : box27034_1_gram275_left.bind (run row27034Orientation.signs 2 0x61406320) = box27034_1_gram276_run0 :=
  box27034_1_gram276_run0_eq

private def box27034_1_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram276_run0 0 0 4 6 (-62142239410325) false).map Grid.toRows)
private def box27034_1_gram276_left : Option (Grid 12) := box27034_1_gram276_leftRows.map Grid.ofRows
private theorem box27034_1_gram276_left_eq : splitChild? row27034Orientation.signs box27034_1_gram276_run0 0 0 4 6 (-62142239410325) false = box27034_1_gram276_left := by decide +kernel

private def box27034_1_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram276_run0 0 0 4 6 (-62142239410325) true).map Grid.toRows)
private def box27034_1_gram276_right : Option (Grid 12) := box27034_1_gram276_rightRows.map Grid.ofRows
private theorem box27034_1_gram276_right_eq : splitChild? row27034Orientation.signs box27034_1_gram276_run0 0 0 4 6 (-62142239410325) true = box27034_1_gram276_right := by decide +kernel

private theorem box27034_1_gram277_run : box27034_1_gram276_left.bind (run row27034Orientation.signs 0 0x0) = box27034_1_gram276_left :=
  run_from_zero row27034Orientation.signs 0 box27034_1_gram276_left

private def box27034_1_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram276_left 0 0 0 11 (85053579284114) false).map Grid.toRows)
private def box27034_1_gram277_left : Option (Grid 12) := box27034_1_gram277_leftRows.map Grid.ofRows
private theorem box27034_1_gram277_left_eq : splitChild? row27034Orientation.signs box27034_1_gram276_left 0 0 0 11 (85053579284114) false = box27034_1_gram277_left := by decide +kernel

private def box27034_1_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram276_left 0 0 0 11 (85053579284114) true).map Grid.toRows)
private def box27034_1_gram277_right : Option (Grid 12) := box27034_1_gram277_rightRows.map Grid.ofRows
private theorem box27034_1_gram277_right_eq : splitChild? row27034Orientation.signs box27034_1_gram276_left 0 0 0 11 (85053579284114) true = box27034_1_gram277_right := by decide +kernel

private def box27034_1_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram277_left.bind (run row27034Orientation.signs 4 0x421021b0b260b130))).map Grid.toRows)
private def box27034_1_gram278_run0 : Option (Grid 12) := box27034_1_gram278_run0Rows.map Grid.ofRows
private theorem box27034_1_gram278_run0_eq : (box27034_1_gram277_left.bind (run row27034Orientation.signs 4 0x421021b0b260b130)) = box27034_1_gram278_run0 := by decide +kernel

private theorem box27034_1_gram278_run : box27034_1_gram277_left.bind (run row27034Orientation.signs 4 0x421021b0b260b130) = box27034_1_gram278_run0 :=
  box27034_1_gram278_run0_eq

private def box27034_1_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram278_run0 0 0 0 6 (133334497181351) false).map Grid.toRows)
private def box27034_1_gram278_left : Option (Grid 12) := box27034_1_gram278_leftRows.map Grid.ofRows
private theorem box27034_1_gram278_left_eq : splitChild? row27034Orientation.signs box27034_1_gram278_run0 0 0 0 6 (133334497181351) false = box27034_1_gram278_left := by decide +kernel

private def box27034_1_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram278_run0 0 0 0 6 (133334497181351) true).map Grid.toRows)
private def box27034_1_gram278_right : Option (Grid 12) := box27034_1_gram278_rightRows.map Grid.ofRows
private theorem box27034_1_gram278_right_eq : splitChild? row27034Orientation.signs box27034_1_gram278_run0 0 0 0 6 (133334497181351) true = box27034_1_gram278_right := by decide +kernel

private def box27034_1_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram278_left.bind (run row27034Orientation.signs 14 0x40b550b450b1b45154b0b460b1606140b4635463614365b063406310))).map Grid.toRows)
private def box27034_1_gram279_run0 : Option (Grid 12) := box27034_1_gram279_run0Rows.map Grid.ofRows
private theorem box27034_1_gram279_run0_eq : (box27034_1_gram278_left.bind (run row27034Orientation.signs 14 0x40b550b450b1b45154b0b460b1606140b4635463614365b063406310)) = box27034_1_gram279_run0 := by decide +kernel

private theorem box27034_1_gram279_run : box27034_1_gram278_left.bind (run row27034Orientation.signs 14 0x40b550b450b1b45154b0b460b1606140b4635463614365b063406310) = box27034_1_gram279_run0 :=
  box27034_1_gram279_run0_eq

def box27034_1_gram279 : Tree 12 := .close 14 0x40b550b450b1b45154b0b460b1606140b4635463614365b063406310
private theorem box27034_1_gram279_checked : box27034_1_gram279.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram278_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram279_run (by decide +kernel)

private def box27034_1_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram278_right.bind (run row27034Orientation.signs 6 0x642042969264426042b0b260))).map Grid.toRows)
private def box27034_1_gram280_run0 : Option (Grid 12) := box27034_1_gram280_run0Rows.map Grid.ofRows
private theorem box27034_1_gram280_run0_eq : (box27034_1_gram278_right.bind (run row27034Orientation.signs 6 0x642042969264426042b0b260)) = box27034_1_gram280_run0 := by decide +kernel

private theorem box27034_1_gram280_run : box27034_1_gram278_right.bind (run row27034Orientation.signs 6 0x642042969264426042b0b260) = box27034_1_gram280_run0 :=
  box27034_1_gram280_run0_eq

def box27034_1_gram280 : Tree 12 := .close 6 0x642042969264426042b0b260
private theorem box27034_1_gram280_checked : box27034_1_gram280.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram278_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram280_run (by decide +kernel)

def box27034_1_gram278 : Tree 12 := .split 4 0x421021b0b260b130 0 6 (133334497181351) box27034_1_gram279 box27034_1_gram280
private theorem box27034_1_gram278_checked : box27034_1_gram278.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram277_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram278_run box27034_1_gram278_left_eq box27034_1_gram278_right_eq box27034_1_gram279_checked box27034_1_gram280_checked

private def box27034_1_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram277_right.bind (run row27034Orientation.signs 5 0x4231421021b0b260b430))).map Grid.toRows)
private def box27034_1_gram281_run0 : Option (Grid 12) := box27034_1_gram281_run0Rows.map Grid.ofRows
private theorem box27034_1_gram281_run0_eq : (box27034_1_gram277_right.bind (run row27034Orientation.signs 5 0x4231421021b0b260b430)) = box27034_1_gram281_run0 := by decide +kernel

private theorem box27034_1_gram281_run : box27034_1_gram277_right.bind (run row27034Orientation.signs 5 0x4231421021b0b260b430) = box27034_1_gram281_run0 :=
  box27034_1_gram281_run0_eq

private def box27034_1_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram281_run0 0 0 0 6 (133334497181351) false).map Grid.toRows)
private def box27034_1_gram281_left : Option (Grid 12) := box27034_1_gram281_leftRows.map Grid.ofRows
private theorem box27034_1_gram281_left_eq : splitChild? row27034Orientation.signs box27034_1_gram281_run0 0 0 0 6 (133334497181351) false = box27034_1_gram281_left := by decide +kernel

private def box27034_1_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram281_run0 0 0 0 6 (133334497181351) true).map Grid.toRows)
private def box27034_1_gram281_right : Option (Grid 12) := box27034_1_gram281_rightRows.map Grid.ofRows
private theorem box27034_1_gram281_right_eq : splitChild? row27034Orientation.signs box27034_1_gram281_run0 0 0 0 6 (133334497181351) true = box27034_1_gram281_right := by decide +kernel

private def box27034_1_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram281_left.bind (run row27034Orientation.signs 4 0xb064b46363406310))).map Grid.toRows)
private def box27034_1_gram282_run0 : Option (Grid 12) := box27034_1_gram282_run0Rows.map Grid.ofRows
private theorem box27034_1_gram282_run0_eq : (box27034_1_gram281_left.bind (run row27034Orientation.signs 4 0xb064b46363406310)) = box27034_1_gram282_run0 := by decide +kernel

private theorem box27034_1_gram282_run : box27034_1_gram281_left.bind (run row27034Orientation.signs 4 0xb064b46363406310) = box27034_1_gram282_run0 :=
  box27034_1_gram282_run0_eq

def box27034_1_gram282 : Tree 12 := .close 4 0xb064b46363406310
private theorem box27034_1_gram282_checked : box27034_1_gram282.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram281_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram282_run (by decide +kernel)

private def box27034_1_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram281_right.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_1_gram283_run0 : Option (Grid 12) := box27034_1_gram283_run0Rows.map Grid.ofRows
private theorem box27034_1_gram283_run0_eq : (box27034_1_gram281_right.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_1_gram283_run0 := by decide +kernel

private theorem box27034_1_gram283_run : box27034_1_gram281_right.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_1_gram283_run0 :=
  box27034_1_gram283_run0_eq

def box27034_1_gram283 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_1_gram283_checked : box27034_1_gram283.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram281_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram283_run (by decide +kernel)

def box27034_1_gram281 : Tree 12 := .split 5 0x4231421021b0b260b430 0 6 (133334497181351) box27034_1_gram282 box27034_1_gram283
private theorem box27034_1_gram281_checked : box27034_1_gram281.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram277_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram281_run box27034_1_gram281_left_eq box27034_1_gram281_right_eq box27034_1_gram282_checked box27034_1_gram283_checked

def box27034_1_gram277 : Tree 12 := .split 0 0x0 0 11 (85053579284114) box27034_1_gram278 box27034_1_gram281
private theorem box27034_1_gram277_checked : box27034_1_gram277.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram276_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram277_run box27034_1_gram277_left_eq box27034_1_gram277_right_eq box27034_1_gram278_checked box27034_1_gram281_checked

private def box27034_1_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram276_right.bind (run row27034Orientation.signs 9 0x64b0b460b430b064b4636340631061436340))).map Grid.toRows)
private def box27034_1_gram284_run0 : Option (Grid 12) := box27034_1_gram284_run0Rows.map Grid.ofRows
private theorem box27034_1_gram284_run0_eq : (box27034_1_gram276_right.bind (run row27034Orientation.signs 9 0x64b0b460b430b064b4636340631061436340)) = box27034_1_gram284_run0 := by decide +kernel

private theorem box27034_1_gram284_run : box27034_1_gram276_right.bind (run row27034Orientation.signs 9 0x64b0b460b430b064b4636340631061436340) = box27034_1_gram284_run0 :=
  box27034_1_gram284_run0_eq

def box27034_1_gram284 : Tree 12 := .close 9 0x64b0b460b430b064b4636340631061436340
private theorem box27034_1_gram284_checked : box27034_1_gram284.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram276_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram284_run (by decide +kernel)

def box27034_1_gram276 : Tree 12 := .split 2 0x61406320 4 6 (-62142239410325) box27034_1_gram277 box27034_1_gram284
private theorem box27034_1_gram276_checked : box27034_1_gram276.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram275_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram276_run box27034_1_gram276_left_eq box27034_1_gram276_right_eq box27034_1_gram277_checked box27034_1_gram284_checked

private def box27034_1_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram275_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_1_gram285_run0 : Option (Grid 12) := box27034_1_gram285_run0Rows.map Grid.ofRows
private theorem box27034_1_gram285_run0_eq : (box27034_1_gram275_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_1_gram285_run0 := by decide +kernel

private theorem box27034_1_gram285_run : box27034_1_gram275_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_1_gram285_run0 :=
  box27034_1_gram285_run0_eq

private def box27034_1_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram285_run0 0 0 4 6 (-62142239410325) false).map Grid.toRows)
private def box27034_1_gram285_left : Option (Grid 12) := box27034_1_gram285_leftRows.map Grid.ofRows
private theorem box27034_1_gram285_left_eq : splitChild? row27034Orientation.signs box27034_1_gram285_run0 0 0 4 6 (-62142239410325) false = box27034_1_gram285_left := by decide +kernel

private def box27034_1_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram285_run0 0 0 4 6 (-62142239410325) true).map Grid.toRows)
private def box27034_1_gram285_right : Option (Grid 12) := box27034_1_gram285_rightRows.map Grid.ofRows
private theorem box27034_1_gram285_right_eq : splitChild? row27034Orientation.signs box27034_1_gram285_run0 0 0 4 6 (-62142239410325) true = box27034_1_gram285_right := by decide +kernel

private def box27034_1_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram285_left.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_1_gram286_run0 : Option (Grid 12) := box27034_1_gram286_run0Rows.map Grid.ofRows
private theorem box27034_1_gram286_run0_eq : (box27034_1_gram285_left.bind (run row27034Orientation.signs 1 0x4296)) = box27034_1_gram286_run0 := by decide +kernel

private theorem box27034_1_gram286_run : box27034_1_gram285_left.bind (run row27034Orientation.signs 1 0x4296) = box27034_1_gram286_run0 :=
  box27034_1_gram286_run0_eq

private def box27034_1_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram286_run0 0 0 0 11 (85053579284114) false).map Grid.toRows)
private def box27034_1_gram286_left : Option (Grid 12) := box27034_1_gram286_leftRows.map Grid.ofRows
private theorem box27034_1_gram286_left_eq : splitChild? row27034Orientation.signs box27034_1_gram286_run0 0 0 0 11 (85053579284114) false = box27034_1_gram286_left := by decide +kernel

private def box27034_1_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram286_run0 0 0 0 11 (85053579284114) true).map Grid.toRows)
private def box27034_1_gram286_right : Option (Grid 12) := box27034_1_gram286_rightRows.map Grid.ofRows
private theorem box27034_1_gram286_right_eq : splitChild? row27034Orientation.signs box27034_1_gram286_run0 0 0 0 11 (85053579284114) true = box27034_1_gram286_right := by decide +kernel

private def box27034_1_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram286_left.bind (run row27034Orientation.signs 4 0x421021b0b260b410))).map Grid.toRows)
private def box27034_1_gram287_run0 : Option (Grid 12) := box27034_1_gram287_run0Rows.map Grid.ofRows
private theorem box27034_1_gram287_run0_eq : (box27034_1_gram286_left.bind (run row27034Orientation.signs 4 0x421021b0b260b410)) = box27034_1_gram287_run0 := by decide +kernel

private theorem box27034_1_gram287_run : box27034_1_gram286_left.bind (run row27034Orientation.signs 4 0x421021b0b260b410) = box27034_1_gram287_run0 :=
  box27034_1_gram287_run0_eq

private def box27034_1_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram287_run0 0 0 0 6 (180796002362036) false).map Grid.toRows)
private def box27034_1_gram287_left : Option (Grid 12) := box27034_1_gram287_leftRows.map Grid.ofRows
private theorem box27034_1_gram287_left_eq : splitChild? row27034Orientation.signs box27034_1_gram287_run0 0 0 0 6 (180796002362036) false = box27034_1_gram287_left := by decide +kernel

private def box27034_1_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram287_run0 0 0 0 6 (180796002362036) true).map Grid.toRows)
private def box27034_1_gram287_right : Option (Grid 12) := box27034_1_gram287_rightRows.map Grid.ofRows
private theorem box27034_1_gram287_right_eq : splitChild? row27034Orientation.signs box27034_1_gram287_run0 0 0 0 6 (180796002362036) true = box27034_1_gram287_right := by decide +kernel

private def box27034_1_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram287_left.bind (run row27034Orientation.signs 12 0x429692b3b96342b0b410b3109364b260b160634061406310))).map Grid.toRows)
private def box27034_1_gram288_run0 : Option (Grid 12) := box27034_1_gram288_run0Rows.map Grid.ofRows
private theorem box27034_1_gram288_run0_eq : (box27034_1_gram287_left.bind (run row27034Orientation.signs 12 0x429692b3b96342b0b410b3109364b260b160634061406310)) = box27034_1_gram288_run0 := by decide +kernel

private theorem box27034_1_gram288_run : box27034_1_gram287_left.bind (run row27034Orientation.signs 12 0x429692b3b96342b0b410b3109364b260b160634061406310) = box27034_1_gram288_run0 :=
  box27034_1_gram288_run0_eq

def box27034_1_gram288 : Tree 12 := .close 12 0x429692b3b96342b0b410b3109364b260b160634061406310
private theorem box27034_1_gram288_checked : box27034_1_gram288.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram287_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram288_run (by decide +kernel)

private def box27034_1_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram287_right.bind (run row27034Orientation.signs 17 0x6420429692b3b963b310321093644260b16021606340631060b242b0b26061406120))).map Grid.toRows)
private def box27034_1_gram289_run0 : Option (Grid 12) := box27034_1_gram289_run0Rows.map Grid.ofRows
private theorem box27034_1_gram289_run0_eq : (box27034_1_gram287_right.bind (run row27034Orientation.signs 17 0x6420429692b3b963b310321093644260b16021606340631060b242b0b26061406120)) = box27034_1_gram289_run0 := by decide +kernel

private theorem box27034_1_gram289_run : box27034_1_gram287_right.bind (run row27034Orientation.signs 17 0x6420429692b3b963b310321093644260b16021606340631060b242b0b26061406120) = box27034_1_gram289_run0 :=
  box27034_1_gram289_run0_eq

def box27034_1_gram289 : Tree 12 := .close 17 0x6420429692b3b963b310321093644260b16021606340631060b242b0b26061406120
private theorem box27034_1_gram289_checked : box27034_1_gram289.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram287_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram289_run (by decide +kernel)

def box27034_1_gram287 : Tree 12 := .split 4 0x421021b0b260b410 0 6 (180796002362036) box27034_1_gram288 box27034_1_gram289
private theorem box27034_1_gram287_checked : box27034_1_gram287.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram286_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram287_run box27034_1_gram287_left_eq box27034_1_gram287_right_eq box27034_1_gram288_checked box27034_1_gram289_checked

private def box27034_1_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram286_right.bind (run row27034Orientation.signs 4 0x4231421021b0b260))).map Grid.toRows)
private def box27034_1_gram290_run0 : Option (Grid 12) := box27034_1_gram290_run0Rows.map Grid.ofRows
private theorem box27034_1_gram290_run0_eq : (box27034_1_gram286_right.bind (run row27034Orientation.signs 4 0x4231421021b0b260)) = box27034_1_gram290_run0 := by decide +kernel

private theorem box27034_1_gram290_run : box27034_1_gram286_right.bind (run row27034Orientation.signs 4 0x4231421021b0b260) = box27034_1_gram290_run0 :=
  box27034_1_gram290_run0_eq

private def box27034_1_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram290_run0 0 0 0 6 (180796002362036) false).map Grid.toRows)
private def box27034_1_gram290_left : Option (Grid 12) := box27034_1_gram290_leftRows.map Grid.ofRows
private theorem box27034_1_gram290_left_eq : splitChild? row27034Orientation.signs box27034_1_gram290_run0 0 0 0 6 (180796002362036) false = box27034_1_gram290_left := by decide +kernel

private def box27034_1_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram290_run0 0 0 0 6 (180796002362036) true).map Grid.toRows)
private def box27034_1_gram290_right : Option (Grid 12) := box27034_1_gram290_rightRows.map Grid.ofRows
private theorem box27034_1_gram290_right_eq : splitChild? row27034Orientation.signs box27034_1_gram290_run0 0 0 0 6 (180796002362036) true = box27034_1_gram290_right := by decide +kernel

private def box27034_1_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram290_left.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_1_gram291_run0 : Option (Grid 12) := box27034_1_gram291_run0Rows.map Grid.ofRows
private theorem box27034_1_gram291_run0_eq : (box27034_1_gram290_left.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_1_gram291_run0 := by decide +kernel

private theorem box27034_1_gram291_run : box27034_1_gram290_left.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_1_gram291_run0 :=
  box27034_1_gram291_run0_eq

def box27034_1_gram291 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_1_gram291_checked : box27034_1_gram291.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram290_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram291_run (by decide +kernel)

private def box27034_1_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram290_right.bind (run row27034Orientation.signs 9 0x62404296926442b0b460b410b16061406120))).map Grid.toRows)
private def box27034_1_gram292_run0 : Option (Grid 12) := box27034_1_gram292_run0Rows.map Grid.ofRows
private theorem box27034_1_gram292_run0_eq : (box27034_1_gram290_right.bind (run row27034Orientation.signs 9 0x62404296926442b0b460b410b16061406120)) = box27034_1_gram292_run0 := by decide +kernel

private theorem box27034_1_gram292_run : box27034_1_gram290_right.bind (run row27034Orientation.signs 9 0x62404296926442b0b460b410b16061406120) = box27034_1_gram292_run0 :=
  box27034_1_gram292_run0_eq

def box27034_1_gram292 : Tree 12 := .close 9 0x62404296926442b0b460b410b16061406120
private theorem box27034_1_gram292_checked : box27034_1_gram292.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram290_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram292_run (by decide +kernel)

def box27034_1_gram290 : Tree 12 := .split 4 0x4231421021b0b260 0 6 (180796002362036) box27034_1_gram291 box27034_1_gram292
private theorem box27034_1_gram290_checked : box27034_1_gram290.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram286_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram290_run box27034_1_gram290_left_eq box27034_1_gram290_right_eq box27034_1_gram291_checked box27034_1_gram292_checked

def box27034_1_gram286 : Tree 12 := .split 1 0x4296 0 11 (85053579284114) box27034_1_gram287 box27034_1_gram290
private theorem box27034_1_gram286_checked : box27034_1_gram286.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram285_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram286_run box27034_1_gram286_left_eq box27034_1_gram286_right_eq box27034_1_gram287_checked box27034_1_gram290_checked

private def box27034_1_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram285_right.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_1_gram293_run0 : Option (Grid 12) := box27034_1_gram293_run0Rows.map Grid.ofRows
private theorem box27034_1_gram293_run0_eq : (box27034_1_gram285_right.bind (run row27034Orientation.signs 1 0x4296)) = box27034_1_gram293_run0 := by decide +kernel

private theorem box27034_1_gram293_run : box27034_1_gram285_right.bind (run row27034Orientation.signs 1 0x4296) = box27034_1_gram293_run0 :=
  box27034_1_gram293_run0_eq

private def box27034_1_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram293_run0 0 0 0 11 (85053579284114) false).map Grid.toRows)
private def box27034_1_gram293_left : Option (Grid 12) := box27034_1_gram293_leftRows.map Grid.ofRows
private theorem box27034_1_gram293_left_eq : splitChild? row27034Orientation.signs box27034_1_gram293_run0 0 0 0 11 (85053579284114) false = box27034_1_gram293_left := by decide +kernel

private def box27034_1_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram293_run0 0 0 0 11 (85053579284114) true).map Grid.toRows)
private def box27034_1_gram293_right : Option (Grid 12) := box27034_1_gram293_rightRows.map Grid.ofRows
private theorem box27034_1_gram293_right_eq : splitChild? row27034Orientation.signs box27034_1_gram293_run0 0 0 0 11 (85053579284114) true = box27034_1_gram293_right := by decide +kernel

private def box27034_1_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram293_left.bind (run row27034Orientation.signs 4 0x421021b0b260b410))).map Grid.toRows)
private def box27034_1_gram294_run0 : Option (Grid 12) := box27034_1_gram294_run0Rows.map Grid.ofRows
private theorem box27034_1_gram294_run0_eq : (box27034_1_gram293_left.bind (run row27034Orientation.signs 4 0x421021b0b260b410)) = box27034_1_gram294_run0 := by decide +kernel

private theorem box27034_1_gram294_run : box27034_1_gram293_left.bind (run row27034Orientation.signs 4 0x421021b0b260b410) = box27034_1_gram294_run0 :=
  box27034_1_gram294_run0_eq

private def box27034_1_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram294_run0 0 0 0 6 (180796002362036) false).map Grid.toRows)
private def box27034_1_gram294_left : Option (Grid 12) := box27034_1_gram294_leftRows.map Grid.ofRows
private theorem box27034_1_gram294_left_eq : splitChild? row27034Orientation.signs box27034_1_gram294_run0 0 0 0 6 (180796002362036) false = box27034_1_gram294_left := by decide +kernel

private def box27034_1_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram294_run0 0 0 0 6 (180796002362036) true).map Grid.toRows)
private def box27034_1_gram294_right : Option (Grid 12) := box27034_1_gram294_rightRows.map Grid.ofRows
private theorem box27034_1_gram294_right_eq : splitChild? row27034Orientation.signs box27034_1_gram294_run0 0 0 0 6 (180796002362036) true = box27034_1_gram294_right := by decide +kernel

private def box27034_1_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram294_left.bind (run row27034Orientation.signs 3 0x642042b0b260))).map Grid.toRows)
private def box27034_1_gram295_run0 : Option (Grid 12) := box27034_1_gram295_run0Rows.map Grid.ofRows
private theorem box27034_1_gram295_run0_eq : (box27034_1_gram294_left.bind (run row27034Orientation.signs 3 0x642042b0b260)) = box27034_1_gram295_run0 := by decide +kernel

private theorem box27034_1_gram295_run : box27034_1_gram294_left.bind (run row27034Orientation.signs 3 0x642042b0b260) = box27034_1_gram295_run0 :=
  box27034_1_gram295_run0_eq

def box27034_1_gram295 : Tree 12 := .close 3 0x642042b0b260
private theorem box27034_1_gram295_checked : box27034_1_gram295.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram294_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram295_run (by decide +kernel)

private def box27034_1_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram294_right.bind (run row27034Orientation.signs 11 0x3296936492643264426063406420631042b0b2606120))).map Grid.toRows)
private def box27034_1_gram296_run0 : Option (Grid 12) := box27034_1_gram296_run0Rows.map Grid.ofRows
private theorem box27034_1_gram296_run0_eq : (box27034_1_gram294_right.bind (run row27034Orientation.signs 11 0x3296936492643264426063406420631042b0b2606120)) = box27034_1_gram296_run0 := by decide +kernel

private theorem box27034_1_gram296_run : box27034_1_gram294_right.bind (run row27034Orientation.signs 11 0x3296936492643264426063406420631042b0b2606120) = box27034_1_gram296_run0 :=
  box27034_1_gram296_run0_eq

def box27034_1_gram296 : Tree 12 := .close 11 0x3296936492643264426063406420631042b0b2606120
private theorem box27034_1_gram296_checked : box27034_1_gram296.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram294_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram296_run (by decide +kernel)

def box27034_1_gram294 : Tree 12 := .split 4 0x421021b0b260b410 0 6 (180796002362036) box27034_1_gram295 box27034_1_gram296
private theorem box27034_1_gram294_checked : box27034_1_gram294.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram293_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram294_run box27034_1_gram294_left_eq box27034_1_gram294_right_eq box27034_1_gram295_checked box27034_1_gram296_checked

private def box27034_1_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram293_right.bind (run row27034Orientation.signs 11 0x4296926442606420604242314210321021b0b260b130))).map Grid.toRows)
private def box27034_1_gram297_run0 : Option (Grid 12) := box27034_1_gram297_run0Rows.map Grid.ofRows
private theorem box27034_1_gram297_run0_eq : (box27034_1_gram293_right.bind (run row27034Orientation.signs 11 0x4296926442606420604242314210321021b0b260b130)) = box27034_1_gram297_run0 := by decide +kernel

private theorem box27034_1_gram297_run : box27034_1_gram293_right.bind (run row27034Orientation.signs 11 0x4296926442606420604242314210321021b0b260b130) = box27034_1_gram297_run0 :=
  box27034_1_gram297_run0_eq

def box27034_1_gram297 : Tree 12 := .close 11 0x4296926442606420604242314210321021b0b260b130
private theorem box27034_1_gram297_checked : box27034_1_gram297.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram293_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram297_run (by decide +kernel)

def box27034_1_gram293 : Tree 12 := .split 1 0x4296 0 11 (85053579284114) box27034_1_gram294 box27034_1_gram297
private theorem box27034_1_gram293_checked : box27034_1_gram293.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram285_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram293_run box27034_1_gram293_left_eq box27034_1_gram293_right_eq box27034_1_gram294_checked box27034_1_gram297_checked

def box27034_1_gram285 : Tree 12 := .split 1 0x6120 4 6 (-62142239410325) box27034_1_gram286 box27034_1_gram293
private theorem box27034_1_gram285_checked : box27034_1_gram285.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram275_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram285_run box27034_1_gram285_left_eq box27034_1_gram285_right_eq box27034_1_gram286_checked box27034_1_gram293_checked

def box27034_1_gram275 : Tree 12 := .split 2 0xb430b310 0 6 (157065249771694) box27034_1_gram276 box27034_1_gram285
private theorem box27034_1_gram275_checked : box27034_1_gram275.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram257_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram275_run box27034_1_gram275_left_eq box27034_1_gram275_right_eq box27034_1_gram276_checked box27034_1_gram285_checked

def box27034_1_gram257 : Tree 12 := .split 0 0x0 0 11 (61158944150461) box27034_1_gram258 box27034_1_gram275
theorem box27034_1_gram257_checked : box27034_1_gram257.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram181_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram257_run box27034_1_gram257_left_eq box27034_1_gram257_right_eq box27034_1_gram258_checked box27034_1_gram275_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
