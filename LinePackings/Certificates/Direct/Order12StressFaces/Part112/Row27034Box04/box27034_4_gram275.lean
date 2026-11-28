module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box04.Bounds

/-! # Gram checks for row 27034 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27034_4_gram275_run : box27034_4_gram199_right.bind (run row27034Orientation.signs 0 0x0) = box27034_4_gram199_right :=
  run_from_zero row27034Orientation.signs 0 box27034_4_gram199_right

private def box27034_4_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram199_right 0 0 0 11 (63135425826827) false).map Grid.toRows)
private def box27034_4_gram275_left : Option (Grid 12) := box27034_4_gram275_leftRows.map Grid.ofRows
private theorem box27034_4_gram275_left_eq : splitChild? row27034Orientation.signs box27034_4_gram199_right 0 0 0 11 (63135425826827) false = box27034_4_gram275_left := by decide +kernel

private def box27034_4_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram199_right 0 0 0 11 (63135425826827) true).map Grid.toRows)
private def box27034_4_gram275_right : Option (Grid 12) := box27034_4_gram275_rightRows.map Grid.ofRows
private theorem box27034_4_gram275_right_eq : splitChild? row27034Orientation.signs box27034_4_gram199_right 0 0 0 11 (63135425826827) true = box27034_4_gram275_right := by decide +kernel

private theorem box27034_4_gram276_run : box27034_4_gram275_left.bind (run row27034Orientation.signs 0 0x0) = box27034_4_gram275_left :=
  run_from_zero row27034Orientation.signs 0 box27034_4_gram275_left

private def box27034_4_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram275_left 0 0 0 6 (158702531986860) false).map Grid.toRows)
private def box27034_4_gram276_left : Option (Grid 12) := box27034_4_gram276_leftRows.map Grid.ofRows
private theorem box27034_4_gram276_left_eq : splitChild? row27034Orientation.signs box27034_4_gram275_left 0 0 0 6 (158702531986860) false = box27034_4_gram276_left := by decide +kernel

private def box27034_4_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram275_left 0 0 0 6 (158702531986860) true).map Grid.toRows)
private def box27034_4_gram276_right : Option (Grid 12) := box27034_4_gram276_rightRows.map Grid.ofRows
private theorem box27034_4_gram276_right_eq : splitChild? row27034Orientation.signs box27034_4_gram275_left 0 0 0 6 (158702531986860) true = box27034_4_gram276_right := by decide +kernel

private def box27034_4_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram276_left.bind (run row27034Orientation.signs 1 0x6140))).map Grid.toRows)
private def box27034_4_gram277_run0 : Option (Grid 12) := box27034_4_gram277_run0Rows.map Grid.ofRows
private theorem box27034_4_gram277_run0_eq : (box27034_4_gram276_left.bind (run row27034Orientation.signs 1 0x6140)) = box27034_4_gram277_run0 := by decide +kernel

private theorem box27034_4_gram277_run : box27034_4_gram276_left.bind (run row27034Orientation.signs 1 0x6140) = box27034_4_gram277_run0 :=
  box27034_4_gram277_run0_eq

private def box27034_4_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram277_run0 0 0 4 6 (-64837470614227) false).map Grid.toRows)
private def box27034_4_gram277_left : Option (Grid 12) := box27034_4_gram277_leftRows.map Grid.ofRows
private theorem box27034_4_gram277_left_eq : splitChild? row27034Orientation.signs box27034_4_gram277_run0 0 0 4 6 (-64837470614227) false = box27034_4_gram277_left := by decide +kernel

private def box27034_4_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram277_run0 0 0 4 6 (-64837470614227) true).map Grid.toRows)
private def box27034_4_gram277_right : Option (Grid 12) := box27034_4_gram277_rightRows.map Grid.ofRows
private theorem box27034_4_gram277_right_eq : splitChild? row27034Orientation.signs box27034_4_gram277_run0 0 0 4 6 (-64837470614227) true = box27034_4_gram277_right := by decide +kernel

private def box27034_4_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram277_left.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_4_gram278_run0 : Option (Grid 12) := box27034_4_gram278_run0Rows.map Grid.ofRows
private theorem box27034_4_gram278_run0_eq : (box27034_4_gram277_left.bind (run row27034Orientation.signs 1 0x4296)) = box27034_4_gram278_run0 := by decide +kernel

private theorem box27034_4_gram278_run : box27034_4_gram277_left.bind (run row27034Orientation.signs 1 0x4296) = box27034_4_gram278_run0 :=
  box27034_4_gram278_run0_eq

private def box27034_4_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram278_run0 0 0 0 11 (39385486352435) false).map Grid.toRows)
private def box27034_4_gram278_left : Option (Grid 12) := box27034_4_gram278_leftRows.map Grid.ofRows
private theorem box27034_4_gram278_left_eq : splitChild? row27034Orientation.signs box27034_4_gram278_run0 0 0 0 11 (39385486352435) false = box27034_4_gram278_left := by decide +kernel

private def box27034_4_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram278_run0 0 0 0 11 (39385486352435) true).map Grid.toRows)
private def box27034_4_gram278_right : Option (Grid 12) := box27034_4_gram278_rightRows.map Grid.ofRows
private theorem box27034_4_gram278_right_eq : splitChild? row27034Orientation.signs box27034_4_gram278_run0 0 0 0 11 (39385486352435) true = box27034_4_gram278_right := by decide +kernel

private def box27034_4_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram278_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_4_gram279_run0 : Option (Grid 12) := box27034_4_gram279_run0Rows.map Grid.ofRows
private theorem box27034_4_gram279_run0_eq : (box27034_4_gram278_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_4_gram279_run0 := by decide +kernel

private theorem box27034_4_gram279_run : box27034_4_gram278_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_4_gram279_run0 :=
  box27034_4_gram279_run0_eq

private def box27034_4_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram279_run0 0 0 0 6 (135236266643701) false).map Grid.toRows)
private def box27034_4_gram279_left : Option (Grid 12) := box27034_4_gram279_leftRows.map Grid.ofRows
private theorem box27034_4_gram279_left_eq : splitChild? row27034Orientation.signs box27034_4_gram279_run0 0 0 0 6 (135236266643701) false = box27034_4_gram279_left := by decide +kernel

private def box27034_4_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram279_run0 0 0 0 6 (135236266643701) true).map Grid.toRows)
private def box27034_4_gram279_right : Option (Grid 12) := box27034_4_gram279_rightRows.map Grid.ofRows
private theorem box27034_4_gram279_right_eq : splitChild? row27034Orientation.signs box27034_4_gram279_run0 0 0 0 6 (135236266643701) true = box27034_4_gram279_right := by decide +kernel

private def box27034_4_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram279_left.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260))).map Grid.toRows)
private def box27034_4_gram280_run0 : Option (Grid 12) := box27034_4_gram280_run0Rows.map Grid.ofRows
private theorem box27034_4_gram280_run0_eq : (box27034_4_gram279_left.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260)) = box27034_4_gram280_run0 := by decide +kernel

private theorem box27034_4_gram280_run : box27034_4_gram279_left.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260) = box27034_4_gram280_run0 :=
  box27034_4_gram280_run0_eq

def box27034_4_gram280 : Tree 12 := .close 6 0x64204296926442b0b460b260
private theorem box27034_4_gram280_checked : box27034_4_gram280.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram279_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram280_run (by decide +kernel)

private def box27034_4_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram279_right.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260))).map Grid.toRows)
private def box27034_4_gram281_run0 : Option (Grid 12) := box27034_4_gram281_run0Rows.map Grid.ofRows
private theorem box27034_4_gram281_run0_eq : (box27034_4_gram279_right.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260)) = box27034_4_gram281_run0 := by decide +kernel

private theorem box27034_4_gram281_run : box27034_4_gram279_right.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260) = box27034_4_gram281_run0 :=
  box27034_4_gram281_run0_eq

def box27034_4_gram281 : Tree 12 := .close 5 0x4296926442b0b460b260
private theorem box27034_4_gram281_checked : box27034_4_gram281.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram279_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram281_run (by decide +kernel)

def box27034_4_gram279 : Tree 12 := .split 1 0xb410 0 6 (135236266643701) box27034_4_gram280 box27034_4_gram281
private theorem box27034_4_gram279_checked : box27034_4_gram279.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram278_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram279_run box27034_4_gram279_left_eq box27034_4_gram279_right_eq box27034_4_gram280_checked box27034_4_gram281_checked

private def box27034_4_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram278_right.bind (run row27034Orientation.signs 6 0x421021b0b260b430b130b410))).map Grid.toRows)
private def box27034_4_gram282_run0 : Option (Grid 12) := box27034_4_gram282_run0Rows.map Grid.ofRows
private theorem box27034_4_gram282_run0_eq : (box27034_4_gram278_right.bind (run row27034Orientation.signs 6 0x421021b0b260b430b130b410)) = box27034_4_gram282_run0 := by decide +kernel

private theorem box27034_4_gram282_run : box27034_4_gram278_right.bind (run row27034Orientation.signs 6 0x421021b0b260b430b130b410) = box27034_4_gram282_run0 :=
  box27034_4_gram282_run0_eq

private def box27034_4_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram282_run0 0 0 0 6 (135236266643701) false).map Grid.toRows)
private def box27034_4_gram282_left : Option (Grid 12) := box27034_4_gram282_leftRows.map Grid.ofRows
private theorem box27034_4_gram282_left_eq : splitChild? row27034Orientation.signs box27034_4_gram282_run0 0 0 0 6 (135236266643701) false = box27034_4_gram282_left := by decide +kernel

private def box27034_4_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram282_run0 0 0 0 6 (135236266643701) true).map Grid.toRows)
private def box27034_4_gram282_right : Option (Grid 12) := box27034_4_gram282_rightRows.map Grid.ofRows
private theorem box27034_4_gram282_right_eq : splitChild? row27034Orientation.signs box27034_4_gram282_run0 0 0 0 6 (135236266643701) true = box27034_4_gram282_right := by decide +kernel

private def box27034_4_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram282_left.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260))).map Grid.toRows)
private def box27034_4_gram283_run0 : Option (Grid 12) := box27034_4_gram283_run0Rows.map Grid.ofRows
private theorem box27034_4_gram283_run0_eq : (box27034_4_gram282_left.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260)) = box27034_4_gram283_run0 := by decide +kernel

private theorem box27034_4_gram283_run : box27034_4_gram282_left.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260) = box27034_4_gram283_run0 :=
  box27034_4_gram283_run0_eq

def box27034_4_gram283 : Tree 12 := .close 5 0x4296926442b0b460b260
private theorem box27034_4_gram283_checked : box27034_4_gram283.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram282_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram283_run (by decide +kernel)

private def box27034_4_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram282_right.bind (run row27034Orientation.signs 6 0x642042969264426042b0b260))).map Grid.toRows)
private def box27034_4_gram284_run0 : Option (Grid 12) := box27034_4_gram284_run0Rows.map Grid.ofRows
private theorem box27034_4_gram284_run0_eq : (box27034_4_gram282_right.bind (run row27034Orientation.signs 6 0x642042969264426042b0b260)) = box27034_4_gram284_run0 := by decide +kernel

private theorem box27034_4_gram284_run : box27034_4_gram282_right.bind (run row27034Orientation.signs 6 0x642042969264426042b0b260) = box27034_4_gram284_run0 :=
  box27034_4_gram284_run0_eq

def box27034_4_gram284 : Tree 12 := .close 6 0x642042969264426042b0b260
private theorem box27034_4_gram284_checked : box27034_4_gram284.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram282_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram284_run (by decide +kernel)

def box27034_4_gram282 : Tree 12 := .split 6 0x421021b0b260b430b130b410 0 6 (135236266643701) box27034_4_gram283 box27034_4_gram284
private theorem box27034_4_gram282_checked : box27034_4_gram282.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram278_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram282_run box27034_4_gram282_left_eq box27034_4_gram282_right_eq box27034_4_gram283_checked box27034_4_gram284_checked

def box27034_4_gram278 : Tree 12 := .split 1 0x4296 0 11 (39385486352435) box27034_4_gram279 box27034_4_gram282
private theorem box27034_4_gram278_checked : box27034_4_gram278.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram277_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram278_run box27034_4_gram278_left_eq box27034_4_gram278_right_eq box27034_4_gram279_checked box27034_4_gram282_checked

private def box27034_4_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram277_right.bind (run row27034Orientation.signs 2 0x42966340))).map Grid.toRows)
private def box27034_4_gram285_run0 : Option (Grid 12) := box27034_4_gram285_run0Rows.map Grid.ofRows
private theorem box27034_4_gram285_run0_eq : (box27034_4_gram277_right.bind (run row27034Orientation.signs 2 0x42966340)) = box27034_4_gram285_run0 := by decide +kernel

private theorem box27034_4_gram285_run : box27034_4_gram277_right.bind (run row27034Orientation.signs 2 0x42966340) = box27034_4_gram285_run0 :=
  box27034_4_gram285_run0_eq

private def box27034_4_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram285_run0 0 0 0 11 (39385486352435) false).map Grid.toRows)
private def box27034_4_gram285_left : Option (Grid 12) := box27034_4_gram285_leftRows.map Grid.ofRows
private theorem box27034_4_gram285_left_eq : splitChild? row27034Orientation.signs box27034_4_gram285_run0 0 0 0 11 (39385486352435) false = box27034_4_gram285_left := by decide +kernel

private def box27034_4_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram285_run0 0 0 0 11 (39385486352435) true).map Grid.toRows)
private def box27034_4_gram285_right : Option (Grid 12) := box27034_4_gram285_rightRows.map Grid.ofRows
private theorem box27034_4_gram285_right_eq : splitChild? row27034Orientation.signs box27034_4_gram285_run0 0 0 0 11 (39385486352435) true = box27034_4_gram285_right := by decide +kernel

private def box27034_4_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram285_left.bind (run row27034Orientation.signs 5 0x50b1b430b130b410b310))).map Grid.toRows)
private def box27034_4_gram286_run0 : Option (Grid 12) := box27034_4_gram286_run0Rows.map Grid.ofRows
private theorem box27034_4_gram286_run0_eq : (box27034_4_gram285_left.bind (run row27034Orientation.signs 5 0x50b1b430b130b410b310)) = box27034_4_gram286_run0 := by decide +kernel

private theorem box27034_4_gram286_run : box27034_4_gram285_left.bind (run row27034Orientation.signs 5 0x50b1b430b130b410b310) = box27034_4_gram286_run0 :=
  box27034_4_gram286_run0_eq

private def box27034_4_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram286_run0 0 0 0 6 (135236266643701) false).map Grid.toRows)
private def box27034_4_gram286_left : Option (Grid 12) := box27034_4_gram286_leftRows.map Grid.ofRows
private theorem box27034_4_gram286_left_eq : splitChild? row27034Orientation.signs box27034_4_gram286_run0 0 0 0 6 (135236266643701) false = box27034_4_gram286_left := by decide +kernel

private def box27034_4_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram286_run0 0 0 0 6 (135236266643701) true).map Grid.toRows)
private def box27034_4_gram286_right : Option (Grid 12) := box27034_4_gram286_rightRows.map Grid.ofRows
private theorem box27034_4_gram286_right_eq : splitChild? row27034Orientation.signs box27034_4_gram286_run0 0 0 0 6 (135236266643701) true = box27034_4_gram286_right := by decide +kernel

private def box27034_4_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram286_left.bind (run row27034Orientation.signs 4 0xb051b14050b4b460))).map Grid.toRows)
private def box27034_4_gram287_run0 : Option (Grid 12) := box27034_4_gram287_run0Rows.map Grid.ofRows
private theorem box27034_4_gram287_run0_eq : (box27034_4_gram286_left.bind (run row27034Orientation.signs 4 0xb051b14050b4b460)) = box27034_4_gram287_run0 := by decide +kernel

private theorem box27034_4_gram287_run : box27034_4_gram286_left.bind (run row27034Orientation.signs 4 0xb051b14050b4b460) = box27034_4_gram287_run0 :=
  box27034_4_gram287_run0_eq

def box27034_4_gram287 : Tree 12 := .close 4 0xb051b14050b4b460
private theorem box27034_4_gram287_checked : box27034_4_gram287.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram286_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram287_run (by decide +kernel)

private def box27034_4_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram286_right.bind (run row27034Orientation.signs 14 0xb054504154b0b46064204296b463546363406420631042b0b2606120))).map Grid.toRows)
private def box27034_4_gram288_run0 : Option (Grid 12) := box27034_4_gram288_run0Rows.map Grid.ofRows
private theorem box27034_4_gram288_run0_eq : (box27034_4_gram286_right.bind (run row27034Orientation.signs 14 0xb054504154b0b46064204296b463546363406420631042b0b2606120)) = box27034_4_gram288_run0 := by decide +kernel

private theorem box27034_4_gram288_run : box27034_4_gram286_right.bind (run row27034Orientation.signs 14 0xb054504154b0b46064204296b463546363406420631042b0b2606120) = box27034_4_gram288_run0 :=
  box27034_4_gram288_run0_eq

def box27034_4_gram288 : Tree 12 := .close 14 0xb054504154b0b46064204296b463546363406420631042b0b2606120
private theorem box27034_4_gram288_checked : box27034_4_gram288.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram286_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram288_run (by decide +kernel)

def box27034_4_gram286 : Tree 12 := .split 5 0x50b1b430b130b410b310 0 6 (135236266643701) box27034_4_gram287 box27034_4_gram288
private theorem box27034_4_gram286_checked : box27034_4_gram286.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram285_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram286_run box27034_4_gram286_left_eq box27034_4_gram286_right_eq box27034_4_gram287_checked box27034_4_gram288_checked

private def box27034_4_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram285_right.bind (run row27034Orientation.signs 27 0xb45154b0b460b140642042969264506164b042b0b4606140b46354636143634063106143631061436320321021b0b260b430b130b310))).map Grid.toRows)
private def box27034_4_gram289_run0 : Option (Grid 12) := box27034_4_gram289_run0Rows.map Grid.ofRows
private theorem box27034_4_gram289_run0_eq : (box27034_4_gram285_right.bind (run row27034Orientation.signs 27 0xb45154b0b460b140642042969264506164b042b0b4606140b46354636143634063106143631061436320321021b0b260b430b130b310)) = box27034_4_gram289_run0 := by decide +kernel

private theorem box27034_4_gram289_run : box27034_4_gram285_right.bind (run row27034Orientation.signs 27 0xb45154b0b460b140642042969264506164b042b0b4606140b46354636143634063106143631061436320321021b0b260b430b130b310) = box27034_4_gram289_run0 :=
  box27034_4_gram289_run0_eq

def box27034_4_gram289 : Tree 12 := .close 27 0xb45154b0b460b140642042969264506164b042b0b4606140b46354636143634063106143631061436320321021b0b260b430b130b310
private theorem box27034_4_gram289_checked : box27034_4_gram289.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram285_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram289_run (by decide +kernel)

def box27034_4_gram285 : Tree 12 := .split 2 0x42966340 0 11 (39385486352435) box27034_4_gram286 box27034_4_gram289
private theorem box27034_4_gram285_checked : box27034_4_gram285.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram277_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram285_run box27034_4_gram285_left_eq box27034_4_gram285_right_eq box27034_4_gram286_checked box27034_4_gram289_checked

def box27034_4_gram277 : Tree 12 := .split 1 0x6140 4 6 (-64837470614227) box27034_4_gram278 box27034_4_gram285
private theorem box27034_4_gram277_checked : box27034_4_gram277.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram276_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram277_run box27034_4_gram277_left_eq box27034_4_gram277_right_eq box27034_4_gram278_checked box27034_4_gram285_checked

private def box27034_4_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram276_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_4_gram290_run0 : Option (Grid 12) := box27034_4_gram290_run0Rows.map Grid.ofRows
private theorem box27034_4_gram290_run0_eq : (box27034_4_gram276_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_4_gram290_run0 := by decide +kernel

private theorem box27034_4_gram290_run : box27034_4_gram276_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_4_gram290_run0 :=
  box27034_4_gram290_run0_eq

private def box27034_4_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram290_run0 0 0 4 6 (-64837470614227) false).map Grid.toRows)
private def box27034_4_gram290_left : Option (Grid 12) := box27034_4_gram290_leftRows.map Grid.ofRows
private theorem box27034_4_gram290_left_eq : splitChild? row27034Orientation.signs box27034_4_gram290_run0 0 0 4 6 (-64837470614227) false = box27034_4_gram290_left := by decide +kernel

private def box27034_4_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram290_run0 0 0 4 6 (-64837470614227) true).map Grid.toRows)
private def box27034_4_gram290_right : Option (Grid 12) := box27034_4_gram290_rightRows.map Grid.ofRows
private theorem box27034_4_gram290_right_eq : splitChild? row27034Orientation.signs box27034_4_gram290_run0 0 0 4 6 (-64837470614227) true = box27034_4_gram290_right := by decide +kernel

private def box27034_4_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram290_left.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_4_gram291_run0 : Option (Grid 12) := box27034_4_gram291_run0Rows.map Grid.ofRows
private theorem box27034_4_gram291_run0_eq : (box27034_4_gram290_left.bind (run row27034Orientation.signs 1 0x4296)) = box27034_4_gram291_run0 := by decide +kernel

private theorem box27034_4_gram291_run : box27034_4_gram290_left.bind (run row27034Orientation.signs 1 0x4296) = box27034_4_gram291_run0 :=
  box27034_4_gram291_run0_eq

private def box27034_4_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram291_run0 0 0 0 6 (182168797330018) false).map Grid.toRows)
private def box27034_4_gram291_left : Option (Grid 12) := box27034_4_gram291_leftRows.map Grid.ofRows
private theorem box27034_4_gram291_left_eq : splitChild? row27034Orientation.signs box27034_4_gram291_run0 0 0 0 6 (182168797330018) false = box27034_4_gram291_left := by decide +kernel

private def box27034_4_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram291_run0 0 0 0 6 (182168797330018) true).map Grid.toRows)
private def box27034_4_gram291_right : Option (Grid 12) := box27034_4_gram291_rightRows.map Grid.ofRows
private theorem box27034_4_gram291_right_eq : splitChild? row27034Orientation.signs box27034_4_gram291_run0 0 0 0 6 (182168797330018) true = box27034_4_gram291_right := by decide +kernel

private def box27034_4_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram291_left.bind (run row27034Orientation.signs 14 0x62406420429692644296926442969264426042b0b260421021606140))).map Grid.toRows)
private def box27034_4_gram292_run0 : Option (Grid 12) := box27034_4_gram292_run0Rows.map Grid.ofRows
private theorem box27034_4_gram292_run0_eq : (box27034_4_gram291_left.bind (run row27034Orientation.signs 14 0x62406420429692644296926442969264426042b0b260421021606140)) = box27034_4_gram292_run0 := by decide +kernel

private theorem box27034_4_gram292_run : box27034_4_gram291_left.bind (run row27034Orientation.signs 14 0x62406420429692644296926442969264426042b0b260421021606140) = box27034_4_gram292_run0 :=
  box27034_4_gram292_run0_eq

def box27034_4_gram292 : Tree 12 := .close 14 0x62406420429692644296926442969264426042b0b260421021606140
private theorem box27034_4_gram292_checked : box27034_4_gram292.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram291_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram292_run (by decide +kernel)

private def box27034_4_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram291_right.bind (run row27034Orientation.signs 22 0x429692b3b96342b0b460b410b31063103210936460b2b162b062b26021606140631060b2b062b26061406120))).map Grid.toRows)
private def box27034_4_gram293_run0 : Option (Grid 12) := box27034_4_gram293_run0Rows.map Grid.ofRows
private theorem box27034_4_gram293_run0_eq : (box27034_4_gram291_right.bind (run row27034Orientation.signs 22 0x429692b3b96342b0b460b410b31063103210936460b2b162b062b26021606140631060b2b062b26061406120)) = box27034_4_gram293_run0 := by decide +kernel

private theorem box27034_4_gram293_run : box27034_4_gram291_right.bind (run row27034Orientation.signs 22 0x429692b3b96342b0b460b410b31063103210936460b2b162b062b26021606140631060b2b062b26061406120) = box27034_4_gram293_run0 :=
  box27034_4_gram293_run0_eq

def box27034_4_gram293 : Tree 12 := .close 22 0x429692b3b96342b0b460b410b31063103210936460b2b162b062b26021606140631060b2b062b26061406120
private theorem box27034_4_gram293_checked : box27034_4_gram293.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram291_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram293_run (by decide +kernel)

def box27034_4_gram291 : Tree 12 := .split 1 0x4296 0 6 (182168797330018) box27034_4_gram292 box27034_4_gram293
private theorem box27034_4_gram291_checked : box27034_4_gram291.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram290_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram291_run box27034_4_gram291_left_eq box27034_4_gram291_right_eq box27034_4_gram292_checked box27034_4_gram293_checked

private def box27034_4_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram290_right.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_4_gram294_run0 : Option (Grid 12) := box27034_4_gram294_run0Rows.map Grid.ofRows
private theorem box27034_4_gram294_run0_eq : (box27034_4_gram290_right.bind (run row27034Orientation.signs 1 0x4296)) = box27034_4_gram294_run0 := by decide +kernel

private theorem box27034_4_gram294_run : box27034_4_gram290_right.bind (run row27034Orientation.signs 1 0x4296) = box27034_4_gram294_run0 :=
  box27034_4_gram294_run0_eq

private def box27034_4_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram294_run0 0 0 0 6 (182168797330018) false).map Grid.toRows)
private def box27034_4_gram294_left : Option (Grid 12) := box27034_4_gram294_leftRows.map Grid.ofRows
private theorem box27034_4_gram294_left_eq : splitChild? row27034Orientation.signs box27034_4_gram294_run0 0 0 0 6 (182168797330018) false = box27034_4_gram294_left := by decide +kernel

private def box27034_4_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram294_run0 0 0 0 6 (182168797330018) true).map Grid.toRows)
private def box27034_4_gram294_right : Option (Grid 12) := box27034_4_gram294_rightRows.map Grid.ofRows
private theorem box27034_4_gram294_right_eq : splitChild? row27034Orientation.signs box27034_4_gram294_run0 0 0 0 6 (182168797330018) true = box27034_4_gram294_right := by decide +kernel

private def box27034_4_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram294_left.bind (run row27034Orientation.signs 23 0xb064b0626042b4506420504154b0b460b2604260b41042105061b16021606140b43054636143b062b26063406310))).map Grid.toRows)
private def box27034_4_gram295_run0 : Option (Grid 12) := box27034_4_gram295_run0Rows.map Grid.ofRows
private theorem box27034_4_gram295_run0_eq : (box27034_4_gram294_left.bind (run row27034Orientation.signs 23 0xb064b0626042b4506420504154b0b460b2604260b41042105061b16021606140b43054636143b062b26063406310)) = box27034_4_gram295_run0 := by decide +kernel

private theorem box27034_4_gram295_run : box27034_4_gram294_left.bind (run row27034Orientation.signs 23 0xb064b0626042b4506420504154b0b460b2604260b41042105061b16021606140b43054636143b062b26063406310) = box27034_4_gram295_run0 :=
  box27034_4_gram295_run0_eq

def box27034_4_gram295 : Tree 12 := .close 23 0xb064b0626042b4506420504154b0b460b2604260b41042105061b16021606140b43054636143b062b26063406310
private theorem box27034_4_gram295_checked : box27034_4_gram295.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram294_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram295_run (by decide +kernel)

private def box27034_4_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram294_right.bind (run row27034Orientation.signs 8 0x64204260421060b2b260216061406120))).map Grid.toRows)
private def box27034_4_gram296_run0 : Option (Grid 12) := box27034_4_gram296_run0Rows.map Grid.ofRows
private theorem box27034_4_gram296_run0_eq : (box27034_4_gram294_right.bind (run row27034Orientation.signs 8 0x64204260421060b2b260216061406120)) = box27034_4_gram296_run0 := by decide +kernel

private theorem box27034_4_gram296_run : box27034_4_gram294_right.bind (run row27034Orientation.signs 8 0x64204260421060b2b260216061406120) = box27034_4_gram296_run0 :=
  box27034_4_gram296_run0_eq

def box27034_4_gram296 : Tree 12 := .close 8 0x64204260421060b2b260216061406120
private theorem box27034_4_gram296_checked : box27034_4_gram296.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram294_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram296_run (by decide +kernel)

def box27034_4_gram294 : Tree 12 := .split 1 0x4296 0 6 (182168797330018) box27034_4_gram295 box27034_4_gram296
private theorem box27034_4_gram294_checked : box27034_4_gram294.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram290_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram294_run box27034_4_gram294_left_eq box27034_4_gram294_right_eq box27034_4_gram295_checked box27034_4_gram296_checked

def box27034_4_gram290 : Tree 12 := .split 1 0x6120 4 6 (-64837470614227) box27034_4_gram291 box27034_4_gram294
private theorem box27034_4_gram290_checked : box27034_4_gram290.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram276_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram290_run box27034_4_gram290_left_eq box27034_4_gram290_right_eq box27034_4_gram291_checked box27034_4_gram294_checked

def box27034_4_gram276 : Tree 12 := .split 0 0x0 0 6 (158702531986860) box27034_4_gram277 box27034_4_gram290
private theorem box27034_4_gram276_checked : box27034_4_gram276.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram275_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram276_run box27034_4_gram276_left_eq box27034_4_gram276_right_eq box27034_4_gram277_checked box27034_4_gram290_checked

private theorem box27034_4_gram297_run : box27034_4_gram275_right.bind (run row27034Orientation.signs 0 0x0) = box27034_4_gram275_right :=
  run_from_zero row27034Orientation.signs 0 box27034_4_gram275_right

private def box27034_4_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram275_right 0 0 0 6 (158702531986860) false).map Grid.toRows)
private def box27034_4_gram297_left : Option (Grid 12) := box27034_4_gram297_leftRows.map Grid.ofRows
private theorem box27034_4_gram297_left_eq : splitChild? row27034Orientation.signs box27034_4_gram275_right 0 0 0 6 (158702531986860) false = box27034_4_gram297_left := by decide +kernel

private def box27034_4_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram275_right 0 0 0 6 (158702531986860) true).map Grid.toRows)
private def box27034_4_gram297_right : Option (Grid 12) := box27034_4_gram297_rightRows.map Grid.ofRows
private theorem box27034_4_gram297_right_eq : splitChild? row27034Orientation.signs box27034_4_gram275_right 0 0 0 6 (158702531986860) true = box27034_4_gram297_right := by decide +kernel

private theorem box27034_4_gram298_run : box27034_4_gram297_left.bind (run row27034Orientation.signs 0 0x0) = box27034_4_gram297_left :=
  run_from_zero row27034Orientation.signs 0 box27034_4_gram297_left

private def box27034_4_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram297_left 0 0 4 6 (-64837470614227) false).map Grid.toRows)
private def box27034_4_gram298_left : Option (Grid 12) := box27034_4_gram298_leftRows.map Grid.ofRows
private theorem box27034_4_gram298_left_eq : splitChild? row27034Orientation.signs box27034_4_gram297_left 0 0 4 6 (-64837470614227) false = box27034_4_gram298_left := by decide +kernel

private def box27034_4_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram297_left 0 0 4 6 (-64837470614227) true).map Grid.toRows)
private def box27034_4_gram298_right : Option (Grid 12) := box27034_4_gram298_rightRows.map Grid.ofRows
private theorem box27034_4_gram298_right_eq : splitChild? row27034Orientation.signs box27034_4_gram297_left 0 0 4 6 (-64837470614227) true = box27034_4_gram298_right := by decide +kernel

private def box27034_4_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram298_left.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_4_gram299_run0 : Option (Grid 12) := box27034_4_gram299_run0Rows.map Grid.ofRows
private theorem box27034_4_gram299_run0_eq : (box27034_4_gram298_left.bind (run row27034Orientation.signs 1 0x4296)) = box27034_4_gram299_run0 := by decide +kernel

private theorem box27034_4_gram299_run : box27034_4_gram298_left.bind (run row27034Orientation.signs 1 0x4296) = box27034_4_gram299_run0 :=
  box27034_4_gram299_run0_eq

private def box27034_4_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram299_run0 0 0 0 11 (86885365301218) false).map Grid.toRows)
private def box27034_4_gram299_left : Option (Grid 12) := box27034_4_gram299_leftRows.map Grid.ofRows
private theorem box27034_4_gram299_left_eq : splitChild? row27034Orientation.signs box27034_4_gram299_run0 0 0 0 11 (86885365301218) false = box27034_4_gram299_left := by decide +kernel

private def box27034_4_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram299_run0 0 0 0 11 (86885365301218) true).map Grid.toRows)
private def box27034_4_gram299_right : Option (Grid 12) := box27034_4_gram299_rightRows.map Grid.ofRows
private theorem box27034_4_gram299_right_eq : splitChild? row27034Orientation.signs box27034_4_gram299_run0 0 0 0 11 (86885365301218) true = box27034_4_gram299_right := by decide +kernel

private def box27034_4_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram299_left.bind (run row27034Orientation.signs 6 0x42b0421021b0b260b130b410))).map Grid.toRows)
private def box27034_4_gram300_run0 : Option (Grid 12) := box27034_4_gram300_run0Rows.map Grid.ofRows
private theorem box27034_4_gram300_run0_eq : (box27034_4_gram299_left.bind (run row27034Orientation.signs 6 0x42b0421021b0b260b130b410)) = box27034_4_gram300_run0 := by decide +kernel

private theorem box27034_4_gram300_run : box27034_4_gram299_left.bind (run row27034Orientation.signs 6 0x42b0421021b0b260b130b410) = box27034_4_gram300_run0 :=
  box27034_4_gram300_run0_eq

private def box27034_4_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram300_run0 0 0 0 6 (135236266643701) false).map Grid.toRows)
private def box27034_4_gram300_left : Option (Grid 12) := box27034_4_gram300_leftRows.map Grid.ofRows
private theorem box27034_4_gram300_left_eq : splitChild? row27034Orientation.signs box27034_4_gram300_run0 0 0 0 6 (135236266643701) false = box27034_4_gram300_left := by decide +kernel

private def box27034_4_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram300_run0 0 0 0 6 (135236266643701) true).map Grid.toRows)
private def box27034_4_gram300_right : Option (Grid 12) := box27034_4_gram300_rightRows.map Grid.ofRows
private theorem box27034_4_gram300_right_eq : splitChild? row27034Orientation.signs box27034_4_gram300_run0 0 0 0 6 (135236266643701) true = box27034_4_gram300_right := by decide +kernel

private def box27034_4_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram300_left.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_4_gram301_run0 : Option (Grid 12) := box27034_4_gram301_run0Rows.map Grid.ofRows
private theorem box27034_4_gram301_run0_eq : (box27034_4_gram300_left.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_4_gram301_run0 := by decide +kernel

private theorem box27034_4_gram301_run : box27034_4_gram300_left.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_4_gram301_run0 :=
  box27034_4_gram301_run0_eq

def box27034_4_gram301 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_4_gram301_checked : box27034_4_gram301.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram300_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram301_run (by decide +kernel)

private def box27034_4_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram300_right.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_4_gram302_run0 : Option (Grid 12) := box27034_4_gram302_run0Rows.map Grid.ofRows
private theorem box27034_4_gram302_run0_eq : (box27034_4_gram300_right.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_4_gram302_run0 := by decide +kernel

private theorem box27034_4_gram302_run : box27034_4_gram300_right.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_4_gram302_run0 :=
  box27034_4_gram302_run0_eq

def box27034_4_gram302 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_4_gram302_checked : box27034_4_gram302.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram300_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram302_run (by decide +kernel)

def box27034_4_gram300 : Tree 12 := .split 6 0x42b0421021b0b260b130b410 0 6 (135236266643701) box27034_4_gram301 box27034_4_gram302
private theorem box27034_4_gram300_checked : box27034_4_gram300.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram299_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram300_run box27034_4_gram300_left_eq box27034_4_gram300_right_eq box27034_4_gram301_checked box27034_4_gram302_checked

private def box27034_4_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram299_right.bind (run row27034Orientation.signs 7 0x4231421061b021b0b260b430b310))).map Grid.toRows)
private def box27034_4_gram303_run0 : Option (Grid 12) := box27034_4_gram303_run0Rows.map Grid.ofRows
private theorem box27034_4_gram303_run0_eq : (box27034_4_gram299_right.bind (run row27034Orientation.signs 7 0x4231421061b021b0b260b430b310)) = box27034_4_gram303_run0 := by decide +kernel

private theorem box27034_4_gram303_run : box27034_4_gram299_right.bind (run row27034Orientation.signs 7 0x4231421061b021b0b260b430b310) = box27034_4_gram303_run0 :=
  box27034_4_gram303_run0_eq

private def box27034_4_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram303_run0 0 0 0 6 (135236266643701) false).map Grid.toRows)
private def box27034_4_gram303_left : Option (Grid 12) := box27034_4_gram303_leftRows.map Grid.ofRows
private theorem box27034_4_gram303_left_eq : splitChild? row27034Orientation.signs box27034_4_gram303_run0 0 0 0 6 (135236266643701) false = box27034_4_gram303_left := by decide +kernel

private def box27034_4_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram303_run0 0 0 0 6 (135236266643701) true).map Grid.toRows)
private def box27034_4_gram303_right : Option (Grid 12) := box27034_4_gram303_rightRows.map Grid.ofRows
private theorem box27034_4_gram303_right_eq : splitChild? row27034Orientation.signs box27034_4_gram303_run0 0 0 0 6 (135236266643701) true = box27034_4_gram303_right := by decide +kernel

private def box27034_4_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram303_left.bind (run row27034Orientation.signs 4 0xb064b46363406310))).map Grid.toRows)
private def box27034_4_gram304_run0 : Option (Grid 12) := box27034_4_gram304_run0Rows.map Grid.ofRows
private theorem box27034_4_gram304_run0_eq : (box27034_4_gram303_left.bind (run row27034Orientation.signs 4 0xb064b46363406310)) = box27034_4_gram304_run0 := by decide +kernel

private theorem box27034_4_gram304_run : box27034_4_gram303_left.bind (run row27034Orientation.signs 4 0xb064b46363406310) = box27034_4_gram304_run0 :=
  box27034_4_gram304_run0_eq

def box27034_4_gram304 : Tree 12 := .close 4 0xb064b46363406310
private theorem box27034_4_gram304_checked : box27034_4_gram304.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram303_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram304_run (by decide +kernel)

private def box27034_4_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram303_right.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_4_gram305_run0 : Option (Grid 12) := box27034_4_gram305_run0Rows.map Grid.ofRows
private theorem box27034_4_gram305_run0_eq : (box27034_4_gram303_right.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_4_gram305_run0 := by decide +kernel

private theorem box27034_4_gram305_run : box27034_4_gram303_right.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_4_gram305_run0 :=
  box27034_4_gram305_run0_eq

def box27034_4_gram305 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_4_gram305_checked : box27034_4_gram305.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram303_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram305_run (by decide +kernel)

def box27034_4_gram303 : Tree 12 := .split 7 0x4231421061b021b0b260b430b310 0 6 (135236266643701) box27034_4_gram304 box27034_4_gram305
private theorem box27034_4_gram303_checked : box27034_4_gram303.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram299_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram303_run box27034_4_gram303_left_eq box27034_4_gram303_right_eq box27034_4_gram304_checked box27034_4_gram305_checked

def box27034_4_gram299 : Tree 12 := .split 1 0x4296 0 11 (86885365301218) box27034_4_gram300 box27034_4_gram303
private theorem box27034_4_gram299_checked : box27034_4_gram299.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram298_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram299_run box27034_4_gram299_left_eq box27034_4_gram299_right_eq box27034_4_gram300_checked box27034_4_gram303_checked

private def box27034_4_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram298_right.bind (run row27034Orientation.signs 1 0x6340))).map Grid.toRows)
private def box27034_4_gram306_run0 : Option (Grid 12) := box27034_4_gram306_run0Rows.map Grid.ofRows
private theorem box27034_4_gram306_run0_eq : (box27034_4_gram298_right.bind (run row27034Orientation.signs 1 0x6340)) = box27034_4_gram306_run0 := by decide +kernel

private theorem box27034_4_gram306_run : box27034_4_gram298_right.bind (run row27034Orientation.signs 1 0x6340) = box27034_4_gram306_run0 :=
  box27034_4_gram306_run0_eq

private def box27034_4_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram306_run0 0 0 0 11 (86885365301218) false).map Grid.toRows)
private def box27034_4_gram306_left : Option (Grid 12) := box27034_4_gram306_leftRows.map Grid.ofRows
private theorem box27034_4_gram306_left_eq : splitChild? row27034Orientation.signs box27034_4_gram306_run0 0 0 0 11 (86885365301218) false = box27034_4_gram306_left := by decide +kernel

private def box27034_4_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram306_run0 0 0 0 11 (86885365301218) true).map Grid.toRows)
private def box27034_4_gram306_right : Option (Grid 12) := box27034_4_gram306_rightRows.map Grid.ofRows
private theorem box27034_4_gram306_right_eq : splitChild? row27034Orientation.signs box27034_4_gram306_run0 0 0 0 11 (86885365301218) true = box27034_4_gram306_right := by decide +kernel

private def box27034_4_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram306_left.bind (run row27034Orientation.signs 12 0xb064b4636340631061436320321061b021b0b260b430b310))).map Grid.toRows)
private def box27034_4_gram307_run0 : Option (Grid 12) := box27034_4_gram307_run0Rows.map Grid.ofRows
private theorem box27034_4_gram307_run0_eq : (box27034_4_gram306_left.bind (run row27034Orientation.signs 12 0xb064b4636340631061436320321061b021b0b260b430b310)) = box27034_4_gram307_run0 := by decide +kernel

private theorem box27034_4_gram307_run : box27034_4_gram306_left.bind (run row27034Orientation.signs 12 0xb064b4636340631061436320321061b021b0b260b430b310) = box27034_4_gram307_run0 :=
  box27034_4_gram307_run0_eq

def box27034_4_gram307 : Tree 12 := .close 12 0xb064b4636340631061436320321061b021b0b260b430b310
private theorem box27034_4_gram307_checked : box27034_4_gram307.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram306_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram307_run (by decide +kernel)

private def box27034_4_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram306_right.bind (run row27034Orientation.signs 7 0x6420421042b621b0b460b260b430))).map Grid.toRows)
private def box27034_4_gram308_run0 : Option (Grid 12) := box27034_4_gram308_run0Rows.map Grid.ofRows
private theorem box27034_4_gram308_run0_eq : (box27034_4_gram306_right.bind (run row27034Orientation.signs 7 0x6420421042b621b0b460b260b430)) = box27034_4_gram308_run0 := by decide +kernel

private theorem box27034_4_gram308_run : box27034_4_gram306_right.bind (run row27034Orientation.signs 7 0x6420421042b621b0b460b260b430) = box27034_4_gram308_run0 :=
  box27034_4_gram308_run0_eq

def box27034_4_gram308 : Tree 12 := .close 7 0x6420421042b621b0b460b260b430
private theorem box27034_4_gram308_checked : box27034_4_gram308.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram306_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram308_run (by decide +kernel)

def box27034_4_gram306 : Tree 12 := .split 1 0x6340 0 11 (86885365301218) box27034_4_gram307 box27034_4_gram308
private theorem box27034_4_gram306_checked : box27034_4_gram306.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram298_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram306_run box27034_4_gram306_left_eq box27034_4_gram306_right_eq box27034_4_gram307_checked box27034_4_gram308_checked

def box27034_4_gram298 : Tree 12 := .split 0 0x0 4 6 (-64837470614227) box27034_4_gram299 box27034_4_gram306
private theorem box27034_4_gram298_checked : box27034_4_gram298.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram297_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram298_run box27034_4_gram298_left_eq box27034_4_gram298_right_eq box27034_4_gram299_checked box27034_4_gram306_checked

private def box27034_4_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram297_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_4_gram309_run0 : Option (Grid 12) := box27034_4_gram309_run0Rows.map Grid.ofRows
private theorem box27034_4_gram309_run0_eq : (box27034_4_gram297_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_4_gram309_run0 := by decide +kernel

private theorem box27034_4_gram309_run : box27034_4_gram297_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_4_gram309_run0 :=
  box27034_4_gram309_run0_eq

private def box27034_4_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram309_run0 0 0 4 6 (-64837470614227) false).map Grid.toRows)
private def box27034_4_gram309_left : Option (Grid 12) := box27034_4_gram309_leftRows.map Grid.ofRows
private theorem box27034_4_gram309_left_eq : splitChild? row27034Orientation.signs box27034_4_gram309_run0 0 0 4 6 (-64837470614227) false = box27034_4_gram309_left := by decide +kernel

private def box27034_4_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram309_run0 0 0 4 6 (-64837470614227) true).map Grid.toRows)
private def box27034_4_gram309_right : Option (Grid 12) := box27034_4_gram309_rightRows.map Grid.ofRows
private theorem box27034_4_gram309_right_eq : splitChild? row27034Orientation.signs box27034_4_gram309_run0 0 0 4 6 (-64837470614227) true = box27034_4_gram309_right := by decide +kernel

private theorem box27034_4_gram310_run : box27034_4_gram309_left.bind (run row27034Orientation.signs 0 0x0) = box27034_4_gram309_left :=
  run_from_zero row27034Orientation.signs 0 box27034_4_gram309_left

private def box27034_4_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram309_left 0 0 0 11 (86885365301218) false).map Grid.toRows)
private def box27034_4_gram310_left : Option (Grid 12) := box27034_4_gram310_leftRows.map Grid.ofRows
private theorem box27034_4_gram310_left_eq : splitChild? row27034Orientation.signs box27034_4_gram309_left 0 0 0 11 (86885365301218) false = box27034_4_gram310_left := by decide +kernel

private def box27034_4_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram309_left 0 0 0 11 (86885365301218) true).map Grid.toRows)
private def box27034_4_gram310_right : Option (Grid 12) := box27034_4_gram310_rightRows.map Grid.ofRows
private theorem box27034_4_gram310_right_eq : splitChild? row27034Orientation.signs box27034_4_gram309_left 0 0 0 11 (86885365301218) true = box27034_4_gram310_right := by decide +kernel

private def box27034_4_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram310_left.bind (run row27034Orientation.signs 5 0x421021b0b260b430b410))).map Grid.toRows)
private def box27034_4_gram311_run0 : Option (Grid 12) := box27034_4_gram311_run0Rows.map Grid.ofRows
private theorem box27034_4_gram311_run0_eq : (box27034_4_gram310_left.bind (run row27034Orientation.signs 5 0x421021b0b260b430b410)) = box27034_4_gram311_run0 := by decide +kernel

private theorem box27034_4_gram311_run : box27034_4_gram310_left.bind (run row27034Orientation.signs 5 0x421021b0b260b430b410) = box27034_4_gram311_run0 :=
  box27034_4_gram311_run0_eq

private def box27034_4_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram311_run0 0 0 0 6 (182168797330018) false).map Grid.toRows)
private def box27034_4_gram311_left : Option (Grid 12) := box27034_4_gram311_leftRows.map Grid.ofRows
private theorem box27034_4_gram311_left_eq : splitChild? row27034Orientation.signs box27034_4_gram311_run0 0 0 0 6 (182168797330018) false = box27034_4_gram311_left := by decide +kernel

private def box27034_4_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram311_run0 0 0 0 6 (182168797330018) true).map Grid.toRows)
private def box27034_4_gram311_right : Option (Grid 12) := box27034_4_gram311_rightRows.map Grid.ofRows
private theorem box27034_4_gram311_right_eq : splitChild? row27034Orientation.signs box27034_4_gram311_run0 0 0 0 6 (182168797330018) true = box27034_4_gram311_right := by decide +kernel

private def box27034_4_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram311_left.bind (run row27034Orientation.signs 16 0x429692b3b96342b0b460b410b310631032109364b260b1602160634061406310))).map Grid.toRows)
private def box27034_4_gram312_run0 : Option (Grid 12) := box27034_4_gram312_run0Rows.map Grid.ofRows
private theorem box27034_4_gram312_run0_eq : (box27034_4_gram311_left.bind (run row27034Orientation.signs 16 0x429692b3b96342b0b460b410b310631032109364b260b1602160634061406310)) = box27034_4_gram312_run0 := by decide +kernel

private theorem box27034_4_gram312_run : box27034_4_gram311_left.bind (run row27034Orientation.signs 16 0x429692b3b96342b0b460b410b310631032109364b260b1602160634061406310) = box27034_4_gram312_run0 :=
  box27034_4_gram312_run0_eq

def box27034_4_gram312 : Tree 12 := .close 16 0x429692b3b96342b0b460b410b310631032109364b260b1602160634061406310
private theorem box27034_4_gram312_checked : box27034_4_gram312.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram311_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram312_run (by decide +kernel)

private def box27034_4_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram311_right.bind (run row27034Orientation.signs 13 0xb31032109364b260b16021606340631060b242b0b26061406120))).map Grid.toRows)
private def box27034_4_gram313_run0 : Option (Grid 12) := box27034_4_gram313_run0Rows.map Grid.ofRows
private theorem box27034_4_gram313_run0_eq : (box27034_4_gram311_right.bind (run row27034Orientation.signs 13 0xb31032109364b260b16021606340631060b242b0b26061406120)) = box27034_4_gram313_run0 := by decide +kernel

private theorem box27034_4_gram313_run : box27034_4_gram311_right.bind (run row27034Orientation.signs 13 0xb31032109364b260b16021606340631060b242b0b26061406120) = box27034_4_gram313_run0 :=
  box27034_4_gram313_run0_eq

private def box27034_4_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram313_run0 0 0 4 6 (-88303735957386) false).map Grid.toRows)
private def box27034_4_gram313_left : Option (Grid 12) := box27034_4_gram313_leftRows.map Grid.ofRows
private theorem box27034_4_gram313_left_eq : splitChild? row27034Orientation.signs box27034_4_gram313_run0 0 0 4 6 (-88303735957386) false = box27034_4_gram313_left := by decide +kernel

private def box27034_4_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram313_run0 0 0 4 6 (-88303735957386) true).map Grid.toRows)
private def box27034_4_gram313_right : Option (Grid 12) := box27034_4_gram313_rightRows.map Grid.ofRows
private theorem box27034_4_gram313_right_eq : splitChild? row27034Orientation.signs box27034_4_gram313_run0 0 0 4 6 (-88303735957386) true = box27034_4_gram313_right := by decide +kernel

private def box27034_4_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram313_left.bind (run row27034Orientation.signs 6 0x6420429692b3b96342606340))).map Grid.toRows)
private def box27034_4_gram314_run0 : Option (Grid 12) := box27034_4_gram314_run0Rows.map Grid.ofRows
private theorem box27034_4_gram314_run0_eq : (box27034_4_gram313_left.bind (run row27034Orientation.signs 6 0x6420429692b3b96342606340)) = box27034_4_gram314_run0 := by decide +kernel

private theorem box27034_4_gram314_run : box27034_4_gram313_left.bind (run row27034Orientation.signs 6 0x6420429692b3b96342606340) = box27034_4_gram314_run0 :=
  box27034_4_gram314_run0_eq

def box27034_4_gram314 : Tree 12 := .close 6 0x6420429692b3b96342606340
private theorem box27034_4_gram314_checked : box27034_4_gram314.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram313_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram314_run (by decide +kernel)

private def box27034_4_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram313_right.bind (run row27034Orientation.signs 3 0x429692644260))).map Grid.toRows)
private def box27034_4_gram315_run0 : Option (Grid 12) := box27034_4_gram315_run0Rows.map Grid.ofRows
private theorem box27034_4_gram315_run0_eq : (box27034_4_gram313_right.bind (run row27034Orientation.signs 3 0x429692644260)) = box27034_4_gram315_run0 := by decide +kernel

private theorem box27034_4_gram315_run : box27034_4_gram313_right.bind (run row27034Orientation.signs 3 0x429692644260) = box27034_4_gram315_run0 :=
  box27034_4_gram315_run0_eq

def box27034_4_gram315 : Tree 12 := .close 3 0x429692644260
private theorem box27034_4_gram315_checked : box27034_4_gram315.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram313_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram315_run (by decide +kernel)

def box27034_4_gram313 : Tree 12 := .split 13 0xb31032109364b260b16021606340631060b242b0b26061406120 4 6 (-88303735957386) box27034_4_gram314 box27034_4_gram315
private theorem box27034_4_gram313_checked : box27034_4_gram313.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram311_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram313_run box27034_4_gram313_left_eq box27034_4_gram313_right_eq box27034_4_gram314_checked box27034_4_gram315_checked

def box27034_4_gram311 : Tree 12 := .split 5 0x421021b0b260b430b410 0 6 (182168797330018) box27034_4_gram312 box27034_4_gram313
private theorem box27034_4_gram311_checked : box27034_4_gram311.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram310_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram311_run box27034_4_gram311_left_eq box27034_4_gram311_right_eq box27034_4_gram312_checked box27034_4_gram313_checked

private def box27034_4_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram310_right.bind (run row27034Orientation.signs 4 0x4231421021b0b260))).map Grid.toRows)
private def box27034_4_gram316_run0 : Option (Grid 12) := box27034_4_gram316_run0Rows.map Grid.ofRows
private theorem box27034_4_gram316_run0_eq : (box27034_4_gram310_right.bind (run row27034Orientation.signs 4 0x4231421021b0b260)) = box27034_4_gram316_run0 := by decide +kernel

private theorem box27034_4_gram316_run : box27034_4_gram310_right.bind (run row27034Orientation.signs 4 0x4231421021b0b260) = box27034_4_gram316_run0 :=
  box27034_4_gram316_run0_eq

private def box27034_4_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram316_run0 0 0 0 6 (182168797330018) false).map Grid.toRows)
private def box27034_4_gram316_left : Option (Grid 12) := box27034_4_gram316_leftRows.map Grid.ofRows
private theorem box27034_4_gram316_left_eq : splitChild? row27034Orientation.signs box27034_4_gram316_run0 0 0 0 6 (182168797330018) false = box27034_4_gram316_left := by decide +kernel

private def box27034_4_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram316_run0 0 0 0 6 (182168797330018) true).map Grid.toRows)
private def box27034_4_gram316_right : Option (Grid 12) := box27034_4_gram316_rightRows.map Grid.ofRows
private theorem box27034_4_gram316_right_eq : splitChild? row27034Orientation.signs box27034_4_gram316_run0 0 0 0 6 (182168797330018) true = box27034_4_gram316_right := by decide +kernel

private def box27034_4_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram316_left.bind (run row27034Orientation.signs 15 0x429692b3b96342b0b460b410b310631032109364b463b160634061406310))).map Grid.toRows)
private def box27034_4_gram317_run0 : Option (Grid 12) := box27034_4_gram317_run0Rows.map Grid.ofRows
private theorem box27034_4_gram317_run0_eq : (box27034_4_gram316_left.bind (run row27034Orientation.signs 15 0x429692b3b96342b0b460b410b310631032109364b463b160634061406310)) = box27034_4_gram317_run0 := by decide +kernel

private theorem box27034_4_gram317_run : box27034_4_gram316_left.bind (run row27034Orientation.signs 15 0x429692b3b96342b0b460b410b310631032109364b463b160634061406310) = box27034_4_gram317_run0 :=
  box27034_4_gram317_run0_eq

def box27034_4_gram317 : Tree 12 := .close 15 0x429692b3b96342b0b460b410b310631032109364b463b160634061406310
private theorem box27034_4_gram317_checked : box27034_4_gram317.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram316_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram317_run (by decide +kernel)

private def box27034_4_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram316_right.bind (run row27034Orientation.signs 14 0x6420429692b3b96393646340b31063103210b2604260b16061406120))).map Grid.toRows)
private def box27034_4_gram318_run0 : Option (Grid 12) := box27034_4_gram318_run0Rows.map Grid.ofRows
private theorem box27034_4_gram318_run0_eq : (box27034_4_gram316_right.bind (run row27034Orientation.signs 14 0x6420429692b3b96393646340b31063103210b2604260b16061406120)) = box27034_4_gram318_run0 := by decide +kernel

private theorem box27034_4_gram318_run : box27034_4_gram316_right.bind (run row27034Orientation.signs 14 0x6420429692b3b96393646340b31063103210b2604260b16061406120) = box27034_4_gram318_run0 :=
  box27034_4_gram318_run0_eq

def box27034_4_gram318 : Tree 12 := .close 14 0x6420429692b3b96393646340b31063103210b2604260b16061406120
private theorem box27034_4_gram318_checked : box27034_4_gram318.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram316_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram318_run (by decide +kernel)

def box27034_4_gram316 : Tree 12 := .split 4 0x4231421021b0b260 0 6 (182168797330018) box27034_4_gram317 box27034_4_gram318
private theorem box27034_4_gram316_checked : box27034_4_gram316.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram310_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram316_run box27034_4_gram316_left_eq box27034_4_gram316_right_eq box27034_4_gram317_checked box27034_4_gram318_checked

def box27034_4_gram310 : Tree 12 := .split 0 0x0 0 11 (86885365301218) box27034_4_gram311 box27034_4_gram316
private theorem box27034_4_gram310_checked : box27034_4_gram310.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram309_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram310_run box27034_4_gram310_left_eq box27034_4_gram310_right_eq box27034_4_gram311_checked box27034_4_gram316_checked

private def box27034_4_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram309_right.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_4_gram319_run0 : Option (Grid 12) := box27034_4_gram319_run0Rows.map Grid.ofRows
private theorem box27034_4_gram319_run0_eq : (box27034_4_gram309_right.bind (run row27034Orientation.signs 1 0x4296)) = box27034_4_gram319_run0 := by decide +kernel

private theorem box27034_4_gram319_run : box27034_4_gram309_right.bind (run row27034Orientation.signs 1 0x4296) = box27034_4_gram319_run0 :=
  box27034_4_gram319_run0_eq

private def box27034_4_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram319_run0 0 0 0 11 (86885365301218) false).map Grid.toRows)
private def box27034_4_gram319_left : Option (Grid 12) := box27034_4_gram319_leftRows.map Grid.ofRows
private theorem box27034_4_gram319_left_eq : splitChild? row27034Orientation.signs box27034_4_gram319_run0 0 0 0 11 (86885365301218) false = box27034_4_gram319_left := by decide +kernel

private def box27034_4_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram319_run0 0 0 0 11 (86885365301218) true).map Grid.toRows)
private def box27034_4_gram319_right : Option (Grid 12) := box27034_4_gram319_rightRows.map Grid.ofRows
private theorem box27034_4_gram319_right_eq : splitChild? row27034Orientation.signs box27034_4_gram319_run0 0 0 0 11 (86885365301218) true = box27034_4_gram319_right := by decide +kernel

private def box27034_4_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram319_left.bind (run row27034Orientation.signs 6 0x421021b0b260b430b410b310))).map Grid.toRows)
private def box27034_4_gram320_run0 : Option (Grid 12) := box27034_4_gram320_run0Rows.map Grid.ofRows
private theorem box27034_4_gram320_run0_eq : (box27034_4_gram319_left.bind (run row27034Orientation.signs 6 0x421021b0b260b430b410b310)) = box27034_4_gram320_run0 := by decide +kernel

private theorem box27034_4_gram320_run : box27034_4_gram319_left.bind (run row27034Orientation.signs 6 0x421021b0b260b430b410b310) = box27034_4_gram320_run0 :=
  box27034_4_gram320_run0_eq

private def box27034_4_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram320_run0 0 0 0 6 (182168797330018) false).map Grid.toRows)
private def box27034_4_gram320_left : Option (Grid 12) := box27034_4_gram320_leftRows.map Grid.ofRows
private theorem box27034_4_gram320_left_eq : splitChild? row27034Orientation.signs box27034_4_gram320_run0 0 0 0 6 (182168797330018) false = box27034_4_gram320_left := by decide +kernel

private def box27034_4_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram320_run0 0 0 0 6 (182168797330018) true).map Grid.toRows)
private def box27034_4_gram320_right : Option (Grid 12) := box27034_4_gram320_rightRows.map Grid.ofRows
private theorem box27034_4_gram320_right_eq : splitChild? row27034Orientation.signs box27034_4_gram320_run0 0 0 0 6 (182168797330018) true = box27034_4_gram320_right := by decide +kernel

private def box27034_4_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram320_left.bind (run row27034Orientation.signs 7 0x604264b042b0b460b46363406310))).map Grid.toRows)
private def box27034_4_gram321_run0 : Option (Grid 12) := box27034_4_gram321_run0Rows.map Grid.ofRows
private theorem box27034_4_gram321_run0_eq : (box27034_4_gram320_left.bind (run row27034Orientation.signs 7 0x604264b042b0b460b46363406310)) = box27034_4_gram321_run0 := by decide +kernel

private theorem box27034_4_gram321_run : box27034_4_gram320_left.bind (run row27034Orientation.signs 7 0x604264b042b0b460b46363406310) = box27034_4_gram321_run0 :=
  box27034_4_gram321_run0_eq

def box27034_4_gram321 : Tree 12 := .close 7 0x604264b042b0b460b46363406310
private theorem box27034_4_gram321_checked : box27034_4_gram321.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram320_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram321_run (by decide +kernel)

private def box27034_4_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram320_right.bind (run row27034Orientation.signs 6 0x429692644260642042b0b260))).map Grid.toRows)
private def box27034_4_gram322_run0 : Option (Grid 12) := box27034_4_gram322_run0Rows.map Grid.ofRows
private theorem box27034_4_gram322_run0_eq : (box27034_4_gram320_right.bind (run row27034Orientation.signs 6 0x429692644260642042b0b260)) = box27034_4_gram322_run0 := by decide +kernel

private theorem box27034_4_gram322_run : box27034_4_gram320_right.bind (run row27034Orientation.signs 6 0x429692644260642042b0b260) = box27034_4_gram322_run0 :=
  box27034_4_gram322_run0_eq

def box27034_4_gram322 : Tree 12 := .close 6 0x429692644260642042b0b260
private theorem box27034_4_gram322_checked : box27034_4_gram322.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram320_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram322_run (by decide +kernel)

def box27034_4_gram320 : Tree 12 := .split 6 0x421021b0b260b430b410b310 0 6 (182168797330018) box27034_4_gram321 box27034_4_gram322
private theorem box27034_4_gram320_checked : box27034_4_gram320.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram319_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram320_run box27034_4_gram320_left_eq box27034_4_gram320_right_eq box27034_4_gram321_checked box27034_4_gram322_checked

private def box27034_4_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram319_right.bind (run row27034Orientation.signs 6 0x42604231421021b0b260b430))).map Grid.toRows)
private def box27034_4_gram323_run0 : Option (Grid 12) := box27034_4_gram323_run0Rows.map Grid.ofRows
private theorem box27034_4_gram323_run0_eq : (box27034_4_gram319_right.bind (run row27034Orientation.signs 6 0x42604231421021b0b260b430)) = box27034_4_gram323_run0 := by decide +kernel

private theorem box27034_4_gram323_run : box27034_4_gram319_right.bind (run row27034Orientation.signs 6 0x42604231421021b0b260b430) = box27034_4_gram323_run0 :=
  box27034_4_gram323_run0_eq

private def box27034_4_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram323_run0 0 0 0 6 (182168797330018) false).map Grid.toRows)
private def box27034_4_gram323_left : Option (Grid 12) := box27034_4_gram323_leftRows.map Grid.ofRows
private theorem box27034_4_gram323_left_eq : splitChild? row27034Orientation.signs box27034_4_gram323_run0 0 0 0 6 (182168797330018) false = box27034_4_gram323_left := by decide +kernel

private def box27034_4_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram323_run0 0 0 0 6 (182168797330018) true).map Grid.toRows)
private def box27034_4_gram323_right : Option (Grid 12) := box27034_4_gram323_rightRows.map Grid.ofRows
private theorem box27034_4_gram323_right_eq : splitChild? row27034Orientation.signs box27034_4_gram323_run0 0 0 0 6 (182168797330018) true = box27034_4_gram323_right := by decide +kernel

private def box27034_4_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram323_left.bind (run row27034Orientation.signs 4 0x604242b0b460b260))).map Grid.toRows)
private def box27034_4_gram324_run0 : Option (Grid 12) := box27034_4_gram324_run0Rows.map Grid.ofRows
private theorem box27034_4_gram324_run0_eq : (box27034_4_gram323_left.bind (run row27034Orientation.signs 4 0x604242b0b460b260)) = box27034_4_gram324_run0 := by decide +kernel

private theorem box27034_4_gram324_run : box27034_4_gram323_left.bind (run row27034Orientation.signs 4 0x604242b0b460b260) = box27034_4_gram324_run0 :=
  box27034_4_gram324_run0_eq

def box27034_4_gram324 : Tree 12 := .close 4 0x604242b0b460b260
private theorem box27034_4_gram324_checked : box27034_4_gram324.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram323_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram324_run (by decide +kernel)

private def box27034_4_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram323_right.bind (run row27034Orientation.signs 4 0x4296926442606420))).map Grid.toRows)
private def box27034_4_gram325_run0 : Option (Grid 12) := box27034_4_gram325_run0Rows.map Grid.ofRows
private theorem box27034_4_gram325_run0_eq : (box27034_4_gram323_right.bind (run row27034Orientation.signs 4 0x4296926442606420)) = box27034_4_gram325_run0 := by decide +kernel

private theorem box27034_4_gram325_run : box27034_4_gram323_right.bind (run row27034Orientation.signs 4 0x4296926442606420) = box27034_4_gram325_run0 :=
  box27034_4_gram325_run0_eq

def box27034_4_gram325 : Tree 12 := .close 4 0x4296926442606420
private theorem box27034_4_gram325_checked : box27034_4_gram325.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram323_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram325_run (by decide +kernel)

def box27034_4_gram323 : Tree 12 := .split 6 0x42604231421021b0b260b430 0 6 (182168797330018) box27034_4_gram324 box27034_4_gram325
private theorem box27034_4_gram323_checked : box27034_4_gram323.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram319_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram323_run box27034_4_gram323_left_eq box27034_4_gram323_right_eq box27034_4_gram324_checked box27034_4_gram325_checked

def box27034_4_gram319 : Tree 12 := .split 1 0x4296 0 11 (86885365301218) box27034_4_gram320 box27034_4_gram323
private theorem box27034_4_gram319_checked : box27034_4_gram319.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram309_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram319_run box27034_4_gram319_left_eq box27034_4_gram319_right_eq box27034_4_gram320_checked box27034_4_gram323_checked

def box27034_4_gram309 : Tree 12 := .split 1 0x6120 4 6 (-64837470614227) box27034_4_gram310 box27034_4_gram319
private theorem box27034_4_gram309_checked : box27034_4_gram309.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram297_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram309_run box27034_4_gram309_left_eq box27034_4_gram309_right_eq box27034_4_gram310_checked box27034_4_gram319_checked

def box27034_4_gram297 : Tree 12 := .split 0 0x0 0 6 (158702531986860) box27034_4_gram298 box27034_4_gram309
private theorem box27034_4_gram297_checked : box27034_4_gram297.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram275_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram297_run box27034_4_gram297_left_eq box27034_4_gram297_right_eq box27034_4_gram298_checked box27034_4_gram309_checked

def box27034_4_gram275 : Tree 12 := .split 0 0x0 0 11 (63135425826827) box27034_4_gram276 box27034_4_gram297
theorem box27034_4_gram275_checked : box27034_4_gram275.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram199_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram275_run box27034_4_gram275_left_eq box27034_4_gram275_right_eq box27034_4_gram276_checked box27034_4_gram297_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
