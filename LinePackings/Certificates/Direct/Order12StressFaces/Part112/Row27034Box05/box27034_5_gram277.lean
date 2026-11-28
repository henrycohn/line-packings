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
private theorem box27034_5_gram277_run : box27034_5_gram201_right.bind (run row27034Orientation.signs 0 0x0) = box27034_5_gram201_right :=
  run_from_zero row27034Orientation.signs 0 box27034_5_gram201_right

private def box27034_5_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram201_right 0 0 0 11 (63801106971717) false).map Grid.toRows)
private def box27034_5_gram277_left : Option (Grid 12) := box27034_5_gram277_leftRows.map Grid.ofRows
private theorem box27034_5_gram277_left_eq : splitChild? row27034Orientation.signs box27034_5_gram201_right 0 0 0 11 (63801106971717) false = box27034_5_gram277_left := by decide +kernel

private def box27034_5_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram201_right 0 0 0 11 (63801106971717) true).map Grid.toRows)
private def box27034_5_gram277_right : Option (Grid 12) := box27034_5_gram277_rightRows.map Grid.ofRows
private theorem box27034_5_gram277_right_eq : splitChild? row27034Orientation.signs box27034_5_gram201_right 0 0 0 11 (63801106971717) true = box27034_5_gram277_right := by decide +kernel

private theorem box27034_5_gram278_run : box27034_5_gram277_left.bind (run row27034Orientation.signs 0 0x0) = box27034_5_gram277_left :=
  run_from_zero row27034Orientation.signs 0 box27034_5_gram277_left

private def box27034_5_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram277_left 0 0 0 6 (159249262494504) false).map Grid.toRows)
private def box27034_5_gram278_left : Option (Grid 12) := box27034_5_gram278_leftRows.map Grid.ofRows
private theorem box27034_5_gram278_left_eq : splitChild? row27034Orientation.signs box27034_5_gram277_left 0 0 0 6 (159249262494504) false = box27034_5_gram278_left := by decide +kernel

private def box27034_5_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram277_left 0 0 0 6 (159249262494504) true).map Grid.toRows)
private def box27034_5_gram278_right : Option (Grid 12) := box27034_5_gram278_rightRows.map Grid.ofRows
private theorem box27034_5_gram278_right_eq : splitChild? row27034Orientation.signs box27034_5_gram277_left 0 0 0 6 (159249262494504) true = box27034_5_gram278_right := by decide +kernel

private def box27034_5_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram278_left.bind (run row27034Orientation.signs 1 0x6140))).map Grid.toRows)
private def box27034_5_gram279_run0 : Option (Grid 12) := box27034_5_gram279_run0Rows.map Grid.ofRows
private theorem box27034_5_gram279_run0_eq : (box27034_5_gram278_left.bind (run row27034Orientation.signs 1 0x6140)) = box27034_5_gram279_run0 := by decide +kernel

private theorem box27034_5_gram279_run : box27034_5_gram278_left.bind (run row27034Orientation.signs 1 0x6140) = box27034_5_gram279_run0 :=
  box27034_5_gram279_run0_eq

private def box27034_5_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram279_run0 0 0 4 6 (-65738790323292) false).map Grid.toRows)
private def box27034_5_gram279_left : Option (Grid 12) := box27034_5_gram279_leftRows.map Grid.ofRows
private theorem box27034_5_gram279_left_eq : splitChild? row27034Orientation.signs box27034_5_gram279_run0 0 0 4 6 (-65738790323292) false = box27034_5_gram279_left := by decide +kernel

private def box27034_5_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram279_run0 0 0 4 6 (-65738790323292) true).map Grid.toRows)
private def box27034_5_gram279_right : Option (Grid 12) := box27034_5_gram279_rightRows.map Grid.ofRows
private theorem box27034_5_gram279_right_eq : splitChild? row27034Orientation.signs box27034_5_gram279_run0 0 0 4 6 (-65738790323292) true = box27034_5_gram279_right := by decide +kernel

private def box27034_5_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram279_left.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_5_gram280_run0 : Option (Grid 12) := box27034_5_gram280_run0Rows.map Grid.ofRows
private theorem box27034_5_gram280_run0_eq : (box27034_5_gram279_left.bind (run row27034Orientation.signs 1 0x4296)) = box27034_5_gram280_run0 := by decide +kernel

private theorem box27034_5_gram280_run : box27034_5_gram279_left.bind (run row27034Orientation.signs 1 0x4296) = box27034_5_gram280_run0 :=
  box27034_5_gram280_run0_eq

private def box27034_5_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram280_run0 0 0 0 11 (40100541703651) false).map Grid.toRows)
private def box27034_5_gram280_left : Option (Grid 12) := box27034_5_gram280_leftRows.map Grid.ofRows
private theorem box27034_5_gram280_left_eq : splitChild? row27034Orientation.signs box27034_5_gram280_run0 0 0 0 11 (40100541703651) false = box27034_5_gram280_left := by decide +kernel

private def box27034_5_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram280_run0 0 0 0 11 (40100541703651) true).map Grid.toRows)
private def box27034_5_gram280_right : Option (Grid 12) := box27034_5_gram280_rightRows.map Grid.ofRows
private theorem box27034_5_gram280_right_eq : splitChild? row27034Orientation.signs box27034_5_gram280_run0 0 0 0 11 (40100541703651) true = box27034_5_gram280_right := by decide +kernel

private def box27034_5_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram280_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_5_gram281_run0 : Option (Grid 12) := box27034_5_gram281_run0Rows.map Grid.ofRows
private theorem box27034_5_gram281_run0_eq : (box27034_5_gram280_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_5_gram281_run0 := by decide +kernel

private theorem box27034_5_gram281_run : box27034_5_gram280_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_5_gram281_run0 :=
  box27034_5_gram281_run0_eq

private def box27034_5_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram281_run0 0 0 0 6 (135871644451701) false).map Grid.toRows)
private def box27034_5_gram281_left : Option (Grid 12) := box27034_5_gram281_leftRows.map Grid.ofRows
private theorem box27034_5_gram281_left_eq : splitChild? row27034Orientation.signs box27034_5_gram281_run0 0 0 0 6 (135871644451701) false = box27034_5_gram281_left := by decide +kernel

private def box27034_5_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram281_run0 0 0 0 6 (135871644451701) true).map Grid.toRows)
private def box27034_5_gram281_right : Option (Grid 12) := box27034_5_gram281_rightRows.map Grid.ofRows
private theorem box27034_5_gram281_right_eq : splitChild? row27034Orientation.signs box27034_5_gram281_run0 0 0 0 6 (135871644451701) true = box27034_5_gram281_right := by decide +kernel

private def box27034_5_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram281_left.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260))).map Grid.toRows)
private def box27034_5_gram282_run0 : Option (Grid 12) := box27034_5_gram282_run0Rows.map Grid.ofRows
private theorem box27034_5_gram282_run0_eq : (box27034_5_gram281_left.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260)) = box27034_5_gram282_run0 := by decide +kernel

private theorem box27034_5_gram282_run : box27034_5_gram281_left.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260) = box27034_5_gram282_run0 :=
  box27034_5_gram282_run0_eq

def box27034_5_gram282 : Tree 12 := .close 6 0x64204296926442b0b460b260
private theorem box27034_5_gram282_checked : box27034_5_gram282.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram281_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram282_run (by decide +kernel)

private def box27034_5_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram281_right.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260))).map Grid.toRows)
private def box27034_5_gram283_run0 : Option (Grid 12) := box27034_5_gram283_run0Rows.map Grid.ofRows
private theorem box27034_5_gram283_run0_eq : (box27034_5_gram281_right.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260)) = box27034_5_gram283_run0 := by decide +kernel

private theorem box27034_5_gram283_run : box27034_5_gram281_right.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260) = box27034_5_gram283_run0 :=
  box27034_5_gram283_run0_eq

def box27034_5_gram283 : Tree 12 := .close 6 0x64204296926442b0b460b260
private theorem box27034_5_gram283_checked : box27034_5_gram283.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram281_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram283_run (by decide +kernel)

def box27034_5_gram281 : Tree 12 := .split 1 0xb410 0 6 (135871644451701) box27034_5_gram282 box27034_5_gram283
private theorem box27034_5_gram281_checked : box27034_5_gram281.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram280_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram281_run box27034_5_gram281_left_eq box27034_5_gram281_right_eq box27034_5_gram282_checked box27034_5_gram283_checked

private def box27034_5_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram280_right.bind (run row27034Orientation.signs 6 0x421021b0b260b430b130b410))).map Grid.toRows)
private def box27034_5_gram284_run0 : Option (Grid 12) := box27034_5_gram284_run0Rows.map Grid.ofRows
private theorem box27034_5_gram284_run0_eq : (box27034_5_gram280_right.bind (run row27034Orientation.signs 6 0x421021b0b260b430b130b410)) = box27034_5_gram284_run0 := by decide +kernel

private theorem box27034_5_gram284_run : box27034_5_gram280_right.bind (run row27034Orientation.signs 6 0x421021b0b260b430b130b410) = box27034_5_gram284_run0 :=
  box27034_5_gram284_run0_eq

private def box27034_5_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram284_run0 0 0 0 6 (135871644451701) false).map Grid.toRows)
private def box27034_5_gram284_left : Option (Grid 12) := box27034_5_gram284_leftRows.map Grid.ofRows
private theorem box27034_5_gram284_left_eq : splitChild? row27034Orientation.signs box27034_5_gram284_run0 0 0 0 6 (135871644451701) false = box27034_5_gram284_left := by decide +kernel

private def box27034_5_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram284_run0 0 0 0 6 (135871644451701) true).map Grid.toRows)
private def box27034_5_gram284_right : Option (Grid 12) := box27034_5_gram284_rightRows.map Grid.ofRows
private theorem box27034_5_gram284_right_eq : splitChild? row27034Orientation.signs box27034_5_gram284_run0 0 0 0 6 (135871644451701) true = box27034_5_gram284_right := by decide +kernel

private def box27034_5_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram284_left.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260))).map Grid.toRows)
private def box27034_5_gram285_run0 : Option (Grid 12) := box27034_5_gram285_run0Rows.map Grid.ofRows
private theorem box27034_5_gram285_run0_eq : (box27034_5_gram284_left.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260)) = box27034_5_gram285_run0 := by decide +kernel

private theorem box27034_5_gram285_run : box27034_5_gram284_left.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260) = box27034_5_gram285_run0 :=
  box27034_5_gram285_run0_eq

def box27034_5_gram285 : Tree 12 := .close 5 0x4296926442b0b460b260
private theorem box27034_5_gram285_checked : box27034_5_gram285.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram284_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram285_run (by decide +kernel)

private def box27034_5_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram284_right.bind (run row27034Orientation.signs 6 0x642042969264426042b0b260))).map Grid.toRows)
private def box27034_5_gram286_run0 : Option (Grid 12) := box27034_5_gram286_run0Rows.map Grid.ofRows
private theorem box27034_5_gram286_run0_eq : (box27034_5_gram284_right.bind (run row27034Orientation.signs 6 0x642042969264426042b0b260)) = box27034_5_gram286_run0 := by decide +kernel

private theorem box27034_5_gram286_run : box27034_5_gram284_right.bind (run row27034Orientation.signs 6 0x642042969264426042b0b260) = box27034_5_gram286_run0 :=
  box27034_5_gram286_run0_eq

def box27034_5_gram286 : Tree 12 := .close 6 0x642042969264426042b0b260
private theorem box27034_5_gram286_checked : box27034_5_gram286.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram284_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram286_run (by decide +kernel)

def box27034_5_gram284 : Tree 12 := .split 6 0x421021b0b260b430b130b410 0 6 (135871644451701) box27034_5_gram285 box27034_5_gram286
private theorem box27034_5_gram284_checked : box27034_5_gram284.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram280_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram284_run box27034_5_gram284_left_eq box27034_5_gram284_right_eq box27034_5_gram285_checked box27034_5_gram286_checked

def box27034_5_gram280 : Tree 12 := .split 1 0x4296 0 11 (40100541703651) box27034_5_gram281 box27034_5_gram284
private theorem box27034_5_gram280_checked : box27034_5_gram280.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram279_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram280_run box27034_5_gram280_left_eq box27034_5_gram280_right_eq box27034_5_gram281_checked box27034_5_gram284_checked

private def box27034_5_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram279_right.bind (run row27034Orientation.signs 2 0x42966340))).map Grid.toRows)
private def box27034_5_gram287_run0 : Option (Grid 12) := box27034_5_gram287_run0Rows.map Grid.ofRows
private theorem box27034_5_gram287_run0_eq : (box27034_5_gram279_right.bind (run row27034Orientation.signs 2 0x42966340)) = box27034_5_gram287_run0 := by decide +kernel

private theorem box27034_5_gram287_run : box27034_5_gram279_right.bind (run row27034Orientation.signs 2 0x42966340) = box27034_5_gram287_run0 :=
  box27034_5_gram287_run0_eq

private def box27034_5_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram287_run0 0 0 0 11 (40100541703651) false).map Grid.toRows)
private def box27034_5_gram287_left : Option (Grid 12) := box27034_5_gram287_leftRows.map Grid.ofRows
private theorem box27034_5_gram287_left_eq : splitChild? row27034Orientation.signs box27034_5_gram287_run0 0 0 0 11 (40100541703651) false = box27034_5_gram287_left := by decide +kernel

private def box27034_5_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram287_run0 0 0 0 11 (40100541703651) true).map Grid.toRows)
private def box27034_5_gram287_right : Option (Grid 12) := box27034_5_gram287_rightRows.map Grid.ofRows
private theorem box27034_5_gram287_right_eq : splitChild? row27034Orientation.signs box27034_5_gram287_run0 0 0 0 11 (40100541703651) true = box27034_5_gram287_right := by decide +kernel

private def box27034_5_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram287_left.bind (run row27034Orientation.signs 5 0x50b1b430b130b410b310))).map Grid.toRows)
private def box27034_5_gram288_run0 : Option (Grid 12) := box27034_5_gram288_run0Rows.map Grid.ofRows
private theorem box27034_5_gram288_run0_eq : (box27034_5_gram287_left.bind (run row27034Orientation.signs 5 0x50b1b430b130b410b310)) = box27034_5_gram288_run0 := by decide +kernel

private theorem box27034_5_gram288_run : box27034_5_gram287_left.bind (run row27034Orientation.signs 5 0x50b1b430b130b410b310) = box27034_5_gram288_run0 :=
  box27034_5_gram288_run0_eq

private def box27034_5_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram288_run0 0 0 0 6 (135871644451701) false).map Grid.toRows)
private def box27034_5_gram288_left : Option (Grid 12) := box27034_5_gram288_leftRows.map Grid.ofRows
private theorem box27034_5_gram288_left_eq : splitChild? row27034Orientation.signs box27034_5_gram288_run0 0 0 0 6 (135871644451701) false = box27034_5_gram288_left := by decide +kernel

private def box27034_5_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram288_run0 0 0 0 6 (135871644451701) true).map Grid.toRows)
private def box27034_5_gram288_right : Option (Grid 12) := box27034_5_gram288_rightRows.map Grid.ofRows
private theorem box27034_5_gram288_right_eq : splitChild? row27034Orientation.signs box27034_5_gram288_run0 0 0 0 6 (135871644451701) true = box27034_5_gram288_right := by decide +kernel

private def box27034_5_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram288_left.bind (run row27034Orientation.signs 4 0xb051b14050b4b460))).map Grid.toRows)
private def box27034_5_gram289_run0 : Option (Grid 12) := box27034_5_gram289_run0Rows.map Grid.ofRows
private theorem box27034_5_gram289_run0_eq : (box27034_5_gram288_left.bind (run row27034Orientation.signs 4 0xb051b14050b4b460)) = box27034_5_gram289_run0 := by decide +kernel

private theorem box27034_5_gram289_run : box27034_5_gram288_left.bind (run row27034Orientation.signs 4 0xb051b14050b4b460) = box27034_5_gram289_run0 :=
  box27034_5_gram289_run0_eq

def box27034_5_gram289 : Tree 12 := .close 4 0xb051b14050b4b460
private theorem box27034_5_gram289_checked : box27034_5_gram289.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram288_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram289_run (by decide +kernel)

private def box27034_5_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram288_right.bind (run row27034Orientation.signs 14 0x40b5504154b0b46064204296b463546363406420631042b0b2606120))).map Grid.toRows)
private def box27034_5_gram290_run0 : Option (Grid 12) := box27034_5_gram290_run0Rows.map Grid.ofRows
private theorem box27034_5_gram290_run0_eq : (box27034_5_gram288_right.bind (run row27034Orientation.signs 14 0x40b5504154b0b46064204296b463546363406420631042b0b2606120)) = box27034_5_gram290_run0 := by decide +kernel

private theorem box27034_5_gram290_run : box27034_5_gram288_right.bind (run row27034Orientation.signs 14 0x40b5504154b0b46064204296b463546363406420631042b0b2606120) = box27034_5_gram290_run0 :=
  box27034_5_gram290_run0_eq

def box27034_5_gram290 : Tree 12 := .close 14 0x40b5504154b0b46064204296b463546363406420631042b0b2606120
private theorem box27034_5_gram290_checked : box27034_5_gram290.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram288_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram290_run (by decide +kernel)

def box27034_5_gram288 : Tree 12 := .split 5 0x50b1b430b130b410b310 0 6 (135871644451701) box27034_5_gram289 box27034_5_gram290
private theorem box27034_5_gram288_checked : box27034_5_gram288.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram287_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram288_run box27034_5_gram288_left_eq box27034_5_gram288_right_eq box27034_5_gram289_checked box27034_5_gram290_checked

private def box27034_5_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram287_right.bind (run row27034Orientation.signs 32 0xb45154b0b460b140642042969264506164b042b0b4606140b46354636143634063106143631061436310614363106143631061436320321021b0b260b430b130b310))).map Grid.toRows)
private def box27034_5_gram291_run0 : Option (Grid 12) := box27034_5_gram291_run0Rows.map Grid.ofRows
private theorem box27034_5_gram291_run0_eq : (box27034_5_gram287_right.bind (run row27034Orientation.signs 32 0xb45154b0b460b140642042969264506164b042b0b4606140b46354636143634063106143631061436310614363106143631061436320321021b0b260b430b130b310)) = box27034_5_gram291_run0 := by decide +kernel

private def box27034_5_gram291_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram291_run0.bind (run row27034Orientation.signs 1 0xb451))).map Grid.toRows)
private def box27034_5_gram291_run32 : Option (Grid 12) := box27034_5_gram291_run32Rows.map Grid.ofRows
private theorem box27034_5_gram291_run32_eq : (box27034_5_gram291_run0.bind (run row27034Orientation.signs 1 0xb451)) = box27034_5_gram291_run32 := by decide +kernel

private theorem box27034_5_gram291_run : box27034_5_gram287_right.bind (run row27034Orientation.signs 33 0xb45154b0b460b140642042969264506164b042b0b4606140b46354636143634063106143631061436310614363106143631061436320321021b0b260b430b130b310) = box27034_5_gram291_run32 :=
  run_from_eq row27034Orientation.signs 32 1 0xb45154b0b460b140642042969264506164b042b0b4606140b46354636143634063106143631061436310614363106143631061436320321021b0b260b430b130b310 box27034_5_gram291_run0_eq (box27034_5_gram291_run32_eq)

def box27034_5_gram291 : Tree 12 := .close 33 0xb45154b0b460b140642042969264506164b042b0b4606140b46354636143634063106143631061436310614363106143631061436320321021b0b260b430b130b310
private theorem box27034_5_gram291_checked : box27034_5_gram291.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram287_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram291_run (by decide +kernel)

def box27034_5_gram287 : Tree 12 := .split 2 0x42966340 0 11 (40100541703651) box27034_5_gram288 box27034_5_gram291
private theorem box27034_5_gram287_checked : box27034_5_gram287.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram279_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram287_run box27034_5_gram287_left_eq box27034_5_gram287_right_eq box27034_5_gram288_checked box27034_5_gram291_checked

def box27034_5_gram279 : Tree 12 := .split 1 0x6140 4 6 (-65738790323292) box27034_5_gram280 box27034_5_gram287
private theorem box27034_5_gram279_checked : box27034_5_gram279.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram278_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram279_run box27034_5_gram279_left_eq box27034_5_gram279_right_eq box27034_5_gram280_checked box27034_5_gram287_checked

private def box27034_5_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram278_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_5_gram292_run0 : Option (Grid 12) := box27034_5_gram292_run0Rows.map Grid.ofRows
private theorem box27034_5_gram292_run0_eq : (box27034_5_gram278_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_5_gram292_run0 := by decide +kernel

private theorem box27034_5_gram292_run : box27034_5_gram278_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_5_gram292_run0 :=
  box27034_5_gram292_run0_eq

private def box27034_5_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram292_run0 0 0 4 6 (-65738790323292) false).map Grid.toRows)
private def box27034_5_gram292_left : Option (Grid 12) := box27034_5_gram292_leftRows.map Grid.ofRows
private theorem box27034_5_gram292_left_eq : splitChild? row27034Orientation.signs box27034_5_gram292_run0 0 0 4 6 (-65738790323292) false = box27034_5_gram292_left := by decide +kernel

private def box27034_5_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram292_run0 0 0 4 6 (-65738790323292) true).map Grid.toRows)
private def box27034_5_gram292_right : Option (Grid 12) := box27034_5_gram292_rightRows.map Grid.ofRows
private theorem box27034_5_gram292_right_eq : splitChild? row27034Orientation.signs box27034_5_gram292_run0 0 0 4 6 (-65738790323292) true = box27034_5_gram292_right := by decide +kernel

private def box27034_5_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram292_left.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_5_gram293_run0 : Option (Grid 12) := box27034_5_gram293_run0Rows.map Grid.ofRows
private theorem box27034_5_gram293_run0_eq : (box27034_5_gram292_left.bind (run row27034Orientation.signs 1 0x4296)) = box27034_5_gram293_run0 := by decide +kernel

private theorem box27034_5_gram293_run : box27034_5_gram292_left.bind (run row27034Orientation.signs 1 0x4296) = box27034_5_gram293_run0 :=
  box27034_5_gram293_run0_eq

private def box27034_5_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram293_run0 0 0 0 6 (182626880537307) false).map Grid.toRows)
private def box27034_5_gram293_left : Option (Grid 12) := box27034_5_gram293_leftRows.map Grid.ofRows
private theorem box27034_5_gram293_left_eq : splitChild? row27034Orientation.signs box27034_5_gram293_run0 0 0 0 6 (182626880537307) false = box27034_5_gram293_left := by decide +kernel

private def box27034_5_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram293_run0 0 0 0 6 (182626880537307) true).map Grid.toRows)
private def box27034_5_gram293_right : Option (Grid 12) := box27034_5_gram293_rightRows.map Grid.ofRows
private theorem box27034_5_gram293_right_eq : splitChild? row27034Orientation.signs box27034_5_gram293_run0 0 0 0 6 (182626880537307) true = box27034_5_gram293_right := by decide +kernel

private def box27034_5_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram293_left.bind (run row27034Orientation.signs 5 0x42b0b260421021606140))).map Grid.toRows)
private def box27034_5_gram294_run0 : Option (Grid 12) := box27034_5_gram294_run0Rows.map Grid.ofRows
private theorem box27034_5_gram294_run0_eq : (box27034_5_gram293_left.bind (run row27034Orientation.signs 5 0x42b0b260421021606140)) = box27034_5_gram294_run0 := by decide +kernel

private theorem box27034_5_gram294_run : box27034_5_gram293_left.bind (run row27034Orientation.signs 5 0x42b0b260421021606140) = box27034_5_gram294_run0 :=
  box27034_5_gram294_run0_eq

private def box27034_5_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram294_run0 0 0 4 6 (-89116408366095) false).map Grid.toRows)
private def box27034_5_gram294_left : Option (Grid 12) := box27034_5_gram294_leftRows.map Grid.ofRows
private theorem box27034_5_gram294_left_eq : splitChild? row27034Orientation.signs box27034_5_gram294_run0 0 0 4 6 (-89116408366095) false = box27034_5_gram294_left := by decide +kernel

private def box27034_5_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram294_run0 0 0 4 6 (-89116408366095) true).map Grid.toRows)
private def box27034_5_gram294_right : Option (Grid 12) := box27034_5_gram294_rightRows.map Grid.ofRows
private theorem box27034_5_gram294_right_eq : splitChild? row27034Orientation.signs box27034_5_gram294_run0 0 0 4 6 (-89116408366095) true = box27034_5_gram294_right := by decide +kernel

private def box27034_5_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram294_left.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_5_gram295_run0 : Option (Grid 12) := box27034_5_gram295_run0Rows.map Grid.ofRows
private theorem box27034_5_gram295_run0_eq : (box27034_5_gram294_left.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_5_gram295_run0 := by decide +kernel

private theorem box27034_5_gram295_run : box27034_5_gram294_left.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_5_gram295_run0 :=
  box27034_5_gram295_run0_eq

def box27034_5_gram295 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_5_gram295_checked : box27034_5_gram295.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram294_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram295_run (by decide +kernel)

private def box27034_5_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram294_right.bind (run row27034Orientation.signs 3 0x429692644260))).map Grid.toRows)
private def box27034_5_gram296_run0 : Option (Grid 12) := box27034_5_gram296_run0Rows.map Grid.ofRows
private theorem box27034_5_gram296_run0_eq : (box27034_5_gram294_right.bind (run row27034Orientation.signs 3 0x429692644260)) = box27034_5_gram296_run0 := by decide +kernel

private theorem box27034_5_gram296_run : box27034_5_gram294_right.bind (run row27034Orientation.signs 3 0x429692644260) = box27034_5_gram296_run0 :=
  box27034_5_gram296_run0_eq

def box27034_5_gram296 : Tree 12 := .close 3 0x429692644260
private theorem box27034_5_gram296_checked : box27034_5_gram296.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram294_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram296_run (by decide +kernel)

def box27034_5_gram294 : Tree 12 := .split 5 0x42b0b260421021606140 4 6 (-89116408366095) box27034_5_gram295 box27034_5_gram296
private theorem box27034_5_gram294_checked : box27034_5_gram294.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram293_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram294_run box27034_5_gram294_left_eq box27034_5_gram294_right_eq box27034_5_gram295_checked box27034_5_gram296_checked

private def box27034_5_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram293_right.bind (run row27034Orientation.signs 23 0x429692b3b96342b0b460b410b31063103210936460b2b162b062b260216063406140631060b2b062b26061406120))).map Grid.toRows)
private def box27034_5_gram297_run0 : Option (Grid 12) := box27034_5_gram297_run0Rows.map Grid.ofRows
private theorem box27034_5_gram297_run0_eq : (box27034_5_gram293_right.bind (run row27034Orientation.signs 23 0x429692b3b96342b0b460b410b31063103210936460b2b162b062b260216063406140631060b2b062b26061406120)) = box27034_5_gram297_run0 := by decide +kernel

private theorem box27034_5_gram297_run : box27034_5_gram293_right.bind (run row27034Orientation.signs 23 0x429692b3b96342b0b460b410b31063103210936460b2b162b062b260216063406140631060b2b062b26061406120) = box27034_5_gram297_run0 :=
  box27034_5_gram297_run0_eq

def box27034_5_gram297 : Tree 12 := .close 23 0x429692b3b96342b0b460b410b31063103210936460b2b162b062b260216063406140631060b2b062b26061406120
private theorem box27034_5_gram297_checked : box27034_5_gram297.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram293_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram297_run (by decide +kernel)

def box27034_5_gram293 : Tree 12 := .split 1 0x4296 0 6 (182626880537307) box27034_5_gram294 box27034_5_gram297
private theorem box27034_5_gram293_checked : box27034_5_gram293.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram292_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram293_run box27034_5_gram293_left_eq box27034_5_gram293_right_eq box27034_5_gram294_checked box27034_5_gram297_checked

private def box27034_5_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram292_right.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_5_gram298_run0 : Option (Grid 12) := box27034_5_gram298_run0Rows.map Grid.ofRows
private theorem box27034_5_gram298_run0_eq : (box27034_5_gram292_right.bind (run row27034Orientation.signs 1 0x4296)) = box27034_5_gram298_run0 := by decide +kernel

private theorem box27034_5_gram298_run : box27034_5_gram292_right.bind (run row27034Orientation.signs 1 0x4296) = box27034_5_gram298_run0 :=
  box27034_5_gram298_run0_eq

private def box27034_5_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram298_run0 0 0 0 6 (182626880537307) false).map Grid.toRows)
private def box27034_5_gram298_left : Option (Grid 12) := box27034_5_gram298_leftRows.map Grid.ofRows
private theorem box27034_5_gram298_left_eq : splitChild? row27034Orientation.signs box27034_5_gram298_run0 0 0 0 6 (182626880537307) false = box27034_5_gram298_left := by decide +kernel

private def box27034_5_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram298_run0 0 0 0 6 (182626880537307) true).map Grid.toRows)
private def box27034_5_gram298_right : Option (Grid 12) := box27034_5_gram298_rightRows.map Grid.ofRows
private theorem box27034_5_gram298_right_eq : splitChild? row27034Orientation.signs box27034_5_gram298_run0 0 0 0 6 (182626880537307) true = box27034_5_gram298_right := by decide +kernel

private def box27034_5_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram298_left.bind (run row27034Orientation.signs 10 0x6420429664204260421021606143634061406310))).map Grid.toRows)
private def box27034_5_gram299_run0 : Option (Grid 12) := box27034_5_gram299_run0Rows.map Grid.ofRows
private theorem box27034_5_gram299_run0_eq : (box27034_5_gram298_left.bind (run row27034Orientation.signs 10 0x6420429664204260421021606143634061406310)) = box27034_5_gram299_run0 := by decide +kernel

private theorem box27034_5_gram299_run : box27034_5_gram298_left.bind (run row27034Orientation.signs 10 0x6420429664204260421021606143634061406310) = box27034_5_gram299_run0 :=
  box27034_5_gram299_run0_eq

def box27034_5_gram299 : Tree 12 := .close 10 0x6420429664204260421021606143634061406310
private theorem box27034_5_gram299_checked : box27034_5_gram299.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram298_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram299_run (by decide +kernel)

private def box27034_5_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram298_right.bind (run row27034Orientation.signs 10 0x642060b2b2604260421060b2b260216061406120))).map Grid.toRows)
private def box27034_5_gram300_run0 : Option (Grid 12) := box27034_5_gram300_run0Rows.map Grid.ofRows
private theorem box27034_5_gram300_run0_eq : (box27034_5_gram298_right.bind (run row27034Orientation.signs 10 0x642060b2b2604260421060b2b260216061406120)) = box27034_5_gram300_run0 := by decide +kernel

private theorem box27034_5_gram300_run : box27034_5_gram298_right.bind (run row27034Orientation.signs 10 0x642060b2b2604260421060b2b260216061406120) = box27034_5_gram300_run0 :=
  box27034_5_gram300_run0_eq

def box27034_5_gram300 : Tree 12 := .close 10 0x642060b2b2604260421060b2b260216061406120
private theorem box27034_5_gram300_checked : box27034_5_gram300.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram298_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram300_run (by decide +kernel)

def box27034_5_gram298 : Tree 12 := .split 1 0x4296 0 6 (182626880537307) box27034_5_gram299 box27034_5_gram300
private theorem box27034_5_gram298_checked : box27034_5_gram298.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram292_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram298_run box27034_5_gram298_left_eq box27034_5_gram298_right_eq box27034_5_gram299_checked box27034_5_gram300_checked

def box27034_5_gram292 : Tree 12 := .split 1 0x6120 4 6 (-65738790323292) box27034_5_gram293 box27034_5_gram298
private theorem box27034_5_gram292_checked : box27034_5_gram292.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram278_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram292_run box27034_5_gram292_left_eq box27034_5_gram292_right_eq box27034_5_gram293_checked box27034_5_gram298_checked

def box27034_5_gram278 : Tree 12 := .split 0 0x0 0 6 (159249262494504) box27034_5_gram279 box27034_5_gram292
private theorem box27034_5_gram278_checked : box27034_5_gram278.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram277_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram278_run box27034_5_gram278_left_eq box27034_5_gram278_right_eq box27034_5_gram279_checked box27034_5_gram292_checked

private theorem box27034_5_gram301_run : box27034_5_gram277_right.bind (run row27034Orientation.signs 0 0x0) = box27034_5_gram277_right :=
  run_from_zero row27034Orientation.signs 0 box27034_5_gram277_right

private def box27034_5_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram277_right 0 0 0 6 (159249262494504) false).map Grid.toRows)
private def box27034_5_gram301_left : Option (Grid 12) := box27034_5_gram301_leftRows.map Grid.ofRows
private theorem box27034_5_gram301_left_eq : splitChild? row27034Orientation.signs box27034_5_gram277_right 0 0 0 6 (159249262494504) false = box27034_5_gram301_left := by decide +kernel

private def box27034_5_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram277_right 0 0 0 6 (159249262494504) true).map Grid.toRows)
private def box27034_5_gram301_right : Option (Grid 12) := box27034_5_gram301_rightRows.map Grid.ofRows
private theorem box27034_5_gram301_right_eq : splitChild? row27034Orientation.signs box27034_5_gram277_right 0 0 0 6 (159249262494504) true = box27034_5_gram301_right := by decide +kernel

private theorem box27034_5_gram302_run : box27034_5_gram301_left.bind (run row27034Orientation.signs 0 0x0) = box27034_5_gram301_left :=
  run_from_zero row27034Orientation.signs 0 box27034_5_gram301_left

private def box27034_5_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram301_left 0 0 4 6 (-65738790323292) false).map Grid.toRows)
private def box27034_5_gram302_left : Option (Grid 12) := box27034_5_gram302_leftRows.map Grid.ofRows
private theorem box27034_5_gram302_left_eq : splitChild? row27034Orientation.signs box27034_5_gram301_left 0 0 4 6 (-65738790323292) false = box27034_5_gram302_left := by decide +kernel

private def box27034_5_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram301_left 0 0 4 6 (-65738790323292) true).map Grid.toRows)
private def box27034_5_gram302_right : Option (Grid 12) := box27034_5_gram302_rightRows.map Grid.ofRows
private theorem box27034_5_gram302_right_eq : splitChild? row27034Orientation.signs box27034_5_gram301_left 0 0 4 6 (-65738790323292) true = box27034_5_gram302_right := by decide +kernel

private def box27034_5_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram302_left.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_5_gram303_run0 : Option (Grid 12) := box27034_5_gram303_run0Rows.map Grid.ofRows
private theorem box27034_5_gram303_run0_eq : (box27034_5_gram302_left.bind (run row27034Orientation.signs 1 0x4296)) = box27034_5_gram303_run0 := by decide +kernel

private theorem box27034_5_gram303_run : box27034_5_gram302_left.bind (run row27034Orientation.signs 1 0x4296) = box27034_5_gram303_run0 :=
  box27034_5_gram303_run0_eq

private def box27034_5_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram303_run0 0 0 0 11 (87501672239782) false).map Grid.toRows)
private def box27034_5_gram303_left : Option (Grid 12) := box27034_5_gram303_leftRows.map Grid.ofRows
private theorem box27034_5_gram303_left_eq : splitChild? row27034Orientation.signs box27034_5_gram303_run0 0 0 0 11 (87501672239782) false = box27034_5_gram303_left := by decide +kernel

private def box27034_5_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram303_run0 0 0 0 11 (87501672239782) true).map Grid.toRows)
private def box27034_5_gram303_right : Option (Grid 12) := box27034_5_gram303_rightRows.map Grid.ofRows
private theorem box27034_5_gram303_right_eq : splitChild? row27034Orientation.signs box27034_5_gram303_run0 0 0 0 11 (87501672239782) true = box27034_5_gram303_right := by decide +kernel

private def box27034_5_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram303_left.bind (run row27034Orientation.signs 6 0x42b0421021b0b260b130b410))).map Grid.toRows)
private def box27034_5_gram304_run0 : Option (Grid 12) := box27034_5_gram304_run0Rows.map Grid.ofRows
private theorem box27034_5_gram304_run0_eq : (box27034_5_gram303_left.bind (run row27034Orientation.signs 6 0x42b0421021b0b260b130b410)) = box27034_5_gram304_run0 := by decide +kernel

private theorem box27034_5_gram304_run : box27034_5_gram303_left.bind (run row27034Orientation.signs 6 0x42b0421021b0b260b130b410) = box27034_5_gram304_run0 :=
  box27034_5_gram304_run0_eq

private def box27034_5_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram304_run0 0 0 0 6 (135871644451701) false).map Grid.toRows)
private def box27034_5_gram304_left : Option (Grid 12) := box27034_5_gram304_leftRows.map Grid.ofRows
private theorem box27034_5_gram304_left_eq : splitChild? row27034Orientation.signs box27034_5_gram304_run0 0 0 0 6 (135871644451701) false = box27034_5_gram304_left := by decide +kernel

private def box27034_5_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram304_run0 0 0 0 6 (135871644451701) true).map Grid.toRows)
private def box27034_5_gram304_right : Option (Grid 12) := box27034_5_gram304_rightRows.map Grid.ofRows
private theorem box27034_5_gram304_right_eq : splitChild? row27034Orientation.signs box27034_5_gram304_run0 0 0 0 6 (135871644451701) true = box27034_5_gram304_right := by decide +kernel

private def box27034_5_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram304_left.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_5_gram305_run0 : Option (Grid 12) := box27034_5_gram305_run0Rows.map Grid.ofRows
private theorem box27034_5_gram305_run0_eq : (box27034_5_gram304_left.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_5_gram305_run0 := by decide +kernel

private theorem box27034_5_gram305_run : box27034_5_gram304_left.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_5_gram305_run0 :=
  box27034_5_gram305_run0_eq

def box27034_5_gram305 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_5_gram305_checked : box27034_5_gram305.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram304_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram305_run (by decide +kernel)

private def box27034_5_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram304_right.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_5_gram306_run0 : Option (Grid 12) := box27034_5_gram306_run0Rows.map Grid.ofRows
private theorem box27034_5_gram306_run0_eq : (box27034_5_gram304_right.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_5_gram306_run0 := by decide +kernel

private theorem box27034_5_gram306_run : box27034_5_gram304_right.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_5_gram306_run0 :=
  box27034_5_gram306_run0_eq

def box27034_5_gram306 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_5_gram306_checked : box27034_5_gram306.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram304_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram306_run (by decide +kernel)

def box27034_5_gram304 : Tree 12 := .split 6 0x42b0421021b0b260b130b410 0 6 (135871644451701) box27034_5_gram305 box27034_5_gram306
private theorem box27034_5_gram304_checked : box27034_5_gram304.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram303_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram304_run box27034_5_gram304_left_eq box27034_5_gram304_right_eq box27034_5_gram305_checked box27034_5_gram306_checked

private def box27034_5_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram303_right.bind (run row27034Orientation.signs 7 0x4231421061b021b0b260b430b310))).map Grid.toRows)
private def box27034_5_gram307_run0 : Option (Grid 12) := box27034_5_gram307_run0Rows.map Grid.ofRows
private theorem box27034_5_gram307_run0_eq : (box27034_5_gram303_right.bind (run row27034Orientation.signs 7 0x4231421061b021b0b260b430b310)) = box27034_5_gram307_run0 := by decide +kernel

private theorem box27034_5_gram307_run : box27034_5_gram303_right.bind (run row27034Orientation.signs 7 0x4231421061b021b0b260b430b310) = box27034_5_gram307_run0 :=
  box27034_5_gram307_run0_eq

private def box27034_5_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram307_run0 0 0 0 6 (135871644451701) false).map Grid.toRows)
private def box27034_5_gram307_left : Option (Grid 12) := box27034_5_gram307_leftRows.map Grid.ofRows
private theorem box27034_5_gram307_left_eq : splitChild? row27034Orientation.signs box27034_5_gram307_run0 0 0 0 6 (135871644451701) false = box27034_5_gram307_left := by decide +kernel

private def box27034_5_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram307_run0 0 0 0 6 (135871644451701) true).map Grid.toRows)
private def box27034_5_gram307_right : Option (Grid 12) := box27034_5_gram307_rightRows.map Grid.ofRows
private theorem box27034_5_gram307_right_eq : splitChild? row27034Orientation.signs box27034_5_gram307_run0 0 0 0 6 (135871644451701) true = box27034_5_gram307_right := by decide +kernel

private def box27034_5_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram307_left.bind (run row27034Orientation.signs 4 0xb064b46363406310))).map Grid.toRows)
private def box27034_5_gram308_run0 : Option (Grid 12) := box27034_5_gram308_run0Rows.map Grid.ofRows
private theorem box27034_5_gram308_run0_eq : (box27034_5_gram307_left.bind (run row27034Orientation.signs 4 0xb064b46363406310)) = box27034_5_gram308_run0 := by decide +kernel

private theorem box27034_5_gram308_run : box27034_5_gram307_left.bind (run row27034Orientation.signs 4 0xb064b46363406310) = box27034_5_gram308_run0 :=
  box27034_5_gram308_run0_eq

def box27034_5_gram308 : Tree 12 := .close 4 0xb064b46363406310
private theorem box27034_5_gram308_checked : box27034_5_gram308.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram307_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram308_run (by decide +kernel)

private def box27034_5_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram307_right.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_5_gram309_run0 : Option (Grid 12) := box27034_5_gram309_run0Rows.map Grid.ofRows
private theorem box27034_5_gram309_run0_eq : (box27034_5_gram307_right.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_5_gram309_run0 := by decide +kernel

private theorem box27034_5_gram309_run : box27034_5_gram307_right.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_5_gram309_run0 :=
  box27034_5_gram309_run0_eq

def box27034_5_gram309 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_5_gram309_checked : box27034_5_gram309.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram307_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram309_run (by decide +kernel)

def box27034_5_gram307 : Tree 12 := .split 7 0x4231421061b021b0b260b430b310 0 6 (135871644451701) box27034_5_gram308 box27034_5_gram309
private theorem box27034_5_gram307_checked : box27034_5_gram307.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram303_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram307_run box27034_5_gram307_left_eq box27034_5_gram307_right_eq box27034_5_gram308_checked box27034_5_gram309_checked

def box27034_5_gram303 : Tree 12 := .split 1 0x4296 0 11 (87501672239782) box27034_5_gram304 box27034_5_gram307
private theorem box27034_5_gram303_checked : box27034_5_gram303.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram302_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram303_run box27034_5_gram303_left_eq box27034_5_gram303_right_eq box27034_5_gram304_checked box27034_5_gram307_checked

private def box27034_5_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram302_right.bind (run row27034Orientation.signs 1 0x6340))).map Grid.toRows)
private def box27034_5_gram310_run0 : Option (Grid 12) := box27034_5_gram310_run0Rows.map Grid.ofRows
private theorem box27034_5_gram310_run0_eq : (box27034_5_gram302_right.bind (run row27034Orientation.signs 1 0x6340)) = box27034_5_gram310_run0 := by decide +kernel

private theorem box27034_5_gram310_run : box27034_5_gram302_right.bind (run row27034Orientation.signs 1 0x6340) = box27034_5_gram310_run0 :=
  box27034_5_gram310_run0_eq

private def box27034_5_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram310_run0 0 0 0 11 (87501672239782) false).map Grid.toRows)
private def box27034_5_gram310_left : Option (Grid 12) := box27034_5_gram310_leftRows.map Grid.ofRows
private theorem box27034_5_gram310_left_eq : splitChild? row27034Orientation.signs box27034_5_gram310_run0 0 0 0 11 (87501672239782) false = box27034_5_gram310_left := by decide +kernel

private def box27034_5_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram310_run0 0 0 0 11 (87501672239782) true).map Grid.toRows)
private def box27034_5_gram310_right : Option (Grid 12) := box27034_5_gram310_rightRows.map Grid.ofRows
private theorem box27034_5_gram310_right_eq : splitChild? row27034Orientation.signs box27034_5_gram310_run0 0 0 0 11 (87501672239782) true = box27034_5_gram310_right := by decide +kernel

private def box27034_5_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram310_left.bind (run row27034Orientation.signs 13 0xb064b4636340631061436320321061b021b0b260b430b130b310))).map Grid.toRows)
private def box27034_5_gram311_run0 : Option (Grid 12) := box27034_5_gram311_run0Rows.map Grid.ofRows
private theorem box27034_5_gram311_run0_eq : (box27034_5_gram310_left.bind (run row27034Orientation.signs 13 0xb064b4636340631061436320321061b021b0b260b430b130b310)) = box27034_5_gram311_run0 := by decide +kernel

private theorem box27034_5_gram311_run : box27034_5_gram310_left.bind (run row27034Orientation.signs 13 0xb064b4636340631061436320321061b021b0b260b430b130b310) = box27034_5_gram311_run0 :=
  box27034_5_gram311_run0_eq

def box27034_5_gram311 : Tree 12 := .close 13 0xb064b4636340631061436320321061b021b0b260b430b130b310
private theorem box27034_5_gram311_checked : box27034_5_gram311.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram310_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram311_run (by decide +kernel)

private def box27034_5_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram310_right.bind (run row27034Orientation.signs 7 0x6420421042b621b0b460b260b430))).map Grid.toRows)
private def box27034_5_gram312_run0 : Option (Grid 12) := box27034_5_gram312_run0Rows.map Grid.ofRows
private theorem box27034_5_gram312_run0_eq : (box27034_5_gram310_right.bind (run row27034Orientation.signs 7 0x6420421042b621b0b460b260b430)) = box27034_5_gram312_run0 := by decide +kernel

private theorem box27034_5_gram312_run : box27034_5_gram310_right.bind (run row27034Orientation.signs 7 0x6420421042b621b0b460b260b430) = box27034_5_gram312_run0 :=
  box27034_5_gram312_run0_eq

def box27034_5_gram312 : Tree 12 := .close 7 0x6420421042b621b0b460b260b430
private theorem box27034_5_gram312_checked : box27034_5_gram312.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram310_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram312_run (by decide +kernel)

def box27034_5_gram310 : Tree 12 := .split 1 0x6340 0 11 (87501672239782) box27034_5_gram311 box27034_5_gram312
private theorem box27034_5_gram310_checked : box27034_5_gram310.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram302_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram310_run box27034_5_gram310_left_eq box27034_5_gram310_right_eq box27034_5_gram311_checked box27034_5_gram312_checked

def box27034_5_gram302 : Tree 12 := .split 0 0x0 4 6 (-65738790323292) box27034_5_gram303 box27034_5_gram310
private theorem box27034_5_gram302_checked : box27034_5_gram302.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram301_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram302_run box27034_5_gram302_left_eq box27034_5_gram302_right_eq box27034_5_gram303_checked box27034_5_gram310_checked

private def box27034_5_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram301_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_5_gram313_run0 : Option (Grid 12) := box27034_5_gram313_run0Rows.map Grid.ofRows
private theorem box27034_5_gram313_run0_eq : (box27034_5_gram301_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_5_gram313_run0 := by decide +kernel

private theorem box27034_5_gram313_run : box27034_5_gram301_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_5_gram313_run0 :=
  box27034_5_gram313_run0_eq

private def box27034_5_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram313_run0 0 0 4 6 (-65738790323292) false).map Grid.toRows)
private def box27034_5_gram313_left : Option (Grid 12) := box27034_5_gram313_leftRows.map Grid.ofRows
private theorem box27034_5_gram313_left_eq : splitChild? row27034Orientation.signs box27034_5_gram313_run0 0 0 4 6 (-65738790323292) false = box27034_5_gram313_left := by decide +kernel

private def box27034_5_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram313_run0 0 0 4 6 (-65738790323292) true).map Grid.toRows)
private def box27034_5_gram313_right : Option (Grid 12) := box27034_5_gram313_rightRows.map Grid.ofRows
private theorem box27034_5_gram313_right_eq : splitChild? row27034Orientation.signs box27034_5_gram313_run0 0 0 4 6 (-65738790323292) true = box27034_5_gram313_right := by decide +kernel

private def box27034_5_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram313_left.bind (run row27034Orientation.signs 1 0x6140))).map Grid.toRows)
private def box27034_5_gram314_run0 : Option (Grid 12) := box27034_5_gram314_run0Rows.map Grid.ofRows
private theorem box27034_5_gram314_run0_eq : (box27034_5_gram313_left.bind (run row27034Orientation.signs 1 0x6140)) = box27034_5_gram314_run0 := by decide +kernel

private theorem box27034_5_gram314_run : box27034_5_gram313_left.bind (run row27034Orientation.signs 1 0x6140) = box27034_5_gram314_run0 :=
  box27034_5_gram314_run0_eq

private def box27034_5_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram314_run0 0 0 0 11 (87501672239782) false).map Grid.toRows)
private def box27034_5_gram314_left : Option (Grid 12) := box27034_5_gram314_leftRows.map Grid.ofRows
private theorem box27034_5_gram314_left_eq : splitChild? row27034Orientation.signs box27034_5_gram314_run0 0 0 0 11 (87501672239782) false = box27034_5_gram314_left := by decide +kernel

private def box27034_5_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram314_run0 0 0 0 11 (87501672239782) true).map Grid.toRows)
private def box27034_5_gram314_right : Option (Grid 12) := box27034_5_gram314_rightRows.map Grid.ofRows
private theorem box27034_5_gram314_right_eq : splitChild? row27034Orientation.signs box27034_5_gram314_run0 0 0 0 11 (87501672239782) true = box27034_5_gram314_right := by decide +kernel

private def box27034_5_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram314_left.bind (run row27034Orientation.signs 5 0x421021b0b260b430b410))).map Grid.toRows)
private def box27034_5_gram315_run0 : Option (Grid 12) := box27034_5_gram315_run0Rows.map Grid.ofRows
private theorem box27034_5_gram315_run0_eq : (box27034_5_gram314_left.bind (run row27034Orientation.signs 5 0x421021b0b260b430b410)) = box27034_5_gram315_run0 := by decide +kernel

private theorem box27034_5_gram315_run : box27034_5_gram314_left.bind (run row27034Orientation.signs 5 0x421021b0b260b430b410) = box27034_5_gram315_run0 :=
  box27034_5_gram315_run0_eq

private def box27034_5_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram315_run0 0 0 0 6 (182626880537307) false).map Grid.toRows)
private def box27034_5_gram315_left : Option (Grid 12) := box27034_5_gram315_leftRows.map Grid.ofRows
private theorem box27034_5_gram315_left_eq : splitChild? row27034Orientation.signs box27034_5_gram315_run0 0 0 0 6 (182626880537307) false = box27034_5_gram315_left := by decide +kernel

private def box27034_5_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram315_run0 0 0 0 6 (182626880537307) true).map Grid.toRows)
private def box27034_5_gram315_right : Option (Grid 12) := box27034_5_gram315_rightRows.map Grid.ofRows
private theorem box27034_5_gram315_right_eq : splitChild? row27034Orientation.signs box27034_5_gram315_run0 0 0 0 6 (182626880537307) true = box27034_5_gram315_right := by decide +kernel

private def box27034_5_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram315_left.bind (run row27034Orientation.signs 13 0x429692b3b96342b0b410b31032109364b260b160634061406310))).map Grid.toRows)
private def box27034_5_gram316_run0 : Option (Grid 12) := box27034_5_gram316_run0Rows.map Grid.ofRows
private theorem box27034_5_gram316_run0_eq : (box27034_5_gram315_left.bind (run row27034Orientation.signs 13 0x429692b3b96342b0b410b31032109364b260b160634061406310)) = box27034_5_gram316_run0 := by decide +kernel

private theorem box27034_5_gram316_run : box27034_5_gram315_left.bind (run row27034Orientation.signs 13 0x429692b3b96342b0b410b31032109364b260b160634061406310) = box27034_5_gram316_run0 :=
  box27034_5_gram316_run0_eq

def box27034_5_gram316 : Tree 12 := .close 13 0x429692b3b96342b0b410b31032109364b260b160634061406310
private theorem box27034_5_gram316_checked : box27034_5_gram316.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram315_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram316_run (by decide +kernel)

private def box27034_5_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram315_right.bind (run row27034Orientation.signs 13 0x93646340b3103210b16021606140631060b242b0b26061406120))).map Grid.toRows)
private def box27034_5_gram317_run0 : Option (Grid 12) := box27034_5_gram317_run0Rows.map Grid.ofRows
private theorem box27034_5_gram317_run0_eq : (box27034_5_gram315_right.bind (run row27034Orientation.signs 13 0x93646340b3103210b16021606140631060b242b0b26061406120)) = box27034_5_gram317_run0 := by decide +kernel

private theorem box27034_5_gram317_run : box27034_5_gram315_right.bind (run row27034Orientation.signs 13 0x93646340b3103210b16021606140631060b242b0b26061406120) = box27034_5_gram317_run0 :=
  box27034_5_gram317_run0_eq

private def box27034_5_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram317_run0 0 0 4 6 (-89116408366095) false).map Grid.toRows)
private def box27034_5_gram317_left : Option (Grid 12) := box27034_5_gram317_leftRows.map Grid.ofRows
private theorem box27034_5_gram317_left_eq : splitChild? row27034Orientation.signs box27034_5_gram317_run0 0 0 4 6 (-89116408366095) false = box27034_5_gram317_left := by decide +kernel

private def box27034_5_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram317_run0 0 0 4 6 (-89116408366095) true).map Grid.toRows)
private def box27034_5_gram317_right : Option (Grid 12) := box27034_5_gram317_rightRows.map Grid.ofRows
private theorem box27034_5_gram317_right_eq : splitChild? row27034Orientation.signs box27034_5_gram317_run0 0 0 4 6 (-89116408366095) true = box27034_5_gram317_right := by decide +kernel

private def box27034_5_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram317_left.bind (run row27034Orientation.signs 5 0x6240429692b3b9636340))).map Grid.toRows)
private def box27034_5_gram318_run0 : Option (Grid 12) := box27034_5_gram318_run0Rows.map Grid.ofRows
private theorem box27034_5_gram318_run0_eq : (box27034_5_gram317_left.bind (run row27034Orientation.signs 5 0x6240429692b3b9636340)) = box27034_5_gram318_run0 := by decide +kernel

private theorem box27034_5_gram318_run : box27034_5_gram317_left.bind (run row27034Orientation.signs 5 0x6240429692b3b9636340) = box27034_5_gram318_run0 :=
  box27034_5_gram318_run0_eq

def box27034_5_gram318 : Tree 12 := .close 5 0x6240429692b3b9636340
private theorem box27034_5_gram318_checked : box27034_5_gram318.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram317_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram318_run (by decide +kernel)

private def box27034_5_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram317_right.bind (run row27034Orientation.signs 3 0x429692644260))).map Grid.toRows)
private def box27034_5_gram319_run0 : Option (Grid 12) := box27034_5_gram319_run0Rows.map Grid.ofRows
private theorem box27034_5_gram319_run0_eq : (box27034_5_gram317_right.bind (run row27034Orientation.signs 3 0x429692644260)) = box27034_5_gram319_run0 := by decide +kernel

private theorem box27034_5_gram319_run : box27034_5_gram317_right.bind (run row27034Orientation.signs 3 0x429692644260) = box27034_5_gram319_run0 :=
  box27034_5_gram319_run0_eq

def box27034_5_gram319 : Tree 12 := .close 3 0x429692644260
private theorem box27034_5_gram319_checked : box27034_5_gram319.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram317_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram319_run (by decide +kernel)

def box27034_5_gram317 : Tree 12 := .split 13 0x93646340b3103210b16021606140631060b242b0b26061406120 4 6 (-89116408366095) box27034_5_gram318 box27034_5_gram319
private theorem box27034_5_gram317_checked : box27034_5_gram317.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram315_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram317_run box27034_5_gram317_left_eq box27034_5_gram317_right_eq box27034_5_gram318_checked box27034_5_gram319_checked

def box27034_5_gram315 : Tree 12 := .split 5 0x421021b0b260b430b410 0 6 (182626880537307) box27034_5_gram316 box27034_5_gram317
private theorem box27034_5_gram315_checked : box27034_5_gram315.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram314_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram315_run box27034_5_gram315_left_eq box27034_5_gram315_right_eq box27034_5_gram316_checked box27034_5_gram317_checked

private def box27034_5_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram314_right.bind (run row27034Orientation.signs 4 0x4231421021b0b260))).map Grid.toRows)
private def box27034_5_gram320_run0 : Option (Grid 12) := box27034_5_gram320_run0Rows.map Grid.ofRows
private theorem box27034_5_gram320_run0_eq : (box27034_5_gram314_right.bind (run row27034Orientation.signs 4 0x4231421021b0b260)) = box27034_5_gram320_run0 := by decide +kernel

private theorem box27034_5_gram320_run : box27034_5_gram314_right.bind (run row27034Orientation.signs 4 0x4231421021b0b260) = box27034_5_gram320_run0 :=
  box27034_5_gram320_run0_eq

private def box27034_5_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram320_run0 0 0 0 6 (182626880537307) false).map Grid.toRows)
private def box27034_5_gram320_left : Option (Grid 12) := box27034_5_gram320_leftRows.map Grid.ofRows
private theorem box27034_5_gram320_left_eq : splitChild? row27034Orientation.signs box27034_5_gram320_run0 0 0 0 6 (182626880537307) false = box27034_5_gram320_left := by decide +kernel

private def box27034_5_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram320_run0 0 0 0 6 (182626880537307) true).map Grid.toRows)
private def box27034_5_gram320_right : Option (Grid 12) := box27034_5_gram320_rightRows.map Grid.ofRows
private theorem box27034_5_gram320_right_eq : splitChild? row27034Orientation.signs box27034_5_gram320_run0 0 0 0 6 (182626880537307) true = box27034_5_gram320_right := by decide +kernel

private def box27034_5_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram320_left.bind (run row27034Orientation.signs 13 0x429692b3b96342b0b410b31032109364b463b160634061406310))).map Grid.toRows)
private def box27034_5_gram321_run0 : Option (Grid 12) := box27034_5_gram321_run0Rows.map Grid.ofRows
private theorem box27034_5_gram321_run0_eq : (box27034_5_gram320_left.bind (run row27034Orientation.signs 13 0x429692b3b96342b0b410b31032109364b463b160634061406310)) = box27034_5_gram321_run0 := by decide +kernel

private theorem box27034_5_gram321_run : box27034_5_gram320_left.bind (run row27034Orientation.signs 13 0x429692b3b96342b0b410b31032109364b463b160634061406310) = box27034_5_gram321_run0 :=
  box27034_5_gram321_run0_eq

def box27034_5_gram321 : Tree 12 := .close 13 0x429692b3b96342b0b410b31032109364b463b160634061406310
private theorem box27034_5_gram321_checked : box27034_5_gram321.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram320_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram321_run (by decide +kernel)

private def box27034_5_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram320_right.bind (run row27034Orientation.signs 15 0x6420429692b3b96393646340b31063103210b2604260b160216061406120))).map Grid.toRows)
private def box27034_5_gram322_run0 : Option (Grid 12) := box27034_5_gram322_run0Rows.map Grid.ofRows
private theorem box27034_5_gram322_run0_eq : (box27034_5_gram320_right.bind (run row27034Orientation.signs 15 0x6420429692b3b96393646340b31063103210b2604260b160216061406120)) = box27034_5_gram322_run0 := by decide +kernel

private theorem box27034_5_gram322_run : box27034_5_gram320_right.bind (run row27034Orientation.signs 15 0x6420429692b3b96393646340b31063103210b2604260b160216061406120) = box27034_5_gram322_run0 :=
  box27034_5_gram322_run0_eq

def box27034_5_gram322 : Tree 12 := .close 15 0x6420429692b3b96393646340b31063103210b2604260b160216061406120
private theorem box27034_5_gram322_checked : box27034_5_gram322.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram320_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram322_run (by decide +kernel)

def box27034_5_gram320 : Tree 12 := .split 4 0x4231421021b0b260 0 6 (182626880537307) box27034_5_gram321 box27034_5_gram322
private theorem box27034_5_gram320_checked : box27034_5_gram320.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram314_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram320_run box27034_5_gram320_left_eq box27034_5_gram320_right_eq box27034_5_gram321_checked box27034_5_gram322_checked

def box27034_5_gram314 : Tree 12 := .split 1 0x6140 0 11 (87501672239782) box27034_5_gram315 box27034_5_gram320
private theorem box27034_5_gram314_checked : box27034_5_gram314.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram313_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram314_run box27034_5_gram314_left_eq box27034_5_gram314_right_eq box27034_5_gram315_checked box27034_5_gram320_checked

private def box27034_5_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram313_right.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_5_gram323_run0 : Option (Grid 12) := box27034_5_gram323_run0Rows.map Grid.ofRows
private theorem box27034_5_gram323_run0_eq : (box27034_5_gram313_right.bind (run row27034Orientation.signs 1 0x4296)) = box27034_5_gram323_run0 := by decide +kernel

private theorem box27034_5_gram323_run : box27034_5_gram313_right.bind (run row27034Orientation.signs 1 0x4296) = box27034_5_gram323_run0 :=
  box27034_5_gram323_run0_eq

private def box27034_5_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram323_run0 0 0 0 11 (87501672239782) false).map Grid.toRows)
private def box27034_5_gram323_left : Option (Grid 12) := box27034_5_gram323_leftRows.map Grid.ofRows
private theorem box27034_5_gram323_left_eq : splitChild? row27034Orientation.signs box27034_5_gram323_run0 0 0 0 11 (87501672239782) false = box27034_5_gram323_left := by decide +kernel

private def box27034_5_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram323_run0 0 0 0 11 (87501672239782) true).map Grid.toRows)
private def box27034_5_gram323_right : Option (Grid 12) := box27034_5_gram323_rightRows.map Grid.ofRows
private theorem box27034_5_gram323_right_eq : splitChild? row27034Orientation.signs box27034_5_gram323_run0 0 0 0 11 (87501672239782) true = box27034_5_gram323_right := by decide +kernel

private def box27034_5_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram323_left.bind (run row27034Orientation.signs 6 0x421021b0b260b430b410b310))).map Grid.toRows)
private def box27034_5_gram324_run0 : Option (Grid 12) := box27034_5_gram324_run0Rows.map Grid.ofRows
private theorem box27034_5_gram324_run0_eq : (box27034_5_gram323_left.bind (run row27034Orientation.signs 6 0x421021b0b260b430b410b310)) = box27034_5_gram324_run0 := by decide +kernel

private theorem box27034_5_gram324_run : box27034_5_gram323_left.bind (run row27034Orientation.signs 6 0x421021b0b260b430b410b310) = box27034_5_gram324_run0 :=
  box27034_5_gram324_run0_eq

private def box27034_5_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram324_run0 0 0 0 6 (182626880537307) false).map Grid.toRows)
private def box27034_5_gram324_left : Option (Grid 12) := box27034_5_gram324_leftRows.map Grid.ofRows
private theorem box27034_5_gram324_left_eq : splitChild? row27034Orientation.signs box27034_5_gram324_run0 0 0 0 6 (182626880537307) false = box27034_5_gram324_left := by decide +kernel

private def box27034_5_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram324_run0 0 0 0 6 (182626880537307) true).map Grid.toRows)
private def box27034_5_gram324_right : Option (Grid 12) := box27034_5_gram324_rightRows.map Grid.ofRows
private theorem box27034_5_gram324_right_eq : splitChild? row27034Orientation.signs box27034_5_gram324_run0 0 0 0 6 (182626880537307) true = box27034_5_gram324_right := by decide +kernel

private def box27034_5_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram324_left.bind (run row27034Orientation.signs 8 0x4296926464b042b0b460b46363406310))).map Grid.toRows)
private def box27034_5_gram325_run0 : Option (Grid 12) := box27034_5_gram325_run0Rows.map Grid.ofRows
private theorem box27034_5_gram325_run0_eq : (box27034_5_gram324_left.bind (run row27034Orientation.signs 8 0x4296926464b042b0b460b46363406310)) = box27034_5_gram325_run0 := by decide +kernel

private theorem box27034_5_gram325_run : box27034_5_gram324_left.bind (run row27034Orientation.signs 8 0x4296926464b042b0b460b46363406310) = box27034_5_gram325_run0 :=
  box27034_5_gram325_run0_eq

def box27034_5_gram325 : Tree 12 := .close 8 0x4296926464b042b0b460b46363406310
private theorem box27034_5_gram325_checked : box27034_5_gram325.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram324_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram325_run (by decide +kernel)

private def box27034_5_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram324_right.bind (run row27034Orientation.signs 11 0x4296926442b0b4606420b41042b0b260b16061406120))).map Grid.toRows)
private def box27034_5_gram326_run0 : Option (Grid 12) := box27034_5_gram326_run0Rows.map Grid.ofRows
private theorem box27034_5_gram326_run0_eq : (box27034_5_gram324_right.bind (run row27034Orientation.signs 11 0x4296926442b0b4606420b41042b0b260b16061406120)) = box27034_5_gram326_run0 := by decide +kernel

private theorem box27034_5_gram326_run : box27034_5_gram324_right.bind (run row27034Orientation.signs 11 0x4296926442b0b4606420b41042b0b260b16061406120) = box27034_5_gram326_run0 :=
  box27034_5_gram326_run0_eq

def box27034_5_gram326 : Tree 12 := .close 11 0x4296926442b0b4606420b41042b0b260b16061406120
private theorem box27034_5_gram326_checked : box27034_5_gram326.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram324_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram326_run (by decide +kernel)

def box27034_5_gram324 : Tree 12 := .split 6 0x421021b0b260b430b410b310 0 6 (182626880537307) box27034_5_gram325 box27034_5_gram326
private theorem box27034_5_gram324_checked : box27034_5_gram324.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram323_left = true :=
  Tree.checkToFrom_split_eq box27034_5_gram324_run box27034_5_gram324_left_eq box27034_5_gram324_right_eq box27034_5_gram325_checked box27034_5_gram326_checked

private def box27034_5_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram323_right.bind (run row27034Orientation.signs 6 0x42604231421021b0b260b430))).map Grid.toRows)
private def box27034_5_gram327_run0 : Option (Grid 12) := box27034_5_gram327_run0Rows.map Grid.ofRows
private theorem box27034_5_gram327_run0_eq : (box27034_5_gram323_right.bind (run row27034Orientation.signs 6 0x42604231421021b0b260b430)) = box27034_5_gram327_run0 := by decide +kernel

private theorem box27034_5_gram327_run : box27034_5_gram323_right.bind (run row27034Orientation.signs 6 0x42604231421021b0b260b430) = box27034_5_gram327_run0 :=
  box27034_5_gram327_run0_eq

private def box27034_5_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram327_run0 0 0 0 6 (182626880537307) false).map Grid.toRows)
private def box27034_5_gram327_left : Option (Grid 12) := box27034_5_gram327_leftRows.map Grid.ofRows
private theorem box27034_5_gram327_left_eq : splitChild? row27034Orientation.signs box27034_5_gram327_run0 0 0 0 6 (182626880537307) false = box27034_5_gram327_left := by decide +kernel

private def box27034_5_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram327_run0 0 0 0 6 (182626880537307) true).map Grid.toRows)
private def box27034_5_gram327_right : Option (Grid 12) := box27034_5_gram327_rightRows.map Grid.ofRows
private theorem box27034_5_gram327_right_eq : splitChild? row27034Orientation.signs box27034_5_gram327_run0 0 0 0 6 (182626880537307) true = box27034_5_gram327_right := by decide +kernel

private def box27034_5_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram327_left.bind (run row27034Orientation.signs 5 0x604242b0b460b2604260))).map Grid.toRows)
private def box27034_5_gram328_run0 : Option (Grid 12) := box27034_5_gram328_run0Rows.map Grid.ofRows
private theorem box27034_5_gram328_run0_eq : (box27034_5_gram327_left.bind (run row27034Orientation.signs 5 0x604242b0b460b2604260)) = box27034_5_gram328_run0 := by decide +kernel

private theorem box27034_5_gram328_run : box27034_5_gram327_left.bind (run row27034Orientation.signs 5 0x604242b0b460b2604260) = box27034_5_gram328_run0 :=
  box27034_5_gram328_run0_eq

def box27034_5_gram328 : Tree 12 := .close 5 0x604242b0b460b2604260
private theorem box27034_5_gram328_checked : box27034_5_gram328.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram327_left = true :=
  Tree.checkToFrom_close_eq box27034_5_gram328_run (by decide +kernel)

private def box27034_5_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram327_right.bind (run row27034Orientation.signs 4 0x4296926442606420))).map Grid.toRows)
private def box27034_5_gram329_run0 : Option (Grid 12) := box27034_5_gram329_run0Rows.map Grid.ofRows
private theorem box27034_5_gram329_run0_eq : (box27034_5_gram327_right.bind (run row27034Orientation.signs 4 0x4296926442606420)) = box27034_5_gram329_run0 := by decide +kernel

private theorem box27034_5_gram329_run : box27034_5_gram327_right.bind (run row27034Orientation.signs 4 0x4296926442606420) = box27034_5_gram329_run0 :=
  box27034_5_gram329_run0_eq

def box27034_5_gram329 : Tree 12 := .close 4 0x4296926442606420
private theorem box27034_5_gram329_checked : box27034_5_gram329.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram327_right = true :=
  Tree.checkToFrom_close_eq box27034_5_gram329_run (by decide +kernel)

def box27034_5_gram327 : Tree 12 := .split 6 0x42604231421021b0b260b430 0 6 (182626880537307) box27034_5_gram328 box27034_5_gram329
private theorem box27034_5_gram327_checked : box27034_5_gram327.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram323_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram327_run box27034_5_gram327_left_eq box27034_5_gram327_right_eq box27034_5_gram328_checked box27034_5_gram329_checked

def box27034_5_gram323 : Tree 12 := .split 1 0x4296 0 11 (87501672239782) box27034_5_gram324 box27034_5_gram327
private theorem box27034_5_gram323_checked : box27034_5_gram323.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram313_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram323_run box27034_5_gram323_left_eq box27034_5_gram323_right_eq box27034_5_gram324_checked box27034_5_gram327_checked

def box27034_5_gram313 : Tree 12 := .split 1 0x6120 4 6 (-65738790323292) box27034_5_gram314 box27034_5_gram323
private theorem box27034_5_gram313_checked : box27034_5_gram313.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram301_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram313_run box27034_5_gram313_left_eq box27034_5_gram313_right_eq box27034_5_gram314_checked box27034_5_gram323_checked

def box27034_5_gram301 : Tree 12 := .split 0 0x0 0 6 (159249262494504) box27034_5_gram302 box27034_5_gram313
private theorem box27034_5_gram301_checked : box27034_5_gram301.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram277_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram301_run box27034_5_gram301_left_eq box27034_5_gram301_right_eq box27034_5_gram302_checked box27034_5_gram313_checked

def box27034_5_gram277 : Tree 12 := .split 0 0x0 0 11 (63801106971717) box27034_5_gram278 box27034_5_gram301
theorem box27034_5_gram277_checked : box27034_5_gram277.checkToFrom row27034Orientation.signs (fun _ => false) box27034_5_gram201_right = true :=
  Tree.checkToFrom_split_eq box27034_5_gram277_run box27034_5_gram277_left_eq box27034_5_gram277_right_eq box27034_5_gram278_checked box27034_5_gram301_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
