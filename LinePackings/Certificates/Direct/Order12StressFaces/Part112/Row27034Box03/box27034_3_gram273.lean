module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box03.Bounds

/-! # Gram checks for row 27034 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27034_3_gram273_run : box27034_3_gram195_right.bind (run row27034Orientation.signs 0 0x0) = box27034_3_gram195_right :=
  run_from_zero row27034Orientation.signs 0 box27034_3_gram195_right

private def box27034_3_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram195_right 0 0 0 11 (62473175381809) false).map Grid.toRows)
private def box27034_3_gram273_left : Option (Grid 12) := box27034_3_gram273_leftRows.map Grid.ofRows
private theorem box27034_3_gram273_left_eq : splitChild? row27034Orientation.signs box27034_3_gram195_right 0 0 0 11 (62473175381809) false = box27034_3_gram273_left := by decide +kernel

private def box27034_3_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram195_right 0 0 0 11 (62473175381809) true).map Grid.toRows)
private def box27034_3_gram273_right : Option (Grid 12) := box27034_3_gram273_rightRows.map Grid.ofRows
private theorem box27034_3_gram273_right_eq : splitChild? row27034Orientation.signs box27034_3_gram195_right 0 0 0 11 (62473175381809) true = box27034_3_gram273_right := by decide +kernel

private theorem box27034_3_gram274_run : box27034_3_gram273_left.bind (run row27034Orientation.signs 0 0x0) = box27034_3_gram273_left :=
  run_from_zero row27034Orientation.signs 0 box27034_3_gram273_left

private def box27034_3_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram273_left 0 0 0 6 (158156286363844) false).map Grid.toRows)
private def box27034_3_gram274_left : Option (Grid 12) := box27034_3_gram274_leftRows.map Grid.ofRows
private theorem box27034_3_gram274_left_eq : splitChild? row27034Orientation.signs box27034_3_gram273_left 0 0 0 6 (158156286363844) false = box27034_3_gram274_left := by decide +kernel

private def box27034_3_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram273_left 0 0 0 6 (158156286363844) true).map Grid.toRows)
private def box27034_3_gram274_right : Option (Grid 12) := box27034_3_gram274_rightRows.map Grid.ofRows
private theorem box27034_3_gram274_right_eq : splitChild? row27034Orientation.signs box27034_3_gram273_left 0 0 0 6 (158156286363844) true = box27034_3_gram274_right := by decide +kernel

private def box27034_3_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram274_left.bind (run row27034Orientation.signs 2 0x61406320))).map Grid.toRows)
private def box27034_3_gram275_run0 : Option (Grid 12) := box27034_3_gram275_run0Rows.map Grid.ofRows
private theorem box27034_3_gram275_run0_eq : (box27034_3_gram274_left.bind (run row27034Orientation.signs 2 0x61406320)) = box27034_3_gram275_run0 := by decide +kernel

private theorem box27034_3_gram275_run : box27034_3_gram274_left.bind (run row27034Orientation.signs 2 0x61406320) = box27034_3_gram275_run0 :=
  box27034_3_gram275_run0_eq

private def box27034_3_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram275_run0 0 0 4 6 (-63937605559043) false).map Grid.toRows)
private def box27034_3_gram275_left : Option (Grid 12) := box27034_3_gram275_leftRows.map Grid.ofRows
private theorem box27034_3_gram275_left_eq : splitChild? row27034Orientation.signs box27034_3_gram275_run0 0 0 4 6 (-63937605559043) false = box27034_3_gram275_left := by decide +kernel

private def box27034_3_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram275_run0 0 0 4 6 (-63937605559043) true).map Grid.toRows)
private def box27034_3_gram275_right : Option (Grid 12) := box27034_3_gram275_rightRows.map Grid.ofRows
private theorem box27034_3_gram275_right_eq : splitChild? row27034Orientation.signs box27034_3_gram275_run0 0 0 4 6 (-63937605559043) true = box27034_3_gram275_right := by decide +kernel

private theorem box27034_3_gram276_run : box27034_3_gram275_left.bind (run row27034Orientation.signs 0 0x0) = box27034_3_gram275_left :=
  run_from_zero row27034Orientation.signs 0 box27034_3_gram275_left

private def box27034_3_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram275_left 0 0 0 11 (38674433484403) false).map Grid.toRows)
private def box27034_3_gram276_left : Option (Grid 12) := box27034_3_gram276_leftRows.map Grid.ofRows
private theorem box27034_3_gram276_left_eq : splitChild? row27034Orientation.signs box27034_3_gram275_left 0 0 0 11 (38674433484403) false = box27034_3_gram276_left := by decide +kernel

private def box27034_3_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram275_left 0 0 0 11 (38674433484403) true).map Grid.toRows)
private def box27034_3_gram276_right : Option (Grid 12) := box27034_3_gram276_rightRows.map Grid.ofRows
private theorem box27034_3_gram276_right_eq : splitChild? row27034Orientation.signs box27034_3_gram275_left 0 0 0 11 (38674433484403) true = box27034_3_gram276_right := by decide +kernel

private def box27034_3_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram276_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_3_gram277_run0 : Option (Grid 12) := box27034_3_gram277_run0Rows.map Grid.ofRows
private theorem box27034_3_gram277_run0_eq : (box27034_3_gram276_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_3_gram277_run0 := by decide +kernel

private theorem box27034_3_gram277_run : box27034_3_gram276_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_3_gram277_run0 :=
  box27034_3_gram277_run0_eq

private def box27034_3_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram277_run0 0 0 0 6 (134601616162643) false).map Grid.toRows)
private def box27034_3_gram277_left : Option (Grid 12) := box27034_3_gram277_leftRows.map Grid.ofRows
private theorem box27034_3_gram277_left_eq : splitChild? row27034Orientation.signs box27034_3_gram277_run0 0 0 0 6 (134601616162643) false = box27034_3_gram277_left := by decide +kernel

private def box27034_3_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram277_run0 0 0 0 6 (134601616162643) true).map Grid.toRows)
private def box27034_3_gram277_right : Option (Grid 12) := box27034_3_gram277_rightRows.map Grid.ofRows
private theorem box27034_3_gram277_right_eq : splitChild? row27034Orientation.signs box27034_3_gram277_run0 0 0 0 6 (134601616162643) true = box27034_3_gram277_right := by decide +kernel

private def box27034_3_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram277_left.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260))).map Grid.toRows)
private def box27034_3_gram278_run0 : Option (Grid 12) := box27034_3_gram278_run0Rows.map Grid.ofRows
private theorem box27034_3_gram278_run0_eq : (box27034_3_gram277_left.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260)) = box27034_3_gram278_run0 := by decide +kernel

private theorem box27034_3_gram278_run : box27034_3_gram277_left.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260) = box27034_3_gram278_run0 :=
  box27034_3_gram278_run0_eq

def box27034_3_gram278 : Tree 12 := .close 6 0x64204296926442b0b460b260
private theorem box27034_3_gram278_checked : box27034_3_gram278.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram277_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram278_run (by decide +kernel)

private def box27034_3_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram277_right.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260))).map Grid.toRows)
private def box27034_3_gram279_run0 : Option (Grid 12) := box27034_3_gram279_run0Rows.map Grid.ofRows
private theorem box27034_3_gram279_run0_eq : (box27034_3_gram277_right.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260)) = box27034_3_gram279_run0 := by decide +kernel

private theorem box27034_3_gram279_run : box27034_3_gram277_right.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260) = box27034_3_gram279_run0 :=
  box27034_3_gram279_run0_eq

def box27034_3_gram279 : Tree 12 := .close 5 0x4296926442b0b460b260
private theorem box27034_3_gram279_checked : box27034_3_gram279.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram277_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram279_run (by decide +kernel)

def box27034_3_gram277 : Tree 12 := .split 1 0xb410 0 6 (134601616162643) box27034_3_gram278 box27034_3_gram279
private theorem box27034_3_gram277_checked : box27034_3_gram277.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram276_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram277_run box27034_3_gram277_left_eq box27034_3_gram277_right_eq box27034_3_gram278_checked box27034_3_gram279_checked

private def box27034_3_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram276_right.bind (run row27034Orientation.signs 6 0x421021b0b260b430b130b410))).map Grid.toRows)
private def box27034_3_gram280_run0 : Option (Grid 12) := box27034_3_gram280_run0Rows.map Grid.ofRows
private theorem box27034_3_gram280_run0_eq : (box27034_3_gram276_right.bind (run row27034Orientation.signs 6 0x421021b0b260b430b130b410)) = box27034_3_gram280_run0 := by decide +kernel

private theorem box27034_3_gram280_run : box27034_3_gram276_right.bind (run row27034Orientation.signs 6 0x421021b0b260b430b130b410) = box27034_3_gram280_run0 :=
  box27034_3_gram280_run0_eq

private def box27034_3_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram280_run0 0 0 0 6 (134601616162643) false).map Grid.toRows)
private def box27034_3_gram280_left : Option (Grid 12) := box27034_3_gram280_leftRows.map Grid.ofRows
private theorem box27034_3_gram280_left_eq : splitChild? row27034Orientation.signs box27034_3_gram280_run0 0 0 0 6 (134601616162643) false = box27034_3_gram280_left := by decide +kernel

private def box27034_3_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram280_run0 0 0 0 6 (134601616162643) true).map Grid.toRows)
private def box27034_3_gram280_right : Option (Grid 12) := box27034_3_gram280_rightRows.map Grid.ofRows
private theorem box27034_3_gram280_right_eq : splitChild? row27034Orientation.signs box27034_3_gram280_run0 0 0 0 6 (134601616162643) true = box27034_3_gram280_right := by decide +kernel

private def box27034_3_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram280_left.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260))).map Grid.toRows)
private def box27034_3_gram281_run0 : Option (Grid 12) := box27034_3_gram281_run0Rows.map Grid.ofRows
private theorem box27034_3_gram281_run0_eq : (box27034_3_gram280_left.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260)) = box27034_3_gram281_run0 := by decide +kernel

private theorem box27034_3_gram281_run : box27034_3_gram280_left.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260) = box27034_3_gram281_run0 :=
  box27034_3_gram281_run0_eq

def box27034_3_gram281 : Tree 12 := .close 5 0x4296926442b0b460b260
private theorem box27034_3_gram281_checked : box27034_3_gram281.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram280_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram281_run (by decide +kernel)

private def box27034_3_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram280_right.bind (run row27034Orientation.signs 6 0x642042969264426042b0b260))).map Grid.toRows)
private def box27034_3_gram282_run0 : Option (Grid 12) := box27034_3_gram282_run0Rows.map Grid.ofRows
private theorem box27034_3_gram282_run0_eq : (box27034_3_gram280_right.bind (run row27034Orientation.signs 6 0x642042969264426042b0b260)) = box27034_3_gram282_run0 := by decide +kernel

private theorem box27034_3_gram282_run : box27034_3_gram280_right.bind (run row27034Orientation.signs 6 0x642042969264426042b0b260) = box27034_3_gram282_run0 :=
  box27034_3_gram282_run0_eq

def box27034_3_gram282 : Tree 12 := .close 6 0x642042969264426042b0b260
private theorem box27034_3_gram282_checked : box27034_3_gram282.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram280_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram282_run (by decide +kernel)

def box27034_3_gram280 : Tree 12 := .split 6 0x421021b0b260b430b130b410 0 6 (134601616162643) box27034_3_gram281 box27034_3_gram282
private theorem box27034_3_gram280_checked : box27034_3_gram280.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram276_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram280_run box27034_3_gram280_left_eq box27034_3_gram280_right_eq box27034_3_gram281_checked box27034_3_gram282_checked

def box27034_3_gram276 : Tree 12 := .split 0 0x0 0 11 (38674433484403) box27034_3_gram277 box27034_3_gram280
private theorem box27034_3_gram276_checked : box27034_3_gram276.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram275_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram276_run box27034_3_gram276_left_eq box27034_3_gram276_right_eq box27034_3_gram277_checked box27034_3_gram280_checked

private def box27034_3_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram275_right.bind (run row27034Orientation.signs 12 0xb4105061b160614061436340631061436310429661436340))).map Grid.toRows)
private def box27034_3_gram283_run0 : Option (Grid 12) := box27034_3_gram283_run0Rows.map Grid.ofRows
private theorem box27034_3_gram283_run0_eq : (box27034_3_gram275_right.bind (run row27034Orientation.signs 12 0xb4105061b160614061436340631061436310429661436340)) = box27034_3_gram283_run0 := by decide +kernel

private theorem box27034_3_gram283_run : box27034_3_gram275_right.bind (run row27034Orientation.signs 12 0xb4105061b160614061436340631061436310429661436340) = box27034_3_gram283_run0 :=
  box27034_3_gram283_run0_eq

private def box27034_3_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram283_run0 0 0 0 11 (38674433484403) false).map Grid.toRows)
private def box27034_3_gram283_left : Option (Grid 12) := box27034_3_gram283_leftRows.map Grid.ofRows
private theorem box27034_3_gram283_left_eq : splitChild? row27034Orientation.signs box27034_3_gram283_run0 0 0 0 11 (38674433484403) false = box27034_3_gram283_left := by decide +kernel

private def box27034_3_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram283_run0 0 0 0 11 (38674433484403) true).map Grid.toRows)
private def box27034_3_gram283_right : Option (Grid 12) := box27034_3_gram283_rightRows.map Grid.ofRows
private theorem box27034_3_gram283_right_eq : splitChild? row27034Orientation.signs box27034_3_gram283_run0 0 0 0 11 (38674433484403) true = box27034_3_gram283_right := by decide +kernel

private def box27034_3_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram283_left.bind (run row27034Orientation.signs 17 0xb46264b042b0b450b240b05450b3b451504154b0b340b14050b1b460b260b430b130))).map Grid.toRows)
private def box27034_3_gram284_run0 : Option (Grid 12) := box27034_3_gram284_run0Rows.map Grid.ofRows
private theorem box27034_3_gram284_run0_eq : (box27034_3_gram283_left.bind (run row27034Orientation.signs 17 0xb46264b042b0b450b240b05450b3b451504154b0b340b14050b1b460b260b430b130)) = box27034_3_gram284_run0 := by decide +kernel

private theorem box27034_3_gram284_run : box27034_3_gram283_left.bind (run row27034Orientation.signs 17 0xb46264b042b0b450b240b05450b3b451504154b0b340b14050b1b460b260b430b130) = box27034_3_gram284_run0 :=
  box27034_3_gram284_run0_eq

def box27034_3_gram284 : Tree 12 := .close 17 0xb46264b042b0b450b240b05450b3b451504154b0b340b14050b1b460b260b430b130
private theorem box27034_3_gram284_checked : box27034_3_gram284.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram283_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram284_run (by decide +kernel)

private def box27034_3_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram283_right.bind (run row27034Orientation.signs 5 0x40b5504154b0b460b430))).map Grid.toRows)
private def box27034_3_gram285_run0 : Option (Grid 12) := box27034_3_gram285_run0Rows.map Grid.ofRows
private theorem box27034_3_gram285_run0_eq : (box27034_3_gram283_right.bind (run row27034Orientation.signs 5 0x40b5504154b0b460b430)) = box27034_3_gram285_run0 := by decide +kernel

private theorem box27034_3_gram285_run : box27034_3_gram283_right.bind (run row27034Orientation.signs 5 0x40b5504154b0b460b430) = box27034_3_gram285_run0 :=
  box27034_3_gram285_run0_eq

def box27034_3_gram285 : Tree 12 := .close 5 0x40b5504154b0b460b430
private theorem box27034_3_gram285_checked : box27034_3_gram285.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram283_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram285_run (by decide +kernel)

def box27034_3_gram283 : Tree 12 := .split 12 0xb4105061b160614061436340631061436310429661436340 0 11 (38674433484403) box27034_3_gram284 box27034_3_gram285
private theorem box27034_3_gram283_checked : box27034_3_gram283.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram275_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram283_run box27034_3_gram283_left_eq box27034_3_gram283_right_eq box27034_3_gram284_checked box27034_3_gram285_checked

def box27034_3_gram275 : Tree 12 := .split 2 0x61406320 4 6 (-63937605559043) box27034_3_gram276 box27034_3_gram283
private theorem box27034_3_gram275_checked : box27034_3_gram275.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram274_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram275_run box27034_3_gram275_left_eq box27034_3_gram275_right_eq box27034_3_gram276_checked box27034_3_gram283_checked

private def box27034_3_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram274_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_3_gram286_run0 : Option (Grid 12) := box27034_3_gram286_run0Rows.map Grid.ofRows
private theorem box27034_3_gram286_run0_eq : (box27034_3_gram274_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_3_gram286_run0 := by decide +kernel

private theorem box27034_3_gram286_run : box27034_3_gram274_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_3_gram286_run0 :=
  box27034_3_gram286_run0_eq

private def box27034_3_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram286_run0 0 0 4 6 (-63937605559043) false).map Grid.toRows)
private def box27034_3_gram286_left : Option (Grid 12) := box27034_3_gram286_leftRows.map Grid.ofRows
private theorem box27034_3_gram286_left_eq : splitChild? row27034Orientation.signs box27034_3_gram286_run0 0 0 4 6 (-63937605559043) false = box27034_3_gram286_left := by decide +kernel

private def box27034_3_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram286_run0 0 0 4 6 (-63937605559043) true).map Grid.toRows)
private def box27034_3_gram286_right : Option (Grid 12) := box27034_3_gram286_rightRows.map Grid.ofRows
private theorem box27034_3_gram286_right_eq : splitChild? row27034Orientation.signs box27034_3_gram286_run0 0 0 4 6 (-63937605559043) true = box27034_3_gram286_right := by decide +kernel

private def box27034_3_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram286_left.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_3_gram287_run0 : Option (Grid 12) := box27034_3_gram287_run0Rows.map Grid.ofRows
private theorem box27034_3_gram287_run0_eq : (box27034_3_gram286_left.bind (run row27034Orientation.signs 1 0x4296)) = box27034_3_gram287_run0 := by decide +kernel

private theorem box27034_3_gram287_run : box27034_3_gram286_left.bind (run row27034Orientation.signs 1 0x4296) = box27034_3_gram287_run0 :=
  box27034_3_gram287_run0_eq

private def box27034_3_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram287_run0 0 0 0 6 (181710956565044) false).map Grid.toRows)
private def box27034_3_gram287_left : Option (Grid 12) := box27034_3_gram287_leftRows.map Grid.ofRows
private theorem box27034_3_gram287_left_eq : splitChild? row27034Orientation.signs box27034_3_gram287_run0 0 0 0 6 (181710956565044) false = box27034_3_gram287_left := by decide +kernel

private def box27034_3_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram287_run0 0 0 0 6 (181710956565044) true).map Grid.toRows)
private def box27034_3_gram287_right : Option (Grid 12) := box27034_3_gram287_rightRows.map Grid.ofRows
private theorem box27034_3_gram287_right_eq : splitChild? row27034Orientation.signs box27034_3_gram287_run0 0 0 0 6 (181710956565044) true = box27034_3_gram287_right := by decide +kernel

private def box27034_3_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram287_left.bind (run row27034Orientation.signs 10 0x6420429692646420429692644260421021606140))).map Grid.toRows)
private def box27034_3_gram288_run0 : Option (Grid 12) := box27034_3_gram288_run0Rows.map Grid.ofRows
private theorem box27034_3_gram288_run0_eq : (box27034_3_gram287_left.bind (run row27034Orientation.signs 10 0x6420429692646420429692644260421021606140)) = box27034_3_gram288_run0 := by decide +kernel

private theorem box27034_3_gram288_run : box27034_3_gram287_left.bind (run row27034Orientation.signs 10 0x6420429692646420429692644260421021606140) = box27034_3_gram288_run0 :=
  box27034_3_gram288_run0_eq

def box27034_3_gram288 : Tree 12 := .close 10 0x6420429692646420429692644260421021606140
private theorem box27034_3_gram288_checked : box27034_3_gram288.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram287_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram288_run (by decide +kernel)

private def box27034_3_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram287_right.bind (run row27034Orientation.signs 22 0x429692b3b963b94242b0b460b410b31063103210936460b2b062b26021606340631060b2b062b26061406120))).map Grid.toRows)
private def box27034_3_gram289_run0 : Option (Grid 12) := box27034_3_gram289_run0Rows.map Grid.ofRows
private theorem box27034_3_gram289_run0_eq : (box27034_3_gram287_right.bind (run row27034Orientation.signs 22 0x429692b3b963b94242b0b460b410b31063103210936460b2b062b26021606340631060b2b062b26061406120)) = box27034_3_gram289_run0 := by decide +kernel

private theorem box27034_3_gram289_run : box27034_3_gram287_right.bind (run row27034Orientation.signs 22 0x429692b3b963b94242b0b460b410b31063103210936460b2b062b26021606340631060b2b062b26061406120) = box27034_3_gram289_run0 :=
  box27034_3_gram289_run0_eq

def box27034_3_gram289 : Tree 12 := .close 22 0x429692b3b963b94242b0b460b410b31063103210936460b2b062b26021606340631060b2b062b26061406120
private theorem box27034_3_gram289_checked : box27034_3_gram289.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram287_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram289_run (by decide +kernel)

def box27034_3_gram287 : Tree 12 := .split 1 0x4296 0 6 (181710956565044) box27034_3_gram288 box27034_3_gram289
private theorem box27034_3_gram287_checked : box27034_3_gram287.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram286_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram287_run box27034_3_gram287_left_eq box27034_3_gram287_right_eq box27034_3_gram288_checked box27034_3_gram289_checked

private def box27034_3_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram286_right.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_3_gram290_run0 : Option (Grid 12) := box27034_3_gram290_run0Rows.map Grid.ofRows
private theorem box27034_3_gram290_run0_eq : (box27034_3_gram286_right.bind (run row27034Orientation.signs 1 0x4296)) = box27034_3_gram290_run0 := by decide +kernel

private theorem box27034_3_gram290_run : box27034_3_gram286_right.bind (run row27034Orientation.signs 1 0x4296) = box27034_3_gram290_run0 :=
  box27034_3_gram290_run0_eq

private def box27034_3_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram290_run0 0 0 0 6 (181710956565044) false).map Grid.toRows)
private def box27034_3_gram290_left : Option (Grid 12) := box27034_3_gram290_leftRows.map Grid.ofRows
private theorem box27034_3_gram290_left_eq : splitChild? row27034Orientation.signs box27034_3_gram290_run0 0 0 0 6 (181710956565044) false = box27034_3_gram290_left := by decide +kernel

private def box27034_3_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram290_run0 0 0 0 6 (181710956565044) true).map Grid.toRows)
private def box27034_3_gram290_right : Option (Grid 12) := box27034_3_gram290_rightRows.map Grid.ofRows
private theorem box27034_3_gram290_right_eq : splitChild? row27034Orientation.signs box27034_3_gram290_run0 0 0 0 6 (181710956565044) true = box27034_3_gram290_right := by decide +kernel

private def box27034_3_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram290_left.bind (run row27034Orientation.signs 21 0xb460b45064206042504154b0b4604260b41042105061b16021606140b43054636143b062b26063406310))).map Grid.toRows)
private def box27034_3_gram291_run0 : Option (Grid 12) := box27034_3_gram291_run0Rows.map Grid.ofRows
private theorem box27034_3_gram291_run0_eq : (box27034_3_gram290_left.bind (run row27034Orientation.signs 21 0xb460b45064206042504154b0b4604260b41042105061b16021606140b43054636143b062b26063406310)) = box27034_3_gram291_run0 := by decide +kernel

private theorem box27034_3_gram291_run : box27034_3_gram290_left.bind (run row27034Orientation.signs 21 0xb460b45064206042504154b0b4604260b41042105061b16021606140b43054636143b062b26063406310) = box27034_3_gram291_run0 :=
  box27034_3_gram291_run0_eq

def box27034_3_gram291 : Tree 12 := .close 21 0xb460b45064206042504154b0b4604260b41042105061b16021606140b43054636143b062b26063406310
private theorem box27034_3_gram291_checked : box27034_3_gram291.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram290_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram291_run (by decide +kernel)

private def box27034_3_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram290_right.bind (run row27034Orientation.signs 11 0x60b26042b2604260421060b2b062b260216061406120))).map Grid.toRows)
private def box27034_3_gram292_run0 : Option (Grid 12) := box27034_3_gram292_run0Rows.map Grid.ofRows
private theorem box27034_3_gram292_run0_eq : (box27034_3_gram290_right.bind (run row27034Orientation.signs 11 0x60b26042b2604260421060b2b062b260216061406120)) = box27034_3_gram292_run0 := by decide +kernel

private theorem box27034_3_gram292_run : box27034_3_gram290_right.bind (run row27034Orientation.signs 11 0x60b26042b2604260421060b2b062b260216061406120) = box27034_3_gram292_run0 :=
  box27034_3_gram292_run0_eq

def box27034_3_gram292 : Tree 12 := .close 11 0x60b26042b2604260421060b2b062b260216061406120
private theorem box27034_3_gram292_checked : box27034_3_gram292.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram290_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram292_run (by decide +kernel)

def box27034_3_gram290 : Tree 12 := .split 1 0x4296 0 6 (181710956565044) box27034_3_gram291 box27034_3_gram292
private theorem box27034_3_gram290_checked : box27034_3_gram290.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram286_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram290_run box27034_3_gram290_left_eq box27034_3_gram290_right_eq box27034_3_gram291_checked box27034_3_gram292_checked

def box27034_3_gram286 : Tree 12 := .split 1 0x6120 4 6 (-63937605559043) box27034_3_gram287 box27034_3_gram290
private theorem box27034_3_gram286_checked : box27034_3_gram286.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram274_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram286_run box27034_3_gram286_left_eq box27034_3_gram286_right_eq box27034_3_gram287_checked box27034_3_gram290_checked

def box27034_3_gram274 : Tree 12 := .split 0 0x0 0 6 (158156286363844) box27034_3_gram275 box27034_3_gram286
private theorem box27034_3_gram274_checked : box27034_3_gram274.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram273_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram274_run box27034_3_gram274_left_eq box27034_3_gram274_right_eq box27034_3_gram275_checked box27034_3_gram286_checked

private def box27034_3_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram273_right.bind (run row27034Orientation.signs 2 0xb430b310))).map Grid.toRows)
private def box27034_3_gram293_run0 : Option (Grid 12) := box27034_3_gram293_run0Rows.map Grid.ofRows
private theorem box27034_3_gram293_run0_eq : (box27034_3_gram273_right.bind (run row27034Orientation.signs 2 0xb430b310)) = box27034_3_gram293_run0 := by decide +kernel

private theorem box27034_3_gram293_run : box27034_3_gram273_right.bind (run row27034Orientation.signs 2 0xb430b310) = box27034_3_gram293_run0 :=
  box27034_3_gram293_run0_eq

private def box27034_3_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram293_run0 0 0 0 6 (158156286363844) false).map Grid.toRows)
private def box27034_3_gram293_left : Option (Grid 12) := box27034_3_gram293_leftRows.map Grid.ofRows
private theorem box27034_3_gram293_left_eq : splitChild? row27034Orientation.signs box27034_3_gram293_run0 0 0 0 6 (158156286363844) false = box27034_3_gram293_left := by decide +kernel

private def box27034_3_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram293_run0 0 0 0 6 (158156286363844) true).map Grid.toRows)
private def box27034_3_gram293_right : Option (Grid 12) := box27034_3_gram293_rightRows.map Grid.ofRows
private theorem box27034_3_gram293_right_eq : splitChild? row27034Orientation.signs box27034_3_gram293_run0 0 0 0 6 (158156286363844) true = box27034_3_gram293_right := by decide +kernel

private def box27034_3_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram293_left.bind (run row27034Orientation.signs 2 0x61406320))).map Grid.toRows)
private def box27034_3_gram294_run0 : Option (Grid 12) := box27034_3_gram294_run0Rows.map Grid.ofRows
private theorem box27034_3_gram294_run0_eq : (box27034_3_gram293_left.bind (run row27034Orientation.signs 2 0x61406320)) = box27034_3_gram294_run0 := by decide +kernel

private theorem box27034_3_gram294_run : box27034_3_gram293_left.bind (run row27034Orientation.signs 2 0x61406320) = box27034_3_gram294_run0 :=
  box27034_3_gram294_run0_eq

private def box27034_3_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram294_run0 0 0 4 6 (-63937605559043) false).map Grid.toRows)
private def box27034_3_gram294_left : Option (Grid 12) := box27034_3_gram294_leftRows.map Grid.ofRows
private theorem box27034_3_gram294_left_eq : splitChild? row27034Orientation.signs box27034_3_gram294_run0 0 0 4 6 (-63937605559043) false = box27034_3_gram294_left := by decide +kernel

private def box27034_3_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram294_run0 0 0 4 6 (-63937605559043) true).map Grid.toRows)
private def box27034_3_gram294_right : Option (Grid 12) := box27034_3_gram294_rightRows.map Grid.ofRows
private theorem box27034_3_gram294_right_eq : splitChild? row27034Orientation.signs box27034_3_gram294_run0 0 0 4 6 (-63937605559043) true = box27034_3_gram294_right := by decide +kernel

private def box27034_3_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram294_left.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_3_gram295_run0 : Option (Grid 12) := box27034_3_gram295_run0Rows.map Grid.ofRows
private theorem box27034_3_gram295_run0_eq : (box27034_3_gram294_left.bind (run row27034Orientation.signs 1 0x4296)) = box27034_3_gram295_run0 := by decide +kernel

private theorem box27034_3_gram295_run : box27034_3_gram294_left.bind (run row27034Orientation.signs 1 0x4296) = box27034_3_gram295_run0 :=
  box27034_3_gram295_run0_eq

private def box27034_3_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram295_run0 0 0 0 11 (86271917279215) false).map Grid.toRows)
private def box27034_3_gram295_left : Option (Grid 12) := box27034_3_gram295_leftRows.map Grid.ofRows
private theorem box27034_3_gram295_left_eq : splitChild? row27034Orientation.signs box27034_3_gram295_run0 0 0 0 11 (86271917279215) false = box27034_3_gram295_left := by decide +kernel

private def box27034_3_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram295_run0 0 0 0 11 (86271917279215) true).map Grid.toRows)
private def box27034_3_gram295_right : Option (Grid 12) := box27034_3_gram295_rightRows.map Grid.ofRows
private theorem box27034_3_gram295_right_eq : splitChild? row27034Orientation.signs box27034_3_gram295_run0 0 0 0 11 (86271917279215) true = box27034_3_gram295_right := by decide +kernel

private def box27034_3_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram295_left.bind (run row27034Orientation.signs 4 0x421021b0b260b130))).map Grid.toRows)
private def box27034_3_gram296_run0 : Option (Grid 12) := box27034_3_gram296_run0Rows.map Grid.ofRows
private theorem box27034_3_gram296_run0_eq : (box27034_3_gram295_left.bind (run row27034Orientation.signs 4 0x421021b0b260b130)) = box27034_3_gram296_run0 := by decide +kernel

private theorem box27034_3_gram296_run : box27034_3_gram295_left.bind (run row27034Orientation.signs 4 0x421021b0b260b130) = box27034_3_gram296_run0 :=
  box27034_3_gram296_run0_eq

private def box27034_3_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram296_run0 0 0 0 6 (134601616162643) false).map Grid.toRows)
private def box27034_3_gram296_left : Option (Grid 12) := box27034_3_gram296_leftRows.map Grid.ofRows
private theorem box27034_3_gram296_left_eq : splitChild? row27034Orientation.signs box27034_3_gram296_run0 0 0 0 6 (134601616162643) false = box27034_3_gram296_left := by decide +kernel

private def box27034_3_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram296_run0 0 0 0 6 (134601616162643) true).map Grid.toRows)
private def box27034_3_gram296_right : Option (Grid 12) := box27034_3_gram296_rightRows.map Grid.ofRows
private theorem box27034_3_gram296_right_eq : splitChild? row27034Orientation.signs box27034_3_gram296_run0 0 0 0 6 (134601616162643) true = box27034_3_gram296_right := by decide +kernel

private def box27034_3_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram296_left.bind (run row27034Orientation.signs 14 0x429692b3b963b34142b0b460b160614032109364b463614363406310))).map Grid.toRows)
private def box27034_3_gram297_run0 : Option (Grid 12) := box27034_3_gram297_run0Rows.map Grid.ofRows
private theorem box27034_3_gram297_run0_eq : (box27034_3_gram296_left.bind (run row27034Orientation.signs 14 0x429692b3b963b34142b0b460b160614032109364b463614363406310)) = box27034_3_gram297_run0 := by decide +kernel

private theorem box27034_3_gram297_run : box27034_3_gram296_left.bind (run row27034Orientation.signs 14 0x429692b3b963b34142b0b460b160614032109364b463614363406310) = box27034_3_gram297_run0 :=
  box27034_3_gram297_run0_eq

def box27034_3_gram297 : Tree 12 := .close 14 0x429692b3b963b34142b0b460b160614032109364b463614363406310
private theorem box27034_3_gram297_checked : box27034_3_gram297.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram296_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram297_run (by decide +kernel)

private def box27034_3_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram296_right.bind (run row27034Orientation.signs 6 0x642042969264426042b0b260))).map Grid.toRows)
private def box27034_3_gram298_run0 : Option (Grid 12) := box27034_3_gram298_run0Rows.map Grid.ofRows
private theorem box27034_3_gram298_run0_eq : (box27034_3_gram296_right.bind (run row27034Orientation.signs 6 0x642042969264426042b0b260)) = box27034_3_gram298_run0 := by decide +kernel

private theorem box27034_3_gram298_run : box27034_3_gram296_right.bind (run row27034Orientation.signs 6 0x642042969264426042b0b260) = box27034_3_gram298_run0 :=
  box27034_3_gram298_run0_eq

def box27034_3_gram298 : Tree 12 := .close 6 0x642042969264426042b0b260
private theorem box27034_3_gram298_checked : box27034_3_gram298.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram296_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram298_run (by decide +kernel)

def box27034_3_gram296 : Tree 12 := .split 4 0x421021b0b260b130 0 6 (134601616162643) box27034_3_gram297 box27034_3_gram298
private theorem box27034_3_gram296_checked : box27034_3_gram296.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram295_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram296_run box27034_3_gram296_left_eq box27034_3_gram296_right_eq box27034_3_gram297_checked box27034_3_gram298_checked

private def box27034_3_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram295_right.bind (run row27034Orientation.signs 5 0x4231421021b0b260b430))).map Grid.toRows)
private def box27034_3_gram299_run0 : Option (Grid 12) := box27034_3_gram299_run0Rows.map Grid.ofRows
private theorem box27034_3_gram299_run0_eq : (box27034_3_gram295_right.bind (run row27034Orientation.signs 5 0x4231421021b0b260b430)) = box27034_3_gram299_run0 := by decide +kernel

private theorem box27034_3_gram299_run : box27034_3_gram295_right.bind (run row27034Orientation.signs 5 0x4231421021b0b260b430) = box27034_3_gram299_run0 :=
  box27034_3_gram299_run0_eq

private def box27034_3_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram299_run0 0 0 0 6 (134601616162643) false).map Grid.toRows)
private def box27034_3_gram299_left : Option (Grid 12) := box27034_3_gram299_leftRows.map Grid.ofRows
private theorem box27034_3_gram299_left_eq : splitChild? row27034Orientation.signs box27034_3_gram299_run0 0 0 0 6 (134601616162643) false = box27034_3_gram299_left := by decide +kernel

private def box27034_3_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram299_run0 0 0 0 6 (134601616162643) true).map Grid.toRows)
private def box27034_3_gram299_right : Option (Grid 12) := box27034_3_gram299_rightRows.map Grid.ofRows
private theorem box27034_3_gram299_right_eq : splitChild? row27034Orientation.signs box27034_3_gram299_run0 0 0 0 6 (134601616162643) true = box27034_3_gram299_right := by decide +kernel

private def box27034_3_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram299_left.bind (run row27034Orientation.signs 4 0xb064b46363406310))).map Grid.toRows)
private def box27034_3_gram300_run0 : Option (Grid 12) := box27034_3_gram300_run0Rows.map Grid.ofRows
private theorem box27034_3_gram300_run0_eq : (box27034_3_gram299_left.bind (run row27034Orientation.signs 4 0xb064b46363406310)) = box27034_3_gram300_run0 := by decide +kernel

private theorem box27034_3_gram300_run : box27034_3_gram299_left.bind (run row27034Orientation.signs 4 0xb064b46363406310) = box27034_3_gram300_run0 :=
  box27034_3_gram300_run0_eq

def box27034_3_gram300 : Tree 12 := .close 4 0xb064b46363406310
private theorem box27034_3_gram300_checked : box27034_3_gram300.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram299_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram300_run (by decide +kernel)

private def box27034_3_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram299_right.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_3_gram301_run0 : Option (Grid 12) := box27034_3_gram301_run0Rows.map Grid.ofRows
private theorem box27034_3_gram301_run0_eq : (box27034_3_gram299_right.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_3_gram301_run0 := by decide +kernel

private theorem box27034_3_gram301_run : box27034_3_gram299_right.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_3_gram301_run0 :=
  box27034_3_gram301_run0_eq

def box27034_3_gram301 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_3_gram301_checked : box27034_3_gram301.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram299_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram301_run (by decide +kernel)

def box27034_3_gram299 : Tree 12 := .split 5 0x4231421021b0b260b430 0 6 (134601616162643) box27034_3_gram300 box27034_3_gram301
private theorem box27034_3_gram299_checked : box27034_3_gram299.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram295_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram299_run box27034_3_gram299_left_eq box27034_3_gram299_right_eq box27034_3_gram300_checked box27034_3_gram301_checked

def box27034_3_gram295 : Tree 12 := .split 1 0x4296 0 11 (86271917279215) box27034_3_gram296 box27034_3_gram299
private theorem box27034_3_gram295_checked : box27034_3_gram295.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram294_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram295_run box27034_3_gram295_left_eq box27034_3_gram295_right_eq box27034_3_gram296_checked box27034_3_gram299_checked

private def box27034_3_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram294_right.bind (run row27034Orientation.signs 11 0x64b0b460b430b064b463634063106143631061436340))).map Grid.toRows)
private def box27034_3_gram302_run0 : Option (Grid 12) := box27034_3_gram302_run0Rows.map Grid.ofRows
private theorem box27034_3_gram302_run0_eq : (box27034_3_gram294_right.bind (run row27034Orientation.signs 11 0x64b0b460b430b064b463634063106143631061436340)) = box27034_3_gram302_run0 := by decide +kernel

private theorem box27034_3_gram302_run : box27034_3_gram294_right.bind (run row27034Orientation.signs 11 0x64b0b460b430b064b463634063106143631061436340) = box27034_3_gram302_run0 :=
  box27034_3_gram302_run0_eq

def box27034_3_gram302 : Tree 12 := .close 11 0x64b0b460b430b064b463634063106143631061436340
private theorem box27034_3_gram302_checked : box27034_3_gram302.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram294_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram302_run (by decide +kernel)

def box27034_3_gram294 : Tree 12 := .split 2 0x61406320 4 6 (-63937605559043) box27034_3_gram295 box27034_3_gram302
private theorem box27034_3_gram294_checked : box27034_3_gram294.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram293_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram294_run box27034_3_gram294_left_eq box27034_3_gram294_right_eq box27034_3_gram295_checked box27034_3_gram302_checked

private def box27034_3_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram293_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_3_gram303_run0 : Option (Grid 12) := box27034_3_gram303_run0Rows.map Grid.ofRows
private theorem box27034_3_gram303_run0_eq : (box27034_3_gram293_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_3_gram303_run0 := by decide +kernel

private theorem box27034_3_gram303_run : box27034_3_gram293_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_3_gram303_run0 :=
  box27034_3_gram303_run0_eq

private def box27034_3_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram303_run0 0 0 4 6 (-63937605559043) false).map Grid.toRows)
private def box27034_3_gram303_left : Option (Grid 12) := box27034_3_gram303_leftRows.map Grid.ofRows
private theorem box27034_3_gram303_left_eq : splitChild? row27034Orientation.signs box27034_3_gram303_run0 0 0 4 6 (-63937605559043) false = box27034_3_gram303_left := by decide +kernel

private def box27034_3_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram303_run0 0 0 4 6 (-63937605559043) true).map Grid.toRows)
private def box27034_3_gram303_right : Option (Grid 12) := box27034_3_gram303_rightRows.map Grid.ofRows
private theorem box27034_3_gram303_right_eq : splitChild? row27034Orientation.signs box27034_3_gram303_run0 0 0 4 6 (-63937605559043) true = box27034_3_gram303_right := by decide +kernel

private def box27034_3_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram303_left.bind (run row27034Orientation.signs 2 0x42966140))).map Grid.toRows)
private def box27034_3_gram304_run0 : Option (Grid 12) := box27034_3_gram304_run0Rows.map Grid.ofRows
private theorem box27034_3_gram304_run0_eq : (box27034_3_gram303_left.bind (run row27034Orientation.signs 2 0x42966140)) = box27034_3_gram304_run0 := by decide +kernel

private theorem box27034_3_gram304_run : box27034_3_gram303_left.bind (run row27034Orientation.signs 2 0x42966140) = box27034_3_gram304_run0 :=
  box27034_3_gram304_run0_eq

private def box27034_3_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram304_run0 0 0 0 11 (86271917279215) false).map Grid.toRows)
private def box27034_3_gram304_left : Option (Grid 12) := box27034_3_gram304_leftRows.map Grid.ofRows
private theorem box27034_3_gram304_left_eq : splitChild? row27034Orientation.signs box27034_3_gram304_run0 0 0 0 11 (86271917279215) false = box27034_3_gram304_left := by decide +kernel

private def box27034_3_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram304_run0 0 0 0 11 (86271917279215) true).map Grid.toRows)
private def box27034_3_gram304_right : Option (Grid 12) := box27034_3_gram304_rightRows.map Grid.ofRows
private theorem box27034_3_gram304_right_eq : splitChild? row27034Orientation.signs box27034_3_gram304_run0 0 0 0 11 (86271917279215) true = box27034_3_gram304_right := by decide +kernel

private def box27034_3_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram304_left.bind (run row27034Orientation.signs 4 0x421021b0b260b410))).map Grid.toRows)
private def box27034_3_gram305_run0 : Option (Grid 12) := box27034_3_gram305_run0Rows.map Grid.ofRows
private theorem box27034_3_gram305_run0_eq : (box27034_3_gram304_left.bind (run row27034Orientation.signs 4 0x421021b0b260b410)) = box27034_3_gram305_run0 := by decide +kernel

private theorem box27034_3_gram305_run : box27034_3_gram304_left.bind (run row27034Orientation.signs 4 0x421021b0b260b410) = box27034_3_gram305_run0 :=
  box27034_3_gram305_run0_eq

private def box27034_3_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram305_run0 0 0 0 6 (181710956565044) false).map Grid.toRows)
private def box27034_3_gram305_left : Option (Grid 12) := box27034_3_gram305_leftRows.map Grid.ofRows
private theorem box27034_3_gram305_left_eq : splitChild? row27034Orientation.signs box27034_3_gram305_run0 0 0 0 6 (181710956565044) false = box27034_3_gram305_left := by decide +kernel

private def box27034_3_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram305_run0 0 0 0 6 (181710956565044) true).map Grid.toRows)
private def box27034_3_gram305_right : Option (Grid 12) := box27034_3_gram305_rightRows.map Grid.ofRows
private theorem box27034_3_gram305_right_eq : splitChild? row27034Orientation.signs box27034_3_gram305_run0 0 0 0 6 (181710956565044) true = box27034_3_gram305_right := by decide +kernel

private def box27034_3_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram305_left.bind (run row27034Orientation.signs 12 0x429692b3b96342b0b410b3109364b260b160634061406310))).map Grid.toRows)
private def box27034_3_gram306_run0 : Option (Grid 12) := box27034_3_gram306_run0Rows.map Grid.ofRows
private theorem box27034_3_gram306_run0_eq : (box27034_3_gram305_left.bind (run row27034Orientation.signs 12 0x429692b3b96342b0b410b3109364b260b160634061406310)) = box27034_3_gram306_run0 := by decide +kernel

private theorem box27034_3_gram306_run : box27034_3_gram305_left.bind (run row27034Orientation.signs 12 0x429692b3b96342b0b410b3109364b260b160634061406310) = box27034_3_gram306_run0 :=
  box27034_3_gram306_run0_eq

def box27034_3_gram306 : Tree 12 := .close 12 0x429692b3b96342b0b410b3109364b260b160634061406310
private theorem box27034_3_gram306_checked : box27034_3_gram306.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram305_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram306_run (by decide +kernel)

private def box27034_3_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram305_right.bind (run row27034Orientation.signs 32 0x429692b4b96492b3b9636340b4206420b410b310429692b3b963b2604260b16063406140b3103210936460b2b260b160216063406140631060b242b0b2606120))).map Grid.toRows)
private def box27034_3_gram307_run0 : Option (Grid 12) := box27034_3_gram307_run0Rows.map Grid.ofRows
private theorem box27034_3_gram307_run0_eq : (box27034_3_gram305_right.bind (run row27034Orientation.signs 32 0x429692b4b96492b3b9636340b4206420b410b310429692b3b963b2604260b16063406140b3103210936460b2b260b160216063406140631060b242b0b2606120)) = box27034_3_gram307_run0 := by decide +kernel

private theorem box27034_3_gram307_run : box27034_3_gram305_right.bind (run row27034Orientation.signs 32 0x429692b4b96492b3b9636340b4206420b410b310429692b3b963b2604260b16063406140b3103210936460b2b260b160216063406140631060b242b0b2606120) = box27034_3_gram307_run0 :=
  box27034_3_gram307_run0_eq

def box27034_3_gram307 : Tree 12 := .close 32 0x429692b4b96492b3b9636340b4206420b410b310429692b3b963b2604260b16063406140b3103210936460b2b260b160216063406140631060b242b0b2606120
private theorem box27034_3_gram307_checked : box27034_3_gram307.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram305_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram307_run (by decide +kernel)

def box27034_3_gram305 : Tree 12 := .split 4 0x421021b0b260b410 0 6 (181710956565044) box27034_3_gram306 box27034_3_gram307
private theorem box27034_3_gram305_checked : box27034_3_gram305.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram304_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram305_run box27034_3_gram305_left_eq box27034_3_gram305_right_eq box27034_3_gram306_checked box27034_3_gram307_checked

private def box27034_3_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram304_right.bind (run row27034Orientation.signs 6 0x4231421021b0b260b430b130))).map Grid.toRows)
private def box27034_3_gram308_run0 : Option (Grid 12) := box27034_3_gram308_run0Rows.map Grid.ofRows
private theorem box27034_3_gram308_run0_eq : (box27034_3_gram304_right.bind (run row27034Orientation.signs 6 0x4231421021b0b260b430b130)) = box27034_3_gram308_run0 := by decide +kernel

private theorem box27034_3_gram308_run : box27034_3_gram304_right.bind (run row27034Orientation.signs 6 0x4231421021b0b260b430b130) = box27034_3_gram308_run0 :=
  box27034_3_gram308_run0_eq

private def box27034_3_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram308_run0 0 0 0 6 (181710956565044) false).map Grid.toRows)
private def box27034_3_gram308_left : Option (Grid 12) := box27034_3_gram308_leftRows.map Grid.ofRows
private theorem box27034_3_gram308_left_eq : splitChild? row27034Orientation.signs box27034_3_gram308_run0 0 0 0 6 (181710956565044) false = box27034_3_gram308_left := by decide +kernel

private def box27034_3_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram308_run0 0 0 0 6 (181710956565044) true).map Grid.toRows)
private def box27034_3_gram308_right : Option (Grid 12) := box27034_3_gram308_rightRows.map Grid.ofRows
private theorem box27034_3_gram308_right_eq : splitChild? row27034Orientation.signs box27034_3_gram308_run0 0 0 0 6 (181710956565044) true = box27034_3_gram308_right := by decide +kernel

private def box27034_3_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram308_left.bind (run row27034Orientation.signs 22 0x926492b3b963b94242b0b4606340b4206420b410b310321042969364926421b0b2604260b160634061406310))).map Grid.toRows)
private def box27034_3_gram309_run0 : Option (Grid 12) := box27034_3_gram309_run0Rows.map Grid.ofRows
private theorem box27034_3_gram309_run0_eq : (box27034_3_gram308_left.bind (run row27034Orientation.signs 22 0x926492b3b963b94242b0b4606340b4206420b410b310321042969364926421b0b2604260b160634061406310)) = box27034_3_gram309_run0 := by decide +kernel

private theorem box27034_3_gram309_run : box27034_3_gram308_left.bind (run row27034Orientation.signs 22 0x926492b3b963b94242b0b4606340b4206420b410b310321042969364926421b0b2604260b160634061406310) = box27034_3_gram309_run0 :=
  box27034_3_gram309_run0_eq

def box27034_3_gram309 : Tree 12 := .close 22 0x926492b3b963b94242b0b4606340b4206420b410b310321042969364926421b0b2604260b160634061406310
private theorem box27034_3_gram309_checked : box27034_3_gram309.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram308_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram309_run (by decide +kernel)

private def box27034_3_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram308_right.bind (run row27034Orientation.signs 13 0x6420429692b3b96393646340b310631032104260b16061406120))).map Grid.toRows)
private def box27034_3_gram310_run0 : Option (Grid 12) := box27034_3_gram310_run0Rows.map Grid.ofRows
private theorem box27034_3_gram310_run0_eq : (box27034_3_gram308_right.bind (run row27034Orientation.signs 13 0x6420429692b3b96393646340b310631032104260b16061406120)) = box27034_3_gram310_run0 := by decide +kernel

private theorem box27034_3_gram310_run : box27034_3_gram308_right.bind (run row27034Orientation.signs 13 0x6420429692b3b96393646340b310631032104260b16061406120) = box27034_3_gram310_run0 :=
  box27034_3_gram310_run0_eq

def box27034_3_gram310 : Tree 12 := .close 13 0x6420429692b3b96393646340b310631032104260b16061406120
private theorem box27034_3_gram310_checked : box27034_3_gram310.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram308_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram310_run (by decide +kernel)

def box27034_3_gram308 : Tree 12 := .split 6 0x4231421021b0b260b430b130 0 6 (181710956565044) box27034_3_gram309 box27034_3_gram310
private theorem box27034_3_gram308_checked : box27034_3_gram308.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram304_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram308_run box27034_3_gram308_left_eq box27034_3_gram308_right_eq box27034_3_gram309_checked box27034_3_gram310_checked

def box27034_3_gram304 : Tree 12 := .split 2 0x42966140 0 11 (86271917279215) box27034_3_gram305 box27034_3_gram308
private theorem box27034_3_gram304_checked : box27034_3_gram304.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram303_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram304_run box27034_3_gram304_left_eq box27034_3_gram304_right_eq box27034_3_gram305_checked box27034_3_gram308_checked

private def box27034_3_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram303_right.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_3_gram311_run0 : Option (Grid 12) := box27034_3_gram311_run0Rows.map Grid.ofRows
private theorem box27034_3_gram311_run0_eq : (box27034_3_gram303_right.bind (run row27034Orientation.signs 1 0x4296)) = box27034_3_gram311_run0 := by decide +kernel

private theorem box27034_3_gram311_run : box27034_3_gram303_right.bind (run row27034Orientation.signs 1 0x4296) = box27034_3_gram311_run0 :=
  box27034_3_gram311_run0_eq

private def box27034_3_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram311_run0 0 0 0 11 (86271917279215) false).map Grid.toRows)
private def box27034_3_gram311_left : Option (Grid 12) := box27034_3_gram311_leftRows.map Grid.ofRows
private theorem box27034_3_gram311_left_eq : splitChild? row27034Orientation.signs box27034_3_gram311_run0 0 0 0 11 (86271917279215) false = box27034_3_gram311_left := by decide +kernel

private def box27034_3_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram311_run0 0 0 0 11 (86271917279215) true).map Grid.toRows)
private def box27034_3_gram311_right : Option (Grid 12) := box27034_3_gram311_rightRows.map Grid.ofRows
private theorem box27034_3_gram311_right_eq : splitChild? row27034Orientation.signs box27034_3_gram311_run0 0 0 0 11 (86271917279215) true = box27034_3_gram311_right := by decide +kernel

private def box27034_3_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram311_left.bind (run row27034Orientation.signs 4 0x421021b0b260b410))).map Grid.toRows)
private def box27034_3_gram312_run0 : Option (Grid 12) := box27034_3_gram312_run0Rows.map Grid.ofRows
private theorem box27034_3_gram312_run0_eq : (box27034_3_gram311_left.bind (run row27034Orientation.signs 4 0x421021b0b260b410)) = box27034_3_gram312_run0 := by decide +kernel

private theorem box27034_3_gram312_run : box27034_3_gram311_left.bind (run row27034Orientation.signs 4 0x421021b0b260b410) = box27034_3_gram312_run0 :=
  box27034_3_gram312_run0_eq

private def box27034_3_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram312_run0 0 0 0 6 (181710956565044) false).map Grid.toRows)
private def box27034_3_gram312_left : Option (Grid 12) := box27034_3_gram312_leftRows.map Grid.ofRows
private theorem box27034_3_gram312_left_eq : splitChild? row27034Orientation.signs box27034_3_gram312_run0 0 0 0 6 (181710956565044) false = box27034_3_gram312_left := by decide +kernel

private def box27034_3_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram312_run0 0 0 0 6 (181710956565044) true).map Grid.toRows)
private def box27034_3_gram312_right : Option (Grid 12) := box27034_3_gram312_rightRows.map Grid.ofRows
private theorem box27034_3_gram312_right_eq : splitChild? row27034Orientation.signs box27034_3_gram312_run0 0 0 0 6 (181710956565044) true = box27034_3_gram312_right := by decide +kernel

private def box27034_3_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram312_left.bind (run row27034Orientation.signs 7 0x604264b042b0b460b46363406310))).map Grid.toRows)
private def box27034_3_gram313_run0 : Option (Grid 12) := box27034_3_gram313_run0Rows.map Grid.ofRows
private theorem box27034_3_gram313_run0_eq : (box27034_3_gram312_left.bind (run row27034Orientation.signs 7 0x604264b042b0b460b46363406310)) = box27034_3_gram313_run0 := by decide +kernel

private theorem box27034_3_gram313_run : box27034_3_gram312_left.bind (run row27034Orientation.signs 7 0x604264b042b0b460b46363406310) = box27034_3_gram313_run0 :=
  box27034_3_gram313_run0_eq

def box27034_3_gram313 : Tree 12 := .close 7 0x604264b042b0b460b46363406310
private theorem box27034_3_gram313_checked : box27034_3_gram313.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram312_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram313_run (by decide +kernel)

private def box27034_3_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram312_right.bind (run row27034Orientation.signs 6 0x429692644260642042b0b260))).map Grid.toRows)
private def box27034_3_gram314_run0 : Option (Grid 12) := box27034_3_gram314_run0Rows.map Grid.ofRows
private theorem box27034_3_gram314_run0_eq : (box27034_3_gram312_right.bind (run row27034Orientation.signs 6 0x429692644260642042b0b260)) = box27034_3_gram314_run0 := by decide +kernel

private theorem box27034_3_gram314_run : box27034_3_gram312_right.bind (run row27034Orientation.signs 6 0x429692644260642042b0b260) = box27034_3_gram314_run0 :=
  box27034_3_gram314_run0_eq

def box27034_3_gram314 : Tree 12 := .close 6 0x429692644260642042b0b260
private theorem box27034_3_gram314_checked : box27034_3_gram314.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram312_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram314_run (by decide +kernel)

def box27034_3_gram312 : Tree 12 := .split 4 0x421021b0b260b410 0 6 (181710956565044) box27034_3_gram313 box27034_3_gram314
private theorem box27034_3_gram312_checked : box27034_3_gram312.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram311_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram312_run box27034_3_gram312_left_eq box27034_3_gram312_right_eq box27034_3_gram313_checked box27034_3_gram314_checked

private def box27034_3_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram311_right.bind (run row27034Orientation.signs 5 0x42604231421021b0b260))).map Grid.toRows)
private def box27034_3_gram315_run0 : Option (Grid 12) := box27034_3_gram315_run0Rows.map Grid.ofRows
private theorem box27034_3_gram315_run0_eq : (box27034_3_gram311_right.bind (run row27034Orientation.signs 5 0x42604231421021b0b260)) = box27034_3_gram315_run0 := by decide +kernel

private theorem box27034_3_gram315_run : box27034_3_gram311_right.bind (run row27034Orientation.signs 5 0x42604231421021b0b260) = box27034_3_gram315_run0 :=
  box27034_3_gram315_run0_eq

private def box27034_3_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram315_run0 0 0 0 6 (181710956565044) false).map Grid.toRows)
private def box27034_3_gram315_left : Option (Grid 12) := box27034_3_gram315_leftRows.map Grid.ofRows
private theorem box27034_3_gram315_left_eq : splitChild? row27034Orientation.signs box27034_3_gram315_run0 0 0 0 6 (181710956565044) false = box27034_3_gram315_left := by decide +kernel

private def box27034_3_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram315_run0 0 0 0 6 (181710956565044) true).map Grid.toRows)
private def box27034_3_gram315_right : Option (Grid 12) := box27034_3_gram315_rightRows.map Grid.ofRows
private theorem box27034_3_gram315_right_eq : splitChild? row27034Orientation.signs box27034_3_gram315_run0 0 0 0 6 (181710956565044) true = box27034_3_gram315_right := by decide +kernel

private def box27034_3_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram315_left.bind (run row27034Orientation.signs 4 0xb041b460b1606420))).map Grid.toRows)
private def box27034_3_gram316_run0 : Option (Grid 12) := box27034_3_gram316_run0Rows.map Grid.ofRows
private theorem box27034_3_gram316_run0_eq : (box27034_3_gram315_left.bind (run row27034Orientation.signs 4 0xb041b460b1606420)) = box27034_3_gram316_run0 := by decide +kernel

private theorem box27034_3_gram316_run : box27034_3_gram315_left.bind (run row27034Orientation.signs 4 0xb041b460b1606420) = box27034_3_gram316_run0 :=
  box27034_3_gram316_run0_eq

def box27034_3_gram316 : Tree 12 := .close 4 0xb041b460b1606420
private theorem box27034_3_gram316_checked : box27034_3_gram316.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram315_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram316_run (by decide +kernel)

private def box27034_3_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram315_right.bind (run row27034Orientation.signs 4 0x4296926442606420))).map Grid.toRows)
private def box27034_3_gram317_run0 : Option (Grid 12) := box27034_3_gram317_run0Rows.map Grid.ofRows
private theorem box27034_3_gram317_run0_eq : (box27034_3_gram315_right.bind (run row27034Orientation.signs 4 0x4296926442606420)) = box27034_3_gram317_run0 := by decide +kernel

private theorem box27034_3_gram317_run : box27034_3_gram315_right.bind (run row27034Orientation.signs 4 0x4296926442606420) = box27034_3_gram317_run0 :=
  box27034_3_gram317_run0_eq

def box27034_3_gram317 : Tree 12 := .close 4 0x4296926442606420
private theorem box27034_3_gram317_checked : box27034_3_gram317.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram315_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram317_run (by decide +kernel)

def box27034_3_gram315 : Tree 12 := .split 5 0x42604231421021b0b260 0 6 (181710956565044) box27034_3_gram316 box27034_3_gram317
private theorem box27034_3_gram315_checked : box27034_3_gram315.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram311_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram315_run box27034_3_gram315_left_eq box27034_3_gram315_right_eq box27034_3_gram316_checked box27034_3_gram317_checked

def box27034_3_gram311 : Tree 12 := .split 1 0x4296 0 11 (86271917279215) box27034_3_gram312 box27034_3_gram315
private theorem box27034_3_gram311_checked : box27034_3_gram311.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram303_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram311_run box27034_3_gram311_left_eq box27034_3_gram311_right_eq box27034_3_gram312_checked box27034_3_gram315_checked

def box27034_3_gram303 : Tree 12 := .split 1 0x6120 4 6 (-63937605559043) box27034_3_gram304 box27034_3_gram311
private theorem box27034_3_gram303_checked : box27034_3_gram303.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram293_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram303_run box27034_3_gram303_left_eq box27034_3_gram303_right_eq box27034_3_gram304_checked box27034_3_gram311_checked

def box27034_3_gram293 : Tree 12 := .split 2 0xb430b310 0 6 (158156286363844) box27034_3_gram294 box27034_3_gram303
private theorem box27034_3_gram293_checked : box27034_3_gram293.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram273_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram293_run box27034_3_gram293_left_eq box27034_3_gram293_right_eq box27034_3_gram294_checked box27034_3_gram303_checked

def box27034_3_gram273 : Tree 12 := .split 0 0x0 0 11 (62473175381809) box27034_3_gram274 box27034_3_gram293
theorem box27034_3_gram273_checked : box27034_3_gram273.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram195_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram273_run box27034_3_gram273_left_eq box27034_3_gram273_right_eq box27034_3_gram274_checked box27034_3_gram293_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
