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
private theorem box27034_10_gram303_run : box27034_10_gram223_right.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram223_right :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram223_right

private def box27034_10_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram223_right 0 0 0 11 (67181168561775) false).map Grid.toRows)
private def box27034_10_gram303_left : Option (Grid 12) := box27034_10_gram303_leftRows.map Grid.ofRows
private theorem box27034_10_gram303_left_eq : splitChild? row27034Orientation.signs box27034_10_gram223_right 0 0 0 11 (67181168561775) false = box27034_10_gram303_left := by decide +kernel

private def box27034_10_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram223_right 0 0 0 11 (67181168561775) true).map Grid.toRows)
private def box27034_10_gram303_right : Option (Grid 12) := box27034_10_gram303_rightRows.map Grid.ofRows
private theorem box27034_10_gram303_right_eq : splitChild? row27034Orientation.signs box27034_10_gram223_right 0 0 0 11 (67181168561775) true = box27034_10_gram303_right := by decide +kernel

private theorem box27034_10_gram304_run : box27034_10_gram303_left.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram303_left :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram303_left

private def box27034_10_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram303_left 0 0 0 6 (161990188302143) false).map Grid.toRows)
private def box27034_10_gram304_left : Option (Grid 12) := box27034_10_gram304_leftRows.map Grid.ofRows
private theorem box27034_10_gram304_left_eq : splitChild? row27034Orientation.signs box27034_10_gram303_left 0 0 0 6 (161990188302143) false = box27034_10_gram304_left := by decide +kernel

private def box27034_10_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram303_left 0 0 0 6 (161990188302143) true).map Grid.toRows)
private def box27034_10_gram304_right : Option (Grid 12) := box27034_10_gram304_rightRows.map Grid.ofRows
private theorem box27034_10_gram304_right_eq : splitChild? row27034Orientation.signs box27034_10_gram303_left 0 0 0 6 (161990188302143) true = box27034_10_gram304_right := by decide +kernel

private theorem box27034_10_gram305_run : box27034_10_gram304_left.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram304_left :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram304_left

private def box27034_10_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram304_left 0 0 4 6 (-70267208676881) false).map Grid.toRows)
private def box27034_10_gram305_left : Option (Grid 12) := box27034_10_gram305_leftRows.map Grid.ofRows
private theorem box27034_10_gram305_left_eq : splitChild? row27034Orientation.signs box27034_10_gram304_left 0 0 4 6 (-70267208676881) false = box27034_10_gram305_left := by decide +kernel

private def box27034_10_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram304_left 0 0 4 6 (-70267208676881) true).map Grid.toRows)
private def box27034_10_gram305_right : Option (Grid 12) := box27034_10_gram305_rightRows.map Grid.ofRows
private theorem box27034_10_gram305_right_eq : splitChild? row27034Orientation.signs box27034_10_gram304_left 0 0 4 6 (-70267208676881) true = box27034_10_gram305_right := by decide +kernel

private def box27034_10_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram305_left.bind (run row27034Orientation.signs 1 0x6140))).map Grid.toRows)
private def box27034_10_gram306_run0 : Option (Grid 12) := box27034_10_gram306_run0Rows.map Grid.ofRows
private theorem box27034_10_gram306_run0_eq : (box27034_10_gram305_left.bind (run row27034Orientation.signs 1 0x6140)) = box27034_10_gram306_run0 := by decide +kernel

private theorem box27034_10_gram306_run : box27034_10_gram305_left.bind (run row27034Orientation.signs 1 0x6140) = box27034_10_gram306_run0 :=
  box27034_10_gram306_run0_eq

private def box27034_10_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram306_run0 0 0 0 11 (43736083636275) false).map Grid.toRows)
private def box27034_10_gram306_left : Option (Grid 12) := box27034_10_gram306_leftRows.map Grid.ofRows
private theorem box27034_10_gram306_left_eq : splitChild? row27034Orientation.signs box27034_10_gram306_run0 0 0 0 11 (43736083636275) false = box27034_10_gram306_left := by decide +kernel

private def box27034_10_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram306_run0 0 0 0 11 (43736083636275) true).map Grid.toRows)
private def box27034_10_gram306_right : Option (Grid 12) := box27034_10_gram306_rightRows.map Grid.ofRows
private theorem box27034_10_gram306_right_eq : splitChild? row27034Orientation.signs box27034_10_gram306_run0 0 0 0 11 (43736083636275) true = box27034_10_gram306_right := by decide +kernel

private def box27034_10_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram306_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_10_gram307_run0 : Option (Grid 12) := box27034_10_gram307_run0Rows.map Grid.ofRows
private theorem box27034_10_gram307_run0_eq : (box27034_10_gram306_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_10_gram307_run0 := by decide +kernel

private theorem box27034_10_gram307_run : box27034_10_gram306_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_10_gram307_run0 :=
  box27034_10_gram307_run0_eq

private def box27034_10_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram307_run0 0 0 0 6 (139059443395827) false).map Grid.toRows)
private def box27034_10_gram307_left : Option (Grid 12) := box27034_10_gram307_leftRows.map Grid.ofRows
private theorem box27034_10_gram307_left_eq : splitChild? row27034Orientation.signs box27034_10_gram307_run0 0 0 0 6 (139059443395827) false = box27034_10_gram307_left := by decide +kernel

private def box27034_10_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram307_run0 0 0 0 6 (139059443395827) true).map Grid.toRows)
private def box27034_10_gram307_right : Option (Grid 12) := box27034_10_gram307_rightRows.map Grid.ofRows
private theorem box27034_10_gram307_right_eq : splitChild? row27034Orientation.signs box27034_10_gram307_run0 0 0 0 6 (139059443395827) true = box27034_10_gram307_right := by decide +kernel

private def box27034_10_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram307_left.bind (run row27034Orientation.signs 16 0x926492b3b96332b0b3406340b420642042969364926442b0b460b26063406310))).map Grid.toRows)
private def box27034_10_gram308_run0 : Option (Grid 12) := box27034_10_gram308_run0Rows.map Grid.ofRows
private theorem box27034_10_gram308_run0_eq : (box27034_10_gram307_left.bind (run row27034Orientation.signs 16 0x926492b3b96332b0b3406340b420642042969364926442b0b460b26063406310)) = box27034_10_gram308_run0 := by decide +kernel

private theorem box27034_10_gram308_run : box27034_10_gram307_left.bind (run row27034Orientation.signs 16 0x926492b3b96332b0b3406340b420642042969364926442b0b460b26063406310) = box27034_10_gram308_run0 :=
  box27034_10_gram308_run0_eq

def box27034_10_gram308 : Tree 12 := .close 16 0x926492b3b96332b0b3406340b420642042969364926442b0b460b26063406310
private theorem box27034_10_gram308_checked : box27034_10_gram308.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram307_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram308_run (by decide +kernel)

private def box27034_10_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram307_right.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260))).map Grid.toRows)
private def box27034_10_gram309_run0 : Option (Grid 12) := box27034_10_gram309_run0Rows.map Grid.ofRows
private theorem box27034_10_gram309_run0_eq : (box27034_10_gram307_right.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260)) = box27034_10_gram309_run0 := by decide +kernel

private theorem box27034_10_gram309_run : box27034_10_gram307_right.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260) = box27034_10_gram309_run0 :=
  box27034_10_gram309_run0_eq

def box27034_10_gram309 : Tree 12 := .close 6 0x64204296926442b0b460b260
private theorem box27034_10_gram309_checked : box27034_10_gram309.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram307_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram309_run (by decide +kernel)

def box27034_10_gram307 : Tree 12 := .split 1 0xb410 0 6 (139059443395827) box27034_10_gram308 box27034_10_gram309
private theorem box27034_10_gram307_checked : box27034_10_gram307.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram306_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram307_run box27034_10_gram307_left_eq box27034_10_gram307_right_eq box27034_10_gram308_checked box27034_10_gram309_checked

private def box27034_10_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram306_right.bind (run row27034Orientation.signs 2 0xb430b410))).map Grid.toRows)
private def box27034_10_gram310_run0 : Option (Grid 12) := box27034_10_gram310_run0Rows.map Grid.ofRows
private theorem box27034_10_gram310_run0_eq : (box27034_10_gram306_right.bind (run row27034Orientation.signs 2 0xb430b410)) = box27034_10_gram310_run0 := by decide +kernel

private theorem box27034_10_gram310_run : box27034_10_gram306_right.bind (run row27034Orientation.signs 2 0xb430b410) = box27034_10_gram310_run0 :=
  box27034_10_gram310_run0_eq

private def box27034_10_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram310_run0 0 0 0 6 (139059443395827) false).map Grid.toRows)
private def box27034_10_gram310_left : Option (Grid 12) := box27034_10_gram310_leftRows.map Grid.ofRows
private theorem box27034_10_gram310_left_eq : splitChild? row27034Orientation.signs box27034_10_gram310_run0 0 0 0 6 (139059443395827) false = box27034_10_gram310_left := by decide +kernel

private def box27034_10_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram310_run0 0 0 0 6 (139059443395827) true).map Grid.toRows)
private def box27034_10_gram310_right : Option (Grid 12) := box27034_10_gram310_rightRows.map Grid.ofRows
private theorem box27034_10_gram310_right_eq : splitChild? row27034Orientation.signs box27034_10_gram310_run0 0 0 0 6 (139059443395827) true = box27034_10_gram310_right := by decide +kernel

private def box27034_10_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram310_left.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260))).map Grid.toRows)
private def box27034_10_gram311_run0 : Option (Grid 12) := box27034_10_gram311_run0Rows.map Grid.ofRows
private theorem box27034_10_gram311_run0_eq : (box27034_10_gram310_left.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260)) = box27034_10_gram311_run0 := by decide +kernel

private theorem box27034_10_gram311_run : box27034_10_gram310_left.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260) = box27034_10_gram311_run0 :=
  box27034_10_gram311_run0_eq

def box27034_10_gram311 : Tree 12 := .close 6 0x64204296926442b0b460b260
private theorem box27034_10_gram311_checked : box27034_10_gram311.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram310_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram311_run (by decide +kernel)

private def box27034_10_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram310_right.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260))).map Grid.toRows)
private def box27034_10_gram312_run0 : Option (Grid 12) := box27034_10_gram312_run0Rows.map Grid.ofRows
private theorem box27034_10_gram312_run0_eq : (box27034_10_gram310_right.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260)) = box27034_10_gram312_run0 := by decide +kernel

private theorem box27034_10_gram312_run : box27034_10_gram310_right.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260) = box27034_10_gram312_run0 :=
  box27034_10_gram312_run0_eq

def box27034_10_gram312 : Tree 12 := .close 6 0x64204296926442b0b460b260
private theorem box27034_10_gram312_checked : box27034_10_gram312.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram310_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram312_run (by decide +kernel)

def box27034_10_gram310 : Tree 12 := .split 2 0xb430b410 0 6 (139059443395827) box27034_10_gram311 box27034_10_gram312
private theorem box27034_10_gram310_checked : box27034_10_gram310.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram306_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram310_run box27034_10_gram310_left_eq box27034_10_gram310_right_eq box27034_10_gram311_checked box27034_10_gram312_checked

def box27034_10_gram306 : Tree 12 := .split 1 0x6140 0 11 (43736083636275) box27034_10_gram307 box27034_10_gram310
private theorem box27034_10_gram306_checked : box27034_10_gram306.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram305_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram306_run box27034_10_gram306_left_eq box27034_10_gram306_right_eq box27034_10_gram307_checked box27034_10_gram310_checked

private theorem box27034_10_gram313_run : box27034_10_gram305_right.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram305_right :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram305_right

private def box27034_10_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram305_right 0 0 0 11 (43736083636275) false).map Grid.toRows)
private def box27034_10_gram313_left : Option (Grid 12) := box27034_10_gram313_leftRows.map Grid.ofRows
private theorem box27034_10_gram313_left_eq : splitChild? row27034Orientation.signs box27034_10_gram305_right 0 0 0 11 (43736083636275) false = box27034_10_gram313_left := by decide +kernel

private def box27034_10_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram305_right 0 0 0 11 (43736083636275) true).map Grid.toRows)
private def box27034_10_gram313_right : Option (Grid 12) := box27034_10_gram313_rightRows.map Grid.ofRows
private theorem box27034_10_gram313_right_eq : splitChild? row27034Orientation.signs box27034_10_gram305_right 0 0 0 11 (43736083636275) true = box27034_10_gram313_right := by decide +kernel

private def box27034_10_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram313_left.bind (run row27034Orientation.signs 5 0x50b1b430b130b410b310))).map Grid.toRows)
private def box27034_10_gram314_run0 : Option (Grid 12) := box27034_10_gram314_run0Rows.map Grid.ofRows
private theorem box27034_10_gram314_run0_eq : (box27034_10_gram313_left.bind (run row27034Orientation.signs 5 0x50b1b430b130b410b310)) = box27034_10_gram314_run0 := by decide +kernel

private theorem box27034_10_gram314_run : box27034_10_gram313_left.bind (run row27034Orientation.signs 5 0x50b1b430b130b410b310) = box27034_10_gram314_run0 :=
  box27034_10_gram314_run0_eq

private def box27034_10_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram314_run0 0 0 0 6 (139059443395827) false).map Grid.toRows)
private def box27034_10_gram314_left : Option (Grid 12) := box27034_10_gram314_leftRows.map Grid.ofRows
private theorem box27034_10_gram314_left_eq : splitChild? row27034Orientation.signs box27034_10_gram314_run0 0 0 0 6 (139059443395827) false = box27034_10_gram314_left := by decide +kernel

private def box27034_10_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram314_run0 0 0 0 6 (139059443395827) true).map Grid.toRows)
private def box27034_10_gram314_right : Option (Grid 12) := box27034_10_gram314_rightRows.map Grid.ofRows
private theorem box27034_10_gram314_right_eq : splitChild? row27034Orientation.signs box27034_10_gram314_run0 0 0 0 6 (139059443395827) true = box27034_10_gram314_right := by decide +kernel

private def box27034_10_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram314_left.bind (run row27034Orientation.signs 13 0xb05454b350b3b451504154b0b340b140546365b0b46063406310))).map Grid.toRows)
private def box27034_10_gram315_run0 : Option (Grid 12) := box27034_10_gram315_run0Rows.map Grid.ofRows
private theorem box27034_10_gram315_run0_eq : (box27034_10_gram314_left.bind (run row27034Orientation.signs 13 0xb05454b350b3b451504154b0b340b140546365b0b46063406310)) = box27034_10_gram315_run0 := by decide +kernel

private theorem box27034_10_gram315_run : box27034_10_gram314_left.bind (run row27034Orientation.signs 13 0xb05454b350b3b451504154b0b340b140546365b0b46063406310) = box27034_10_gram315_run0 :=
  box27034_10_gram315_run0_eq

def box27034_10_gram315 : Tree 12 := .close 13 0xb05454b350b3b451504154b0b340b140546365b0b46063406310
private theorem box27034_10_gram315_checked : box27034_10_gram315.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram314_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram315_run (by decide +kernel)

private def box27034_10_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram314_right.bind (run row27034Orientation.signs 18 0x429664b042b0b450504154b050b1b460b1609264b46361436340631042b0b26061406120))).map Grid.toRows)
private def box27034_10_gram316_run0 : Option (Grid 12) := box27034_10_gram316_run0Rows.map Grid.ofRows
private theorem box27034_10_gram316_run0_eq : (box27034_10_gram314_right.bind (run row27034Orientation.signs 18 0x429664b042b0b450504154b050b1b460b1609264b46361436340631042b0b26061406120)) = box27034_10_gram316_run0 := by decide +kernel

private theorem box27034_10_gram316_run : box27034_10_gram314_right.bind (run row27034Orientation.signs 18 0x429664b042b0b450504154b050b1b460b1609264b46361436340631042b0b26061406120) = box27034_10_gram316_run0 :=
  box27034_10_gram316_run0_eq

def box27034_10_gram316 : Tree 12 := .close 18 0x429664b042b0b450504154b050b1b460b1609264b46361436340631042b0b26061406120
private theorem box27034_10_gram316_checked : box27034_10_gram316.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram314_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram316_run (by decide +kernel)

def box27034_10_gram314 : Tree 12 := .split 5 0x50b1b430b130b410b310 0 6 (139059443395827) box27034_10_gram315 box27034_10_gram316
private theorem box27034_10_gram314_checked : box27034_10_gram314.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram313_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram314_run box27034_10_gram314_left_eq box27034_10_gram314_right_eq box27034_10_gram315_checked box27034_10_gram316_checked

private def box27034_10_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram313_right.bind (run row27034Orientation.signs 7 0x421021b0b260b430b130b410b310))).map Grid.toRows)
private def box27034_10_gram317_run0 : Option (Grid 12) := box27034_10_gram317_run0Rows.map Grid.ofRows
private theorem box27034_10_gram317_run0_eq : (box27034_10_gram313_right.bind (run row27034Orientation.signs 7 0x421021b0b260b430b130b410b310)) = box27034_10_gram317_run0 := by decide +kernel

private theorem box27034_10_gram317_run : box27034_10_gram313_right.bind (run row27034Orientation.signs 7 0x421021b0b260b430b130b410b310) = box27034_10_gram317_run0 :=
  box27034_10_gram317_run0_eq

private def box27034_10_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram317_run0 0 0 0 6 (139059443395827) false).map Grid.toRows)
private def box27034_10_gram317_left : Option (Grid 12) := box27034_10_gram317_leftRows.map Grid.ofRows
private theorem box27034_10_gram317_left_eq : splitChild? row27034Orientation.signs box27034_10_gram317_run0 0 0 0 6 (139059443395827) false = box27034_10_gram317_left := by decide +kernel

private def box27034_10_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram317_run0 0 0 0 6 (139059443395827) true).map Grid.toRows)
private def box27034_10_gram317_right : Option (Grid 12) := box27034_10_gram317_rightRows.map Grid.ofRows
private theorem box27034_10_gram317_right_eq : splitChild? row27034Orientation.signs box27034_10_gram317_run0 0 0 0 6 (139059443395827) true = box27034_10_gram317_right := by decide +kernel

private def box27034_10_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram317_left.bind (run row27034Orientation.signs 12 0xb094b9649064906264b0b4609264b46342b0b26063406310))).map Grid.toRows)
private def box27034_10_gram318_run0 : Option (Grid 12) := box27034_10_gram318_run0Rows.map Grid.ofRows
private theorem box27034_10_gram318_run0_eq : (box27034_10_gram317_left.bind (run row27034Orientation.signs 12 0xb094b9649064906264b0b4609264b46342b0b26063406310)) = box27034_10_gram318_run0 := by decide +kernel

private theorem box27034_10_gram318_run : box27034_10_gram317_left.bind (run row27034Orientation.signs 12 0xb094b9649064906264b0b4609264b46342b0b26063406310) = box27034_10_gram318_run0 :=
  box27034_10_gram318_run0_eq

def box27034_10_gram318 : Tree 12 := .close 12 0xb094b9649064906264b0b4609264b46342b0b26063406310
private theorem box27034_10_gram318_checked : box27034_10_gram318.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram317_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram318_run (by decide +kernel)

private def box27034_10_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram317_right.bind (run row27034Orientation.signs 17 0x64b0b45064204296926450b164b042b0b460b1606140b463614363406310b2606120))).map Grid.toRows)
private def box27034_10_gram319_run0 : Option (Grid 12) := box27034_10_gram319_run0Rows.map Grid.ofRows
private theorem box27034_10_gram319_run0_eq : (box27034_10_gram317_right.bind (run row27034Orientation.signs 17 0x64b0b45064204296926450b164b042b0b460b1606140b463614363406310b2606120)) = box27034_10_gram319_run0 := by decide +kernel

private theorem box27034_10_gram319_run : box27034_10_gram317_right.bind (run row27034Orientation.signs 17 0x64b0b45064204296926450b164b042b0b460b1606140b463614363406310b2606120) = box27034_10_gram319_run0 :=
  box27034_10_gram319_run0_eq

def box27034_10_gram319 : Tree 12 := .close 17 0x64b0b45064204296926450b164b042b0b460b1606140b463614363406310b2606120
private theorem box27034_10_gram319_checked : box27034_10_gram319.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram317_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram319_run (by decide +kernel)

def box27034_10_gram317 : Tree 12 := .split 7 0x421021b0b260b430b130b410b310 0 6 (139059443395827) box27034_10_gram318 box27034_10_gram319
private theorem box27034_10_gram317_checked : box27034_10_gram317.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram313_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram317_run box27034_10_gram317_left_eq box27034_10_gram317_right_eq box27034_10_gram318_checked box27034_10_gram319_checked

def box27034_10_gram313 : Tree 12 := .split 0 0x0 0 11 (43736083636275) box27034_10_gram314 box27034_10_gram317
private theorem box27034_10_gram313_checked : box27034_10_gram313.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram305_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram313_run box27034_10_gram313_left_eq box27034_10_gram313_right_eq box27034_10_gram314_checked box27034_10_gram317_checked

def box27034_10_gram305 : Tree 12 := .split 0 0x0 4 6 (-70267208676881) box27034_10_gram306 box27034_10_gram313
private theorem box27034_10_gram305_checked : box27034_10_gram305.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram304_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram305_run box27034_10_gram305_left_eq box27034_10_gram305_right_eq box27034_10_gram306_checked box27034_10_gram313_checked

private def box27034_10_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram304_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_10_gram320_run0 : Option (Grid 12) := box27034_10_gram320_run0Rows.map Grid.ofRows
private theorem box27034_10_gram320_run0_eq : (box27034_10_gram304_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_10_gram320_run0 := by decide +kernel

private theorem box27034_10_gram320_run : box27034_10_gram304_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_10_gram320_run0 :=
  box27034_10_gram320_run0_eq

private def box27034_10_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram320_run0 0 0 4 6 (-70267208676881) false).map Grid.toRows)
private def box27034_10_gram320_left : Option (Grid 12) := box27034_10_gram320_leftRows.map Grid.ofRows
private theorem box27034_10_gram320_left_eq : splitChild? row27034Orientation.signs box27034_10_gram320_run0 0 0 4 6 (-70267208676881) false = box27034_10_gram320_left := by decide +kernel

private def box27034_10_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram320_run0 0 0 4 6 (-70267208676881) true).map Grid.toRows)
private def box27034_10_gram320_right : Option (Grid 12) := box27034_10_gram320_rightRows.map Grid.ofRows
private theorem box27034_10_gram320_right_eq : splitChild? row27034Orientation.signs box27034_10_gram320_run0 0 0 4 6 (-70267208676881) true = box27034_10_gram320_right := by decide +kernel

private def box27034_10_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram320_left.bind (run row27034Orientation.signs 2 0x42966140))).map Grid.toRows)
private def box27034_10_gram321_run0 : Option (Grid 12) := box27034_10_gram321_run0Rows.map Grid.ofRows
private theorem box27034_10_gram321_run0_eq : (box27034_10_gram320_left.bind (run row27034Orientation.signs 2 0x42966140)) = box27034_10_gram321_run0 := by decide +kernel

private theorem box27034_10_gram321_run : box27034_10_gram320_left.bind (run row27034Orientation.signs 2 0x42966140) = box27034_10_gram321_run0 :=
  box27034_10_gram321_run0_eq

private def box27034_10_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram321_run0 0 0 0 6 (184920933208458) false).map Grid.toRows)
private def box27034_10_gram321_left : Option (Grid 12) := box27034_10_gram321_leftRows.map Grid.ofRows
private theorem box27034_10_gram321_left_eq : splitChild? row27034Orientation.signs box27034_10_gram321_run0 0 0 0 6 (184920933208458) false = box27034_10_gram321_left := by decide +kernel

private def box27034_10_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram321_run0 0 0 0 6 (184920933208458) true).map Grid.toRows)
private def box27034_10_gram321_right : Option (Grid 12) := box27034_10_gram321_rightRows.map Grid.ofRows
private theorem box27034_10_gram321_right_eq : splitChild? row27034Orientation.signs box27034_10_gram321_run0 0 0 0 6 (184920933208458) true = box27034_10_gram321_right := by decide +kernel

private def box27034_10_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram321_left.bind (run row27034Orientation.signs 6 0x42b0b2604210216061406310))).map Grid.toRows)
private def box27034_10_gram322_run0 : Option (Grid 12) := box27034_10_gram322_run0Rows.map Grid.ofRows
private theorem box27034_10_gram322_run0_eq : (box27034_10_gram321_left.bind (run row27034Orientation.signs 6 0x42b0b2604210216061406310)) = box27034_10_gram322_run0 := by decide +kernel

private theorem box27034_10_gram322_run : box27034_10_gram321_left.bind (run row27034Orientation.signs 6 0x42b0b2604210216061406310) = box27034_10_gram322_run0 :=
  box27034_10_gram322_run0_eq

private def box27034_10_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram322_run0 0 0 4 6 (-93197953583197) false).map Grid.toRows)
private def box27034_10_gram322_left : Option (Grid 12) := box27034_10_gram322_leftRows.map Grid.ofRows
private theorem box27034_10_gram322_left_eq : splitChild? row27034Orientation.signs box27034_10_gram322_run0 0 0 4 6 (-93197953583197) false = box27034_10_gram322_left := by decide +kernel

private def box27034_10_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram322_run0 0 0 4 6 (-93197953583197) true).map Grid.toRows)
private def box27034_10_gram322_right : Option (Grid 12) := box27034_10_gram322_rightRows.map Grid.ofRows
private theorem box27034_10_gram322_right_eq : splitChild? row27034Orientation.signs box27034_10_gram322_run0 0 0 4 6 (-93197953583197) true = box27034_10_gram322_right := by decide +kernel

private def box27034_10_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram322_left.bind (run row27034Orientation.signs 7 0x4296923132109364916442606340))).map Grid.toRows)
private def box27034_10_gram323_run0 : Option (Grid 12) := box27034_10_gram323_run0Rows.map Grid.ofRows
private theorem box27034_10_gram323_run0_eq : (box27034_10_gram322_left.bind (run row27034Orientation.signs 7 0x4296923132109364916442606340)) = box27034_10_gram323_run0 := by decide +kernel

private theorem box27034_10_gram323_run : box27034_10_gram322_left.bind (run row27034Orientation.signs 7 0x4296923132109364916442606340) = box27034_10_gram323_run0 :=
  box27034_10_gram323_run0_eq

def box27034_10_gram323 : Tree 12 := .close 7 0x4296923132109364916442606340
private theorem box27034_10_gram323_checked : box27034_10_gram323.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram322_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram323_run (by decide +kernel)

private def box27034_10_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram322_right.bind (run row27034Orientation.signs 3 0x429692644260))).map Grid.toRows)
private def box27034_10_gram324_run0 : Option (Grid 12) := box27034_10_gram324_run0Rows.map Grid.ofRows
private theorem box27034_10_gram324_run0_eq : (box27034_10_gram322_right.bind (run row27034Orientation.signs 3 0x429692644260)) = box27034_10_gram324_run0 := by decide +kernel

private theorem box27034_10_gram324_run : box27034_10_gram322_right.bind (run row27034Orientation.signs 3 0x429692644260) = box27034_10_gram324_run0 :=
  box27034_10_gram324_run0_eq

def box27034_10_gram324 : Tree 12 := .close 3 0x429692644260
private theorem box27034_10_gram324_checked : box27034_10_gram324.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram322_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram324_run (by decide +kernel)

def box27034_10_gram322 : Tree 12 := .split 6 0x42b0b2604210216061406310 4 6 (-93197953583197) box27034_10_gram323 box27034_10_gram324
private theorem box27034_10_gram322_checked : box27034_10_gram322.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram321_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram322_run box27034_10_gram322_left_eq box27034_10_gram322_right_eq box27034_10_gram323_checked box27034_10_gram324_checked

private def box27034_10_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram321_right.bind (run row27034Orientation.signs 23 0x429692b3b963b94242b0b460b2606340b410b3103210936460b2b062b260216063406140631060b2b062b2606120))).map Grid.toRows)
private def box27034_10_gram325_run0 : Option (Grid 12) := box27034_10_gram325_run0Rows.map Grid.ofRows
private theorem box27034_10_gram325_run0_eq : (box27034_10_gram321_right.bind (run row27034Orientation.signs 23 0x429692b3b963b94242b0b460b2606340b410b3103210936460b2b062b260216063406140631060b2b062b2606120)) = box27034_10_gram325_run0 := by decide +kernel

private theorem box27034_10_gram325_run : box27034_10_gram321_right.bind (run row27034Orientation.signs 23 0x429692b3b963b94242b0b460b2606340b410b3103210936460b2b062b260216063406140631060b2b062b2606120) = box27034_10_gram325_run0 :=
  box27034_10_gram325_run0_eq

def box27034_10_gram325 : Tree 12 := .close 23 0x429692b3b963b94242b0b460b2606340b410b3103210936460b2b062b260216063406140631060b2b062b2606120
private theorem box27034_10_gram325_checked : box27034_10_gram325.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram321_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram325_run (by decide +kernel)

def box27034_10_gram321 : Tree 12 := .split 2 0x42966140 0 6 (184920933208458) box27034_10_gram322 box27034_10_gram325
private theorem box27034_10_gram321_checked : box27034_10_gram321.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram320_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram321_run box27034_10_gram321_left_eq box27034_10_gram321_right_eq box27034_10_gram322_checked box27034_10_gram325_checked

private theorem box27034_10_gram326_run : box27034_10_gram320_right.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram320_right :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram320_right

private def box27034_10_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram320_right 0 0 0 6 (184920933208458) false).map Grid.toRows)
private def box27034_10_gram326_left : Option (Grid 12) := box27034_10_gram326_leftRows.map Grid.ofRows
private theorem box27034_10_gram326_left_eq : splitChild? row27034Orientation.signs box27034_10_gram320_right 0 0 0 6 (184920933208458) false = box27034_10_gram326_left := by decide +kernel

private def box27034_10_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram320_right 0 0 0 6 (184920933208458) true).map Grid.toRows)
private def box27034_10_gram326_right : Option (Grid 12) := box27034_10_gram326_rightRows.map Grid.ofRows
private theorem box27034_10_gram326_right_eq : splitChild? row27034Orientation.signs box27034_10_gram320_right 0 0 0 6 (184920933208458) true = box27034_10_gram326_right := by decide +kernel

private def box27034_10_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram326_left.bind (run row27034Orientation.signs 9 0x42b0b260b430b4104210b062b26021606140))).map Grid.toRows)
private def box27034_10_gram327_run0 : Option (Grid 12) := box27034_10_gram327_run0Rows.map Grid.ofRows
private theorem box27034_10_gram327_run0_eq : (box27034_10_gram326_left.bind (run row27034Orientation.signs 9 0x42b0b260b430b4104210b062b26021606140)) = box27034_10_gram327_run0 := by decide +kernel

private theorem box27034_10_gram327_run : box27034_10_gram326_left.bind (run row27034Orientation.signs 9 0x42b0b260b430b4104210b062b26021606140) = box27034_10_gram327_run0 :=
  box27034_10_gram327_run0_eq

private def box27034_10_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram327_run0 0 0 4 6 (-47336463770566) false).map Grid.toRows)
private def box27034_10_gram327_left : Option (Grid 12) := box27034_10_gram327_leftRows.map Grid.ofRows
private theorem box27034_10_gram327_left_eq : splitChild? row27034Orientation.signs box27034_10_gram327_run0 0 0 4 6 (-47336463770566) false = box27034_10_gram327_left := by decide +kernel

private def box27034_10_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram327_run0 0 0 4 6 (-47336463770566) true).map Grid.toRows)
private def box27034_10_gram327_right : Option (Grid 12) := box27034_10_gram327_rightRows.map Grid.ofRows
private theorem box27034_10_gram327_right_eq : splitChild? row27034Orientation.signs box27034_10_gram327_run0 0 0 4 6 (-47336463770566) true = box27034_10_gram327_right := by decide +kernel

private def box27034_10_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram327_left.bind (run row27034Orientation.signs 3 0x429692644260))).map Grid.toRows)
private def box27034_10_gram328_run0 : Option (Grid 12) := box27034_10_gram328_run0Rows.map Grid.ofRows
private theorem box27034_10_gram328_run0_eq : (box27034_10_gram327_left.bind (run row27034Orientation.signs 3 0x429692644260)) = box27034_10_gram328_run0 := by decide +kernel

private theorem box27034_10_gram328_run : box27034_10_gram327_left.bind (run row27034Orientation.signs 3 0x429692644260) = box27034_10_gram328_run0 :=
  box27034_10_gram328_run0_eq

def box27034_10_gram328 : Tree 12 := .close 3 0x429692644260
private theorem box27034_10_gram328_checked : box27034_10_gram328.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram327_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram328_run (by decide +kernel)

private def box27034_10_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram327_right.bind (run row27034Orientation.signs 2 0x64204296))).map Grid.toRows)
private def box27034_10_gram329_run0 : Option (Grid 12) := box27034_10_gram329_run0Rows.map Grid.ofRows
private theorem box27034_10_gram329_run0_eq : (box27034_10_gram327_right.bind (run row27034Orientation.signs 2 0x64204296)) = box27034_10_gram329_run0 := by decide +kernel

private theorem box27034_10_gram329_run : box27034_10_gram327_right.bind (run row27034Orientation.signs 2 0x64204296) = box27034_10_gram329_run0 :=
  box27034_10_gram329_run0_eq

def box27034_10_gram329 : Tree 12 := .close 2 0x64204296
private theorem box27034_10_gram329_checked : box27034_10_gram329.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram327_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram329_run (by decide +kernel)

def box27034_10_gram327 : Tree 12 := .split 9 0x42b0b260b430b4104210b062b26021606140 4 6 (-47336463770566) box27034_10_gram328 box27034_10_gram329
private theorem box27034_10_gram327_checked : box27034_10_gram327.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram326_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram327_run box27034_10_gram327_left_eq box27034_10_gram327_right_eq box27034_10_gram328_checked box27034_10_gram329_checked

private def box27034_10_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram326_right.bind (run row27034Orientation.signs 20 0x3194936232b0b3406310926460b2b06242b0b460b2606140b41060b2b062b26060b2b062b2606120))).map Grid.toRows)
private def box27034_10_gram330_run0 : Option (Grid 12) := box27034_10_gram330_run0Rows.map Grid.ofRows
private theorem box27034_10_gram330_run0_eq : (box27034_10_gram326_right.bind (run row27034Orientation.signs 20 0x3194936232b0b3406310926460b2b06242b0b460b2606140b41060b2b062b26060b2b062b2606120)) = box27034_10_gram330_run0 := by decide +kernel

private theorem box27034_10_gram330_run : box27034_10_gram326_right.bind (run row27034Orientation.signs 20 0x3194936232b0b3406310926460b2b06242b0b460b2606140b41060b2b062b26060b2b062b2606120) = box27034_10_gram330_run0 :=
  box27034_10_gram330_run0_eq

def box27034_10_gram330 : Tree 12 := .close 20 0x3194936232b0b3406310926460b2b06242b0b460b2606140b41060b2b062b26060b2b062b2606120
private theorem box27034_10_gram330_checked : box27034_10_gram330.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram326_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram330_run (by decide +kernel)

def box27034_10_gram326 : Tree 12 := .split 0 0x0 0 6 (184920933208458) box27034_10_gram327 box27034_10_gram330
private theorem box27034_10_gram326_checked : box27034_10_gram326.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram320_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram326_run box27034_10_gram326_left_eq box27034_10_gram326_right_eq box27034_10_gram327_checked box27034_10_gram330_checked

def box27034_10_gram320 : Tree 12 := .split 1 0x6120 4 6 (-70267208676881) box27034_10_gram321 box27034_10_gram326
private theorem box27034_10_gram320_checked : box27034_10_gram320.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram304_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram320_run box27034_10_gram320_left_eq box27034_10_gram320_right_eq box27034_10_gram321_checked box27034_10_gram326_checked

def box27034_10_gram304 : Tree 12 := .split 0 0x0 0 6 (161990188302143) box27034_10_gram305 box27034_10_gram320
private theorem box27034_10_gram304_checked : box27034_10_gram304.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram303_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram304_run box27034_10_gram304_left_eq box27034_10_gram304_right_eq box27034_10_gram305_checked box27034_10_gram320_checked

private theorem box27034_10_gram331_run : box27034_10_gram303_right.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram303_right :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram303_right

private def box27034_10_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram303_right 0 0 0 6 (161990188302143) false).map Grid.toRows)
private def box27034_10_gram331_left : Option (Grid 12) := box27034_10_gram331_leftRows.map Grid.ofRows
private theorem box27034_10_gram331_left_eq : splitChild? row27034Orientation.signs box27034_10_gram303_right 0 0 0 6 (161990188302143) false = box27034_10_gram331_left := by decide +kernel

private def box27034_10_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram303_right 0 0 0 6 (161990188302143) true).map Grid.toRows)
private def box27034_10_gram331_right : Option (Grid 12) := box27034_10_gram331_rightRows.map Grid.ofRows
private theorem box27034_10_gram331_right_eq : splitChild? row27034Orientation.signs box27034_10_gram303_right 0 0 0 6 (161990188302143) true = box27034_10_gram331_right := by decide +kernel

private theorem box27034_10_gram332_run : box27034_10_gram331_left.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram331_left :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram331_left

private def box27034_10_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram331_left 0 0 4 6 (-70267208676881) false).map Grid.toRows)
private def box27034_10_gram332_left : Option (Grid 12) := box27034_10_gram332_leftRows.map Grid.ofRows
private theorem box27034_10_gram332_left_eq : splitChild? row27034Orientation.signs box27034_10_gram331_left 0 0 4 6 (-70267208676881) false = box27034_10_gram332_left := by decide +kernel

private def box27034_10_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram331_left 0 0 4 6 (-70267208676881) true).map Grid.toRows)
private def box27034_10_gram332_right : Option (Grid 12) := box27034_10_gram332_rightRows.map Grid.ofRows
private theorem box27034_10_gram332_right_eq : splitChild? row27034Orientation.signs box27034_10_gram331_left 0 0 4 6 (-70267208676881) true = box27034_10_gram332_right := by decide +kernel

private def box27034_10_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram332_left.bind (run row27034Orientation.signs 1 0x6140))).map Grid.toRows)
private def box27034_10_gram333_run0 : Option (Grid 12) := box27034_10_gram333_run0Rows.map Grid.ofRows
private theorem box27034_10_gram333_run0_eq : (box27034_10_gram332_left.bind (run row27034Orientation.signs 1 0x6140)) = box27034_10_gram333_run0 := by decide +kernel

private theorem box27034_10_gram333_run : box27034_10_gram332_left.bind (run row27034Orientation.signs 1 0x6140) = box27034_10_gram333_run0 :=
  box27034_10_gram333_run0_eq

private def box27034_10_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram333_run0 0 0 0 11 (90626253487275) false).map Grid.toRows)
private def box27034_10_gram333_left : Option (Grid 12) := box27034_10_gram333_leftRows.map Grid.ofRows
private theorem box27034_10_gram333_left_eq : splitChild? row27034Orientation.signs box27034_10_gram333_run0 0 0 0 11 (90626253487275) false = box27034_10_gram333_left := by decide +kernel

private def box27034_10_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram333_run0 0 0 0 11 (90626253487275) true).map Grid.toRows)
private def box27034_10_gram333_right : Option (Grid 12) := box27034_10_gram333_rightRows.map Grid.ofRows
private theorem box27034_10_gram333_right_eq : splitChild? row27034Orientation.signs box27034_10_gram333_run0 0 0 0 11 (90626253487275) true = box27034_10_gram333_right := by decide +kernel

private def box27034_10_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram333_left.bind (run row27034Orientation.signs 2 0xb430b310))).map Grid.toRows)
private def box27034_10_gram334_run0 : Option (Grid 12) := box27034_10_gram334_run0Rows.map Grid.ofRows
private theorem box27034_10_gram334_run0_eq : (box27034_10_gram333_left.bind (run row27034Orientation.signs 2 0xb430b310)) = box27034_10_gram334_run0 := by decide +kernel

private theorem box27034_10_gram334_run : box27034_10_gram333_left.bind (run row27034Orientation.signs 2 0xb430b310) = box27034_10_gram334_run0 :=
  box27034_10_gram334_run0_eq

private def box27034_10_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram334_run0 0 0 0 6 (139059443395827) false).map Grid.toRows)
private def box27034_10_gram334_left : Option (Grid 12) := box27034_10_gram334_leftRows.map Grid.ofRows
private theorem box27034_10_gram334_left_eq : splitChild? row27034Orientation.signs box27034_10_gram334_run0 0 0 0 6 (139059443395827) false = box27034_10_gram334_left := by decide +kernel

private def box27034_10_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram334_run0 0 0 0 6 (139059443395827) true).map Grid.toRows)
private def box27034_10_gram334_right : Option (Grid 12) := box27034_10_gram334_rightRows.map Grid.ofRows
private theorem box27034_10_gram334_right_eq : splitChild? row27034Orientation.signs box27034_10_gram334_run0 0 0 0 6 (139059443395827) true = box27034_10_gram334_right := by decide +kernel

private def box27034_10_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram334_left.bind (run row27034Orientation.signs 17 0x429692b3b963b34142b0b460b160b140614032109364b463614321b0b26063406310))).map Grid.toRows)
private def box27034_10_gram335_run0 : Option (Grid 12) := box27034_10_gram335_run0Rows.map Grid.ofRows
private theorem box27034_10_gram335_run0_eq : (box27034_10_gram334_left.bind (run row27034Orientation.signs 17 0x429692b3b963b34142b0b460b160b140614032109364b463614321b0b26063406310)) = box27034_10_gram335_run0 := by decide +kernel

private theorem box27034_10_gram335_run : box27034_10_gram334_left.bind (run row27034Orientation.signs 17 0x429692b3b963b34142b0b460b160b140614032109364b463614321b0b26063406310) = box27034_10_gram335_run0 :=
  box27034_10_gram335_run0_eq

def box27034_10_gram335 : Tree 12 := .close 17 0x429692b3b963b34142b0b460b160b140614032109364b463614321b0b26063406310
private theorem box27034_10_gram335_checked : box27034_10_gram335.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram334_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram335_run (by decide +kernel)

private def box27034_10_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram334_right.bind (run row27034Orientation.signs 9 0x4296926442b0b460b46363406310b2606120))).map Grid.toRows)
private def box27034_10_gram336_run0 : Option (Grid 12) := box27034_10_gram336_run0Rows.map Grid.ofRows
private theorem box27034_10_gram336_run0_eq : (box27034_10_gram334_right.bind (run row27034Orientation.signs 9 0x4296926442b0b460b46363406310b2606120)) = box27034_10_gram336_run0 := by decide +kernel

private theorem box27034_10_gram336_run : box27034_10_gram334_right.bind (run row27034Orientation.signs 9 0x4296926442b0b460b46363406310b2606120) = box27034_10_gram336_run0 :=
  box27034_10_gram336_run0_eq

def box27034_10_gram336 : Tree 12 := .close 9 0x4296926442b0b460b46363406310b2606120
private theorem box27034_10_gram336_checked : box27034_10_gram336.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram334_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram336_run (by decide +kernel)

def box27034_10_gram334 : Tree 12 := .split 2 0xb430b310 0 6 (139059443395827) box27034_10_gram335 box27034_10_gram336
private theorem box27034_10_gram334_checked : box27034_10_gram334.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram333_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram334_run box27034_10_gram334_left_eq box27034_10_gram334_right_eq box27034_10_gram335_checked box27034_10_gram336_checked

private def box27034_10_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram333_right.bind (run row27034Orientation.signs 2 0xb430b310))).map Grid.toRows)
private def box27034_10_gram337_run0 : Option (Grid 12) := box27034_10_gram337_run0Rows.map Grid.ofRows
private theorem box27034_10_gram337_run0_eq : (box27034_10_gram333_right.bind (run row27034Orientation.signs 2 0xb430b310)) = box27034_10_gram337_run0 := by decide +kernel

private theorem box27034_10_gram337_run : box27034_10_gram333_right.bind (run row27034Orientation.signs 2 0xb430b310) = box27034_10_gram337_run0 :=
  box27034_10_gram337_run0_eq

private def box27034_10_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram337_run0 0 0 0 6 (139059443395827) false).map Grid.toRows)
private def box27034_10_gram337_left : Option (Grid 12) := box27034_10_gram337_leftRows.map Grid.ofRows
private theorem box27034_10_gram337_left_eq : splitChild? row27034Orientation.signs box27034_10_gram337_run0 0 0 0 6 (139059443395827) false = box27034_10_gram337_left := by decide +kernel

private def box27034_10_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram337_run0 0 0 0 6 (139059443395827) true).map Grid.toRows)
private def box27034_10_gram337_right : Option (Grid 12) := box27034_10_gram337_rightRows.map Grid.ofRows
private theorem box27034_10_gram337_right_eq : splitChild? row27034Orientation.signs box27034_10_gram337_run0 0 0 0 6 (139059443395827) true = box27034_10_gram337_right := by decide +kernel

private def box27034_10_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram337_left.bind (run row27034Orientation.signs 4 0xb064b46363406310))).map Grid.toRows)
private def box27034_10_gram338_run0 : Option (Grid 12) := box27034_10_gram338_run0Rows.map Grid.ofRows
private theorem box27034_10_gram338_run0_eq : (box27034_10_gram337_left.bind (run row27034Orientation.signs 4 0xb064b46363406310)) = box27034_10_gram338_run0 := by decide +kernel

private theorem box27034_10_gram338_run : box27034_10_gram337_left.bind (run row27034Orientation.signs 4 0xb064b46363406310) = box27034_10_gram338_run0 :=
  box27034_10_gram338_run0_eq

def box27034_10_gram338 : Tree 12 := .close 4 0xb064b46363406310
private theorem box27034_10_gram338_checked : box27034_10_gram338.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram337_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram338_run (by decide +kernel)

private def box27034_10_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram337_right.bind (run row27034Orientation.signs 18 0x209692b490b4b96492b3b96364b042b0b4609364b46363406310321090b621b0b2606120))).map Grid.toRows)
private def box27034_10_gram339_run0 : Option (Grid 12) := box27034_10_gram339_run0Rows.map Grid.ofRows
private theorem box27034_10_gram339_run0_eq : (box27034_10_gram337_right.bind (run row27034Orientation.signs 18 0x209692b490b4b96492b3b96364b042b0b4609364b46363406310321090b621b0b2606120)) = box27034_10_gram339_run0 := by decide +kernel

private theorem box27034_10_gram339_run : box27034_10_gram337_right.bind (run row27034Orientation.signs 18 0x209692b490b4b96492b3b96364b042b0b4609364b46363406310321090b621b0b2606120) = box27034_10_gram339_run0 :=
  box27034_10_gram339_run0_eq

def box27034_10_gram339 : Tree 12 := .close 18 0x209692b490b4b96492b3b96364b042b0b4609364b46363406310321090b621b0b2606120
private theorem box27034_10_gram339_checked : box27034_10_gram339.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram337_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram339_run (by decide +kernel)

def box27034_10_gram337 : Tree 12 := .split 2 0xb430b310 0 6 (139059443395827) box27034_10_gram338 box27034_10_gram339
private theorem box27034_10_gram337_checked : box27034_10_gram337.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram333_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram337_run box27034_10_gram337_left_eq box27034_10_gram337_right_eq box27034_10_gram338_checked box27034_10_gram339_checked

def box27034_10_gram333 : Tree 12 := .split 1 0x6140 0 11 (90626253487275) box27034_10_gram334 box27034_10_gram337
private theorem box27034_10_gram333_checked : box27034_10_gram333.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram332_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram333_run box27034_10_gram333_left_eq box27034_10_gram333_right_eq box27034_10_gram334_checked box27034_10_gram337_checked

private theorem box27034_10_gram340_run : box27034_10_gram332_right.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram332_right :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram332_right

private def box27034_10_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram332_right 0 0 0 11 (90626253487275) false).map Grid.toRows)
private def box27034_10_gram340_left : Option (Grid 12) := box27034_10_gram340_leftRows.map Grid.ofRows
private theorem box27034_10_gram340_left_eq : splitChild? row27034Orientation.signs box27034_10_gram332_right 0 0 0 11 (90626253487275) false = box27034_10_gram340_left := by decide +kernel

private def box27034_10_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram332_right 0 0 0 11 (90626253487275) true).map Grid.toRows)
private def box27034_10_gram340_right : Option (Grid 12) := box27034_10_gram340_rightRows.map Grid.ofRows
private theorem box27034_10_gram340_right_eq : splitChild? row27034Orientation.signs box27034_10_gram332_right 0 0 0 11 (90626253487275) true = box27034_10_gram340_right := by decide +kernel

private def box27034_10_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram340_left.bind (run row27034Orientation.signs 3 0xb430b410b310))).map Grid.toRows)
private def box27034_10_gram341_run0 : Option (Grid 12) := box27034_10_gram341_run0Rows.map Grid.ofRows
private theorem box27034_10_gram341_run0_eq : (box27034_10_gram340_left.bind (run row27034Orientation.signs 3 0xb430b410b310)) = box27034_10_gram341_run0 := by decide +kernel

private theorem box27034_10_gram341_run : box27034_10_gram340_left.bind (run row27034Orientation.signs 3 0xb430b410b310) = box27034_10_gram341_run0 :=
  box27034_10_gram341_run0_eq

private def box27034_10_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram341_run0 0 0 0 6 (139059443395827) false).map Grid.toRows)
private def box27034_10_gram341_left : Option (Grid 12) := box27034_10_gram341_leftRows.map Grid.ofRows
private theorem box27034_10_gram341_left_eq : splitChild? row27034Orientation.signs box27034_10_gram341_run0 0 0 0 6 (139059443395827) false = box27034_10_gram341_left := by decide +kernel

private def box27034_10_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram341_run0 0 0 0 6 (139059443395827) true).map Grid.toRows)
private def box27034_10_gram341_right : Option (Grid 12) := box27034_10_gram341_rightRows.map Grid.ofRows
private theorem box27034_10_gram341_right_eq : splitChild? row27034Orientation.signs box27034_10_gram341_run0 0 0 0 6 (139059443395827) true = box27034_10_gram341_right := by decide +kernel

private def box27034_10_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram341_left.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_10_gram342_run0 : Option (Grid 12) := box27034_10_gram342_run0Rows.map Grid.ofRows
private theorem box27034_10_gram342_run0_eq : (box27034_10_gram341_left.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_10_gram342_run0 := by decide +kernel

private theorem box27034_10_gram342_run : box27034_10_gram341_left.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_10_gram342_run0 :=
  box27034_10_gram342_run0_eq

def box27034_10_gram342 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_10_gram342_checked : box27034_10_gram342.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram341_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram342_run (by decide +kernel)

private def box27034_10_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram341_right.bind (run row27034Orientation.signs 5 0xb064b463634063106120))).map Grid.toRows)
private def box27034_10_gram343_run0 : Option (Grid 12) := box27034_10_gram343_run0Rows.map Grid.ofRows
private theorem box27034_10_gram343_run0_eq : (box27034_10_gram341_right.bind (run row27034Orientation.signs 5 0xb064b463634063106120)) = box27034_10_gram343_run0 := by decide +kernel

private theorem box27034_10_gram343_run : box27034_10_gram341_right.bind (run row27034Orientation.signs 5 0xb064b463634063106120) = box27034_10_gram343_run0 :=
  box27034_10_gram343_run0_eq

def box27034_10_gram343 : Tree 12 := .close 5 0xb064b463634063106120
private theorem box27034_10_gram343_checked : box27034_10_gram343.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram341_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram343_run (by decide +kernel)

def box27034_10_gram341 : Tree 12 := .split 3 0xb430b410b310 0 6 (139059443395827) box27034_10_gram342 box27034_10_gram343
private theorem box27034_10_gram341_checked : box27034_10_gram341.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram340_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram341_run box27034_10_gram341_left_eq box27034_10_gram341_right_eq box27034_10_gram342_checked box27034_10_gram343_checked

private def box27034_10_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram340_right.bind (run row27034Orientation.signs 8 0x6420421042b621b0b460b260b430b130))).map Grid.toRows)
private def box27034_10_gram344_run0 : Option (Grid 12) := box27034_10_gram344_run0Rows.map Grid.ofRows
private theorem box27034_10_gram344_run0_eq : (box27034_10_gram340_right.bind (run row27034Orientation.signs 8 0x6420421042b621b0b460b260b430b130)) = box27034_10_gram344_run0 := by decide +kernel

private theorem box27034_10_gram344_run : box27034_10_gram340_right.bind (run row27034Orientation.signs 8 0x6420421042b621b0b460b260b430b130) = box27034_10_gram344_run0 :=
  box27034_10_gram344_run0_eq

def box27034_10_gram344 : Tree 12 := .close 8 0x6420421042b621b0b460b260b430b130
private theorem box27034_10_gram344_checked : box27034_10_gram344.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram340_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram344_run (by decide +kernel)

def box27034_10_gram340 : Tree 12 := .split 0 0x0 0 11 (90626253487275) box27034_10_gram341 box27034_10_gram344
private theorem box27034_10_gram340_checked : box27034_10_gram340.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram332_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram340_run box27034_10_gram340_left_eq box27034_10_gram340_right_eq box27034_10_gram341_checked box27034_10_gram344_checked

def box27034_10_gram332 : Tree 12 := .split 0 0x0 4 6 (-70267208676881) box27034_10_gram333 box27034_10_gram340
private theorem box27034_10_gram332_checked : box27034_10_gram332.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram331_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram332_run box27034_10_gram332_left_eq box27034_10_gram332_right_eq box27034_10_gram333_checked box27034_10_gram340_checked

private def box27034_10_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram331_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_10_gram345_run0 : Option (Grid 12) := box27034_10_gram345_run0Rows.map Grid.ofRows
private theorem box27034_10_gram345_run0_eq : (box27034_10_gram331_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_10_gram345_run0 := by decide +kernel

private theorem box27034_10_gram345_run : box27034_10_gram331_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_10_gram345_run0 :=
  box27034_10_gram345_run0_eq

private def box27034_10_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram345_run0 0 0 4 6 (-70267208676881) false).map Grid.toRows)
private def box27034_10_gram345_left : Option (Grid 12) := box27034_10_gram345_leftRows.map Grid.ofRows
private theorem box27034_10_gram345_left_eq : splitChild? row27034Orientation.signs box27034_10_gram345_run0 0 0 4 6 (-70267208676881) false = box27034_10_gram345_left := by decide +kernel

private def box27034_10_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram345_run0 0 0 4 6 (-70267208676881) true).map Grid.toRows)
private def box27034_10_gram345_right : Option (Grid 12) := box27034_10_gram345_rightRows.map Grid.ofRows
private theorem box27034_10_gram345_right_eq : splitChild? row27034Orientation.signs box27034_10_gram345_run0 0 0 4 6 (-70267208676881) true = box27034_10_gram345_right := by decide +kernel

private def box27034_10_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram345_left.bind (run row27034Orientation.signs 1 0x6140))).map Grid.toRows)
private def box27034_10_gram346_run0 : Option (Grid 12) := box27034_10_gram346_run0Rows.map Grid.ofRows
private theorem box27034_10_gram346_run0_eq : (box27034_10_gram345_left.bind (run row27034Orientation.signs 1 0x6140)) = box27034_10_gram346_run0 := by decide +kernel

private theorem box27034_10_gram346_run : box27034_10_gram345_left.bind (run row27034Orientation.signs 1 0x6140) = box27034_10_gram346_run0 :=
  box27034_10_gram346_run0_eq

private def box27034_10_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram346_run0 0 0 0 11 (90626253487275) false).map Grid.toRows)
private def box27034_10_gram346_left : Option (Grid 12) := box27034_10_gram346_leftRows.map Grid.ofRows
private theorem box27034_10_gram346_left_eq : splitChild? row27034Orientation.signs box27034_10_gram346_run0 0 0 0 11 (90626253487275) false = box27034_10_gram346_left := by decide +kernel

private def box27034_10_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram346_run0 0 0 0 11 (90626253487275) true).map Grid.toRows)
private def box27034_10_gram346_right : Option (Grid 12) := box27034_10_gram346_rightRows.map Grid.ofRows
private theorem box27034_10_gram346_right_eq : splitChild? row27034Orientation.signs box27034_10_gram346_run0 0 0 0 11 (90626253487275) true = box27034_10_gram346_right := by decide +kernel

private def box27034_10_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram346_left.bind (run row27034Orientation.signs 6 0x42314210321021b0b260b130))).map Grid.toRows)
private def box27034_10_gram347_run0 : Option (Grid 12) := box27034_10_gram347_run0Rows.map Grid.ofRows
private theorem box27034_10_gram347_run0_eq : (box27034_10_gram346_left.bind (run row27034Orientation.signs 6 0x42314210321021b0b260b130)) = box27034_10_gram347_run0 := by decide +kernel

private theorem box27034_10_gram347_run : box27034_10_gram346_left.bind (run row27034Orientation.signs 6 0x42314210321021b0b260b130) = box27034_10_gram347_run0 :=
  box27034_10_gram347_run0_eq

private def box27034_10_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram347_run0 0 0 0 6 (184920933208458) false).map Grid.toRows)
private def box27034_10_gram347_left : Option (Grid 12) := box27034_10_gram347_leftRows.map Grid.ofRows
private theorem box27034_10_gram347_left_eq : splitChild? row27034Orientation.signs box27034_10_gram347_run0 0 0 0 6 (184920933208458) false = box27034_10_gram347_left := by decide +kernel

private def box27034_10_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram347_run0 0 0 0 6 (184920933208458) true).map Grid.toRows)
private def box27034_10_gram347_right : Option (Grid 12) := box27034_10_gram347_rightRows.map Grid.ofRows
private theorem box27034_10_gram347_right_eq : splitChild? row27034Orientation.signs box27034_10_gram347_run0 0 0 0 6 (184920933208458) true = box27034_10_gram347_right := by decide +kernel

private def box27034_10_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram347_left.bind (run row27034Orientation.signs 15 0x429692b3b96342b0b460b410b31032109364b260b1602160634061406310))).map Grid.toRows)
private def box27034_10_gram348_run0 : Option (Grid 12) := box27034_10_gram348_run0Rows.map Grid.ofRows
private theorem box27034_10_gram348_run0_eq : (box27034_10_gram347_left.bind (run row27034Orientation.signs 15 0x429692b3b96342b0b460b410b31032109364b260b1602160634061406310)) = box27034_10_gram348_run0 := by decide +kernel

private theorem box27034_10_gram348_run : box27034_10_gram347_left.bind (run row27034Orientation.signs 15 0x429692b3b96342b0b460b410b31032109364b260b1602160634061406310) = box27034_10_gram348_run0 :=
  box27034_10_gram348_run0_eq

def box27034_10_gram348 : Tree 12 := .close 15 0x429692b3b96342b0b460b410b31032109364b260b1602160634061406310
private theorem box27034_10_gram348_checked : box27034_10_gram348.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram347_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram348_run (by decide +kernel)

private def box27034_10_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram347_right.bind (run row27034Orientation.signs 7 0x631060b2b26060b2b26061406120))).map Grid.toRows)
private def box27034_10_gram349_run0 : Option (Grid 12) := box27034_10_gram349_run0Rows.map Grid.ofRows
private theorem box27034_10_gram349_run0_eq : (box27034_10_gram347_right.bind (run row27034Orientation.signs 7 0x631060b2b26060b2b26061406120)) = box27034_10_gram349_run0 := by decide +kernel

private theorem box27034_10_gram349_run : box27034_10_gram347_right.bind (run row27034Orientation.signs 7 0x631060b2b26060b2b26061406120) = box27034_10_gram349_run0 :=
  box27034_10_gram349_run0_eq

private def box27034_10_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram349_run0 0 0 4 6 (-93197953583197) false).map Grid.toRows)
private def box27034_10_gram349_left : Option (Grid 12) := box27034_10_gram349_leftRows.map Grid.ofRows
private theorem box27034_10_gram349_left_eq : splitChild? row27034Orientation.signs box27034_10_gram349_run0 0 0 4 6 (-93197953583197) false = box27034_10_gram349_left := by decide +kernel

private def box27034_10_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram349_run0 0 0 4 6 (-93197953583197) true).map Grid.toRows)
private def box27034_10_gram349_right : Option (Grid 12) := box27034_10_gram349_rightRows.map Grid.ofRows
private theorem box27034_10_gram349_right_eq : splitChild? row27034Orientation.signs box27034_10_gram349_run0 0 0 4 6 (-93197953583197) true = box27034_10_gram349_right := by decide +kernel

private def box27034_10_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram349_left.bind (run row27034Orientation.signs 13 0x62404296923121b0b140321093649164b4604260216063406140))).map Grid.toRows)
private def box27034_10_gram350_run0 : Option (Grid 12) := box27034_10_gram350_run0Rows.map Grid.ofRows
private theorem box27034_10_gram350_run0_eq : (box27034_10_gram349_left.bind (run row27034Orientation.signs 13 0x62404296923121b0b140321093649164b4604260216063406140)) = box27034_10_gram350_run0 := by decide +kernel

private theorem box27034_10_gram350_run : box27034_10_gram349_left.bind (run row27034Orientation.signs 13 0x62404296923121b0b140321093649164b4604260216063406140) = box27034_10_gram350_run0 :=
  box27034_10_gram350_run0_eq

def box27034_10_gram350 : Tree 12 := .close 13 0x62404296923121b0b140321093649164b4604260216063406140
private theorem box27034_10_gram350_checked : box27034_10_gram350.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram349_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram350_run (by decide +kernel)

private def box27034_10_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram349_right.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_10_gram351_run0 : Option (Grid 12) := box27034_10_gram351_run0Rows.map Grid.ofRows
private theorem box27034_10_gram351_run0_eq : (box27034_10_gram349_right.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_10_gram351_run0 := by decide +kernel

private theorem box27034_10_gram351_run : box27034_10_gram349_right.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_10_gram351_run0 :=
  box27034_10_gram351_run0_eq

def box27034_10_gram351 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_10_gram351_checked : box27034_10_gram351.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram349_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram351_run (by decide +kernel)

def box27034_10_gram349 : Tree 12 := .split 7 0x631060b2b26060b2b26061406120 4 6 (-93197953583197) box27034_10_gram350 box27034_10_gram351
private theorem box27034_10_gram349_checked : box27034_10_gram349.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram347_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram349_run box27034_10_gram349_left_eq box27034_10_gram349_right_eq box27034_10_gram350_checked box27034_10_gram351_checked

def box27034_10_gram347 : Tree 12 := .split 6 0x42314210321021b0b260b130 0 6 (184920933208458) box27034_10_gram348 box27034_10_gram349
private theorem box27034_10_gram347_checked : box27034_10_gram347.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram346_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram347_run box27034_10_gram347_left_eq box27034_10_gram347_right_eq box27034_10_gram348_checked box27034_10_gram349_checked

private def box27034_10_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram346_right.bind (run row27034Orientation.signs 4 0x421021b0b260b430))).map Grid.toRows)
private def box27034_10_gram352_run0 : Option (Grid 12) := box27034_10_gram352_run0Rows.map Grid.ofRows
private theorem box27034_10_gram352_run0_eq : (box27034_10_gram346_right.bind (run row27034Orientation.signs 4 0x421021b0b260b430)) = box27034_10_gram352_run0 := by decide +kernel

private theorem box27034_10_gram352_run : box27034_10_gram346_right.bind (run row27034Orientation.signs 4 0x421021b0b260b430) = box27034_10_gram352_run0 :=
  box27034_10_gram352_run0_eq

private def box27034_10_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram352_run0 0 0 0 6 (184920933208458) false).map Grid.toRows)
private def box27034_10_gram352_left : Option (Grid 12) := box27034_10_gram352_leftRows.map Grid.ofRows
private theorem box27034_10_gram352_left_eq : splitChild? row27034Orientation.signs box27034_10_gram352_run0 0 0 0 6 (184920933208458) false = box27034_10_gram352_left := by decide +kernel

private def box27034_10_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram352_run0 0 0 0 6 (184920933208458) true).map Grid.toRows)
private def box27034_10_gram352_right : Option (Grid 12) := box27034_10_gram352_rightRows.map Grid.ofRows
private theorem box27034_10_gram352_right_eq : splitChild? row27034Orientation.signs box27034_10_gram352_run0 0 0 0 6 (184920933208458) true = box27034_10_gram352_right := by decide +kernel

private def box27034_10_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram352_left.bind (run row27034Orientation.signs 13 0x429692b3b96342b0b460b410b31032109364b160634061406310))).map Grid.toRows)
private def box27034_10_gram353_run0 : Option (Grid 12) := box27034_10_gram353_run0Rows.map Grid.ofRows
private theorem box27034_10_gram353_run0_eq : (box27034_10_gram352_left.bind (run row27034Orientation.signs 13 0x429692b3b96342b0b460b410b31032109364b160634061406310)) = box27034_10_gram353_run0 := by decide +kernel

private theorem box27034_10_gram353_run : box27034_10_gram352_left.bind (run row27034Orientation.signs 13 0x429692b3b96342b0b460b410b31032109364b160634061406310) = box27034_10_gram353_run0 :=
  box27034_10_gram353_run0_eq

def box27034_10_gram353 : Tree 12 := .close 13 0x429692b3b96342b0b460b410b31032109364b160634061406310
private theorem box27034_10_gram353_checked : box27034_10_gram353.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram352_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram353_run (by decide +kernel)

private def box27034_10_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram352_right.bind (run row27034Orientation.signs 10 0x4231b410b310321021b0b1206310b26061406120))).map Grid.toRows)
private def box27034_10_gram354_run0 : Option (Grid 12) := box27034_10_gram354_run0Rows.map Grid.ofRows
private theorem box27034_10_gram354_run0_eq : (box27034_10_gram352_right.bind (run row27034Orientation.signs 10 0x4231b410b310321021b0b1206310b26061406120)) = box27034_10_gram354_run0 := by decide +kernel

private theorem box27034_10_gram354_run : box27034_10_gram352_right.bind (run row27034Orientation.signs 10 0x4231b410b310321021b0b1206310b26061406120) = box27034_10_gram354_run0 :=
  box27034_10_gram354_run0_eq

private def box27034_10_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram354_run0 0 0 4 6 (-93197953583197) false).map Grid.toRows)
private def box27034_10_gram354_left : Option (Grid 12) := box27034_10_gram354_leftRows.map Grid.ofRows
private theorem box27034_10_gram354_left_eq : splitChild? row27034Orientation.signs box27034_10_gram354_run0 0 0 4 6 (-93197953583197) false = box27034_10_gram354_left := by decide +kernel

private def box27034_10_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram354_run0 0 0 4 6 (-93197953583197) true).map Grid.toRows)
private def box27034_10_gram354_right : Option (Grid 12) := box27034_10_gram354_rightRows.map Grid.ofRows
private theorem box27034_10_gram354_right_eq : splitChild? row27034Orientation.signs box27034_10_gram354_run0 0 0 4 6 (-93197953583197) true = box27034_10_gram354_right := by decide +kernel

private def box27034_10_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram354_left.bind (run row27034Orientation.signs 6 0x6240429692b3b96493644260))).map Grid.toRows)
private def box27034_10_gram355_run0 : Option (Grid 12) := box27034_10_gram355_run0Rows.map Grid.ofRows
private theorem box27034_10_gram355_run0_eq : (box27034_10_gram354_left.bind (run row27034Orientation.signs 6 0x6240429692b3b96493644260)) = box27034_10_gram355_run0 := by decide +kernel

private theorem box27034_10_gram355_run : box27034_10_gram354_left.bind (run row27034Orientation.signs 6 0x6240429692b3b96493644260) = box27034_10_gram355_run0 :=
  box27034_10_gram355_run0_eq

def box27034_10_gram355 : Tree 12 := .close 6 0x6240429692b3b96493644260
private theorem box27034_10_gram355_checked : box27034_10_gram355.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram354_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram355_run (by decide +kernel)

private def box27034_10_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram354_right.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_10_gram356_run0 : Option (Grid 12) := box27034_10_gram356_run0Rows.map Grid.ofRows
private theorem box27034_10_gram356_run0_eq : (box27034_10_gram354_right.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_10_gram356_run0 := by decide +kernel

private theorem box27034_10_gram356_run : box27034_10_gram354_right.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_10_gram356_run0 :=
  box27034_10_gram356_run0_eq

def box27034_10_gram356 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_10_gram356_checked : box27034_10_gram356.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram354_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram356_run (by decide +kernel)

def box27034_10_gram354 : Tree 12 := .split 10 0x4231b410b310321021b0b1206310b26061406120 4 6 (-93197953583197) box27034_10_gram355 box27034_10_gram356
private theorem box27034_10_gram354_checked : box27034_10_gram354.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram352_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram354_run box27034_10_gram354_left_eq box27034_10_gram354_right_eq box27034_10_gram355_checked box27034_10_gram356_checked

def box27034_10_gram352 : Tree 12 := .split 4 0x421021b0b260b430 0 6 (184920933208458) box27034_10_gram353 box27034_10_gram354
private theorem box27034_10_gram352_checked : box27034_10_gram352.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram346_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram352_run box27034_10_gram352_left_eq box27034_10_gram352_right_eq box27034_10_gram353_checked box27034_10_gram354_checked

def box27034_10_gram346 : Tree 12 := .split 1 0x6140 0 11 (90626253487275) box27034_10_gram347 box27034_10_gram352
private theorem box27034_10_gram346_checked : box27034_10_gram346.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram345_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram346_run box27034_10_gram346_left_eq box27034_10_gram346_right_eq box27034_10_gram347_checked box27034_10_gram352_checked

private theorem box27034_10_gram357_run : box27034_10_gram345_right.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram345_right :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram345_right

private def box27034_10_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram345_right 0 0 0 11 (90626253487275) false).map Grid.toRows)
private def box27034_10_gram357_left : Option (Grid 12) := box27034_10_gram357_leftRows.map Grid.ofRows
private theorem box27034_10_gram357_left_eq : splitChild? row27034Orientation.signs box27034_10_gram345_right 0 0 0 11 (90626253487275) false = box27034_10_gram357_left := by decide +kernel

private def box27034_10_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram345_right 0 0 0 11 (90626253487275) true).map Grid.toRows)
private def box27034_10_gram357_right : Option (Grid 12) := box27034_10_gram357_rightRows.map Grid.ofRows
private theorem box27034_10_gram357_right_eq : splitChild? row27034Orientation.signs box27034_10_gram345_right 0 0 0 11 (90626253487275) true = box27034_10_gram357_right := by decide +kernel

private def box27034_10_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram357_left.bind (run row27034Orientation.signs 2 0xb430b310))).map Grid.toRows)
private def box27034_10_gram358_run0 : Option (Grid 12) := box27034_10_gram358_run0Rows.map Grid.ofRows
private theorem box27034_10_gram358_run0_eq : (box27034_10_gram357_left.bind (run row27034Orientation.signs 2 0xb430b310)) = box27034_10_gram358_run0 := by decide +kernel

private theorem box27034_10_gram358_run : box27034_10_gram357_left.bind (run row27034Orientation.signs 2 0xb430b310) = box27034_10_gram358_run0 :=
  box27034_10_gram358_run0_eq

private def box27034_10_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram358_run0 0 0 0 6 (184920933208458) false).map Grid.toRows)
private def box27034_10_gram358_left : Option (Grid 12) := box27034_10_gram358_leftRows.map Grid.ofRows
private theorem box27034_10_gram358_left_eq : splitChild? row27034Orientation.signs box27034_10_gram358_run0 0 0 0 6 (184920933208458) false = box27034_10_gram358_left := by decide +kernel

private def box27034_10_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram358_run0 0 0 0 6 (184920933208458) true).map Grid.toRows)
private def box27034_10_gram358_right : Option (Grid 12) := box27034_10_gram358_rightRows.map Grid.ofRows
private theorem box27034_10_gram358_right_eq : splitChild? row27034Orientation.signs box27034_10_gram358_run0 0 0 0 6 (184920933208458) true = box27034_10_gram358_right := by decide +kernel

private def box27034_10_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram358_left.bind (run row27034Orientation.signs 9 0x4296926464b042b0b460b463b26063406310))).map Grid.toRows)
private def box27034_10_gram359_run0 : Option (Grid 12) := box27034_10_gram359_run0Rows.map Grid.ofRows
private theorem box27034_10_gram359_run0_eq : (box27034_10_gram358_left.bind (run row27034Orientation.signs 9 0x4296926464b042b0b460b463b26063406310)) = box27034_10_gram359_run0 := by decide +kernel

private theorem box27034_10_gram359_run : box27034_10_gram358_left.bind (run row27034Orientation.signs 9 0x4296926464b042b0b460b463b26063406310) = box27034_10_gram359_run0 :=
  box27034_10_gram359_run0_eq

def box27034_10_gram359 : Tree 12 := .close 9 0x4296926464b042b0b460b463b26063406310
private theorem box27034_10_gram359_checked : box27034_10_gram359.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram358_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram359_run (by decide +kernel)

private def box27034_10_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram358_right.bind (run row27034Orientation.signs 6 0x42b0b260b410b16061406120))).map Grid.toRows)
private def box27034_10_gram360_run0 : Option (Grid 12) := box27034_10_gram360_run0Rows.map Grid.ofRows
private theorem box27034_10_gram360_run0_eq : (box27034_10_gram358_right.bind (run row27034Orientation.signs 6 0x42b0b260b410b16061406120)) = box27034_10_gram360_run0 := by decide +kernel

private theorem box27034_10_gram360_run : box27034_10_gram358_right.bind (run row27034Orientation.signs 6 0x42b0b260b410b16061406120) = box27034_10_gram360_run0 :=
  box27034_10_gram360_run0_eq

private def box27034_10_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram360_run0 0 0 4 6 (-47336463770566) false).map Grid.toRows)
private def box27034_10_gram360_left : Option (Grid 12) := box27034_10_gram360_leftRows.map Grid.ofRows
private theorem box27034_10_gram360_left_eq : splitChild? row27034Orientation.signs box27034_10_gram360_run0 0 0 4 6 (-47336463770566) false = box27034_10_gram360_left := by decide +kernel

private def box27034_10_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram360_run0 0 0 4 6 (-47336463770566) true).map Grid.toRows)
private def box27034_10_gram360_right : Option (Grid 12) := box27034_10_gram360_rightRows.map Grid.ofRows
private theorem box27034_10_gram360_right_eq : splitChild? row27034Orientation.signs box27034_10_gram360_run0 0 0 4 6 (-47336463770566) true = box27034_10_gram360_right := by decide +kernel

private def box27034_10_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram360_left.bind (run row27034Orientation.signs 2 0x42969264))).map Grid.toRows)
private def box27034_10_gram361_run0 : Option (Grid 12) := box27034_10_gram361_run0Rows.map Grid.ofRows
private theorem box27034_10_gram361_run0_eq : (box27034_10_gram360_left.bind (run row27034Orientation.signs 2 0x42969264)) = box27034_10_gram361_run0 := by decide +kernel

private theorem box27034_10_gram361_run : box27034_10_gram360_left.bind (run row27034Orientation.signs 2 0x42969264) = box27034_10_gram361_run0 :=
  box27034_10_gram361_run0_eq

def box27034_10_gram361 : Tree 12 := .close 2 0x42969264
private theorem box27034_10_gram361_checked : box27034_10_gram361.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram360_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram361_run (by decide +kernel)

private def box27034_10_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram360_right.bind (run row27034Orientation.signs 2 0x64204296))).map Grid.toRows)
private def box27034_10_gram362_run0 : Option (Grid 12) := box27034_10_gram362_run0Rows.map Grid.ofRows
private theorem box27034_10_gram362_run0_eq : (box27034_10_gram360_right.bind (run row27034Orientation.signs 2 0x64204296)) = box27034_10_gram362_run0 := by decide +kernel

private theorem box27034_10_gram362_run : box27034_10_gram360_right.bind (run row27034Orientation.signs 2 0x64204296) = box27034_10_gram362_run0 :=
  box27034_10_gram362_run0_eq

def box27034_10_gram362 : Tree 12 := .close 2 0x64204296
private theorem box27034_10_gram362_checked : box27034_10_gram362.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram360_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram362_run (by decide +kernel)

def box27034_10_gram360 : Tree 12 := .split 6 0x42b0b260b410b16061406120 4 6 (-47336463770566) box27034_10_gram361 box27034_10_gram362
private theorem box27034_10_gram360_checked : box27034_10_gram360.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram358_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram360_run box27034_10_gram360_left_eq box27034_10_gram360_right_eq box27034_10_gram361_checked box27034_10_gram362_checked

def box27034_10_gram358 : Tree 12 := .split 2 0xb430b310 0 6 (184920933208458) box27034_10_gram359 box27034_10_gram360
private theorem box27034_10_gram358_checked : box27034_10_gram358.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram357_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram358_run box27034_10_gram358_left_eq box27034_10_gram358_right_eq box27034_10_gram359_checked box27034_10_gram360_checked

private def box27034_10_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram357_right.bind (run row27034Orientation.signs 5 0x4231421021b0b260b430))).map Grid.toRows)
private def box27034_10_gram363_run0 : Option (Grid 12) := box27034_10_gram363_run0Rows.map Grid.ofRows
private theorem box27034_10_gram363_run0_eq : (box27034_10_gram357_right.bind (run row27034Orientation.signs 5 0x4231421021b0b260b430)) = box27034_10_gram363_run0 := by decide +kernel

private theorem box27034_10_gram363_run : box27034_10_gram357_right.bind (run row27034Orientation.signs 5 0x4231421021b0b260b430) = box27034_10_gram363_run0 :=
  box27034_10_gram363_run0_eq

private def box27034_10_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram363_run0 0 0 0 6 (184920933208458) false).map Grid.toRows)
private def box27034_10_gram363_left : Option (Grid 12) := box27034_10_gram363_leftRows.map Grid.ofRows
private theorem box27034_10_gram363_left_eq : splitChild? row27034Orientation.signs box27034_10_gram363_run0 0 0 0 6 (184920933208458) false = box27034_10_gram363_left := by decide +kernel

private def box27034_10_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram363_run0 0 0 0 6 (184920933208458) true).map Grid.toRows)
private def box27034_10_gram363_right : Option (Grid 12) := box27034_10_gram363_rightRows.map Grid.ofRows
private theorem box27034_10_gram363_right_eq : splitChild? row27034Orientation.signs box27034_10_gram363_run0 0 0 0 6 (184920933208458) true = box27034_10_gram363_right := by decide +kernel

private def box27034_10_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram363_left.bind (run row27034Orientation.signs 5 0x604242b0b460b2604260))).map Grid.toRows)
private def box27034_10_gram364_run0 : Option (Grid 12) := box27034_10_gram364_run0Rows.map Grid.ofRows
private theorem box27034_10_gram364_run0_eq : (box27034_10_gram363_left.bind (run row27034Orientation.signs 5 0x604242b0b460b2604260)) = box27034_10_gram364_run0 := by decide +kernel

private theorem box27034_10_gram364_run : box27034_10_gram363_left.bind (run row27034Orientation.signs 5 0x604242b0b460b2604260) = box27034_10_gram364_run0 :=
  box27034_10_gram364_run0_eq

def box27034_10_gram364 : Tree 12 := .close 5 0x604242b0b460b2604260
private theorem box27034_10_gram364_checked : box27034_10_gram364.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram363_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram364_run (by decide +kernel)

private def box27034_10_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram363_right.bind (run row27034Orientation.signs 9 0x4296926464b042b0b460b410b16061406120))).map Grid.toRows)
private def box27034_10_gram365_run0 : Option (Grid 12) := box27034_10_gram365_run0Rows.map Grid.ofRows
private theorem box27034_10_gram365_run0_eq : (box27034_10_gram363_right.bind (run row27034Orientation.signs 9 0x4296926464b042b0b460b410b16061406120)) = box27034_10_gram365_run0 := by decide +kernel

private theorem box27034_10_gram365_run : box27034_10_gram363_right.bind (run row27034Orientation.signs 9 0x4296926464b042b0b460b410b16061406120) = box27034_10_gram365_run0 :=
  box27034_10_gram365_run0_eq

def box27034_10_gram365 : Tree 12 := .close 9 0x4296926464b042b0b460b410b16061406120
private theorem box27034_10_gram365_checked : box27034_10_gram365.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram363_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram365_run (by decide +kernel)

def box27034_10_gram363 : Tree 12 := .split 5 0x4231421021b0b260b430 0 6 (184920933208458) box27034_10_gram364 box27034_10_gram365
private theorem box27034_10_gram363_checked : box27034_10_gram363.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram357_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram363_run box27034_10_gram363_left_eq box27034_10_gram363_right_eq box27034_10_gram364_checked box27034_10_gram365_checked

def box27034_10_gram357 : Tree 12 := .split 0 0x0 0 11 (90626253487275) box27034_10_gram358 box27034_10_gram363
private theorem box27034_10_gram357_checked : box27034_10_gram357.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram345_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram357_run box27034_10_gram357_left_eq box27034_10_gram357_right_eq box27034_10_gram358_checked box27034_10_gram363_checked

def box27034_10_gram345 : Tree 12 := .split 1 0x6120 4 6 (-70267208676881) box27034_10_gram346 box27034_10_gram357
private theorem box27034_10_gram345_checked : box27034_10_gram345.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram331_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram345_run box27034_10_gram345_left_eq box27034_10_gram345_right_eq box27034_10_gram346_checked box27034_10_gram357_checked

def box27034_10_gram331 : Tree 12 := .split 0 0x0 0 6 (161990188302143) box27034_10_gram332 box27034_10_gram345
private theorem box27034_10_gram331_checked : box27034_10_gram331.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram303_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram331_run box27034_10_gram331_left_eq box27034_10_gram331_right_eq box27034_10_gram332_checked box27034_10_gram345_checked

def box27034_10_gram303 : Tree 12 := .split 0 0x0 0 11 (67181168561775) box27034_10_gram304 box27034_10_gram331
theorem box27034_10_gram303_checked : box27034_10_gram303.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram223_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram303_run box27034_10_gram303_left_eq box27034_10_gram303_right_eq box27034_10_gram304_checked box27034_10_gram331_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
