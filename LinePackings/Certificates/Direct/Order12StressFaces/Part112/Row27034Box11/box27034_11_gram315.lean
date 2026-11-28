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
private theorem box27034_11_gram315_run : box27034_11_gram235_right.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram235_right :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram235_right

private def box27034_11_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram235_right 0 0 0 11 (67867550951036) false).map Grid.toRows)
private def box27034_11_gram315_left : Option (Grid 12) := box27034_11_gram315_leftRows.map Grid.ofRows
private theorem box27034_11_gram315_left_eq : splitChild? row27034Orientation.signs box27034_11_gram235_right 0 0 0 11 (67867550951036) false = box27034_11_gram315_left := by decide +kernel

private def box27034_11_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram235_right 0 0 0 11 (67867550951036) true).map Grid.toRows)
private def box27034_11_gram315_right : Option (Grid 12) := box27034_11_gram315_rightRows.map Grid.ofRows
private theorem box27034_11_gram315_right_eq : splitChild? row27034Orientation.signs box27034_11_gram235_right 0 0 0 11 (67867550951036) true = box27034_11_gram315_right := by decide +kernel

private theorem box27034_11_gram316_run : box27034_11_gram315_left.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram315_left :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram315_left

private def box27034_11_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram315_left 0 0 0 6 (162539828117554) false).map Grid.toRows)
private def box27034_11_gram316_left : Option (Grid 12) := box27034_11_gram316_leftRows.map Grid.ofRows
private theorem box27034_11_gram316_left_eq : splitChild? row27034Orientation.signs box27034_11_gram315_left 0 0 0 6 (162539828117554) false = box27034_11_gram316_left := by decide +kernel

private def box27034_11_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram315_left 0 0 0 6 (162539828117554) true).map Grid.toRows)
private def box27034_11_gram316_right : Option (Grid 12) := box27034_11_gram316_rightRows.map Grid.ofRows
private theorem box27034_11_gram316_right_eq : splitChild? row27034Orientation.signs box27034_11_gram315_left 0 0 0 6 (162539828117554) true = box27034_11_gram316_right := by decide +kernel

private def box27034_11_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram316_left.bind (run row27034Orientation.signs 1 0x6320))).map Grid.toRows)
private def box27034_11_gram317_run0 : Option (Grid 12) := box27034_11_gram317_run0Rows.map Grid.ofRows
private theorem box27034_11_gram317_run0_eq : (box27034_11_gram316_left.bind (run row27034Orientation.signs 1 0x6320)) = box27034_11_gram317_run0 := by decide +kernel

private theorem box27034_11_gram317_run : box27034_11_gram316_left.bind (run row27034Orientation.signs 1 0x6320) = box27034_11_gram317_run0 :=
  box27034_11_gram317_run0_eq

private def box27034_11_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram317_run0 0 0 4 6 (-71177256309251) false).map Grid.toRows)
private def box27034_11_gram317_left : Option (Grid 12) := box27034_11_gram317_leftRows.map Grid.ofRows
private theorem box27034_11_gram317_left_eq : splitChild? row27034Orientation.signs box27034_11_gram317_run0 0 0 4 6 (-71177256309251) false = box27034_11_gram317_left := by decide +kernel

private def box27034_11_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram317_run0 0 0 4 6 (-71177256309251) true).map Grid.toRows)
private def box27034_11_gram317_right : Option (Grid 12) := box27034_11_gram317_rightRows.map Grid.ofRows
private theorem box27034_11_gram317_right_eq : splitChild? row27034Orientation.signs box27034_11_gram317_run0 0 0 4 6 (-71177256309251) true = box27034_11_gram317_right := by decide +kernel

private theorem box27034_11_gram318_run : box27034_11_gram317_left.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram317_left :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram317_left

private def box27034_11_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram317_left 0 0 0 11 (44475290439257) false).map Grid.toRows)
private def box27034_11_gram318_left : Option (Grid 12) := box27034_11_gram318_leftRows.map Grid.ofRows
private theorem box27034_11_gram318_left_eq : splitChild? row27034Orientation.signs box27034_11_gram317_left 0 0 0 11 (44475290439257) false = box27034_11_gram318_left := by decide +kernel

private def box27034_11_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram317_left 0 0 0 11 (44475290439257) true).map Grid.toRows)
private def box27034_11_gram318_right : Option (Grid 12) := box27034_11_gram318_rightRows.map Grid.ofRows
private theorem box27034_11_gram318_right_eq : splitChild? row27034Orientation.signs box27034_11_gram317_left 0 0 0 11 (44475290439257) true = box27034_11_gram318_right := by decide +kernel

private def box27034_11_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram318_left.bind (run row27034Orientation.signs 2 0x61b0b410))).map Grid.toRows)
private def box27034_11_gram319_run0 : Option (Grid 12) := box27034_11_gram319_run0Rows.map Grid.ofRows
private theorem box27034_11_gram319_run0_eq : (box27034_11_gram318_left.bind (run row27034Orientation.signs 2 0x61b0b410)) = box27034_11_gram319_run0 := by decide +kernel

private theorem box27034_11_gram319_run : box27034_11_gram318_left.bind (run row27034Orientation.signs 2 0x61b0b410) = box27034_11_gram319_run0 :=
  box27034_11_gram319_run0_eq

private def box27034_11_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram319_run0 0 0 0 6 (139699185165478) false).map Grid.toRows)
private def box27034_11_gram319_left : Option (Grid 12) := box27034_11_gram319_leftRows.map Grid.ofRows
private theorem box27034_11_gram319_left_eq : splitChild? row27034Orientation.signs box27034_11_gram319_run0 0 0 0 6 (139699185165478) false = box27034_11_gram319_left := by decide +kernel

private def box27034_11_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram319_run0 0 0 0 6 (139699185165478) true).map Grid.toRows)
private def box27034_11_gram319_right : Option (Grid 12) := box27034_11_gram319_rightRows.map Grid.ofRows
private theorem box27034_11_gram319_right_eq : splitChild? row27034Orientation.signs box27034_11_gram319_run0 0 0 0 6 (139699185165478) true = box27034_11_gram319_right := by decide +kernel

private def box27034_11_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram319_left.bind (run row27034Orientation.signs 15 0x429692b3b96332b0b3406340642042969364926442b0b460b26063406310))).map Grid.toRows)
private def box27034_11_gram320_run0 : Option (Grid 12) := box27034_11_gram320_run0Rows.map Grid.ofRows
private theorem box27034_11_gram320_run0_eq : (box27034_11_gram319_left.bind (run row27034Orientation.signs 15 0x429692b3b96332b0b3406340642042969364926442b0b460b26063406310)) = box27034_11_gram320_run0 := by decide +kernel

private theorem box27034_11_gram320_run : box27034_11_gram319_left.bind (run row27034Orientation.signs 15 0x429692b3b96332b0b3406340642042969364926442b0b460b26063406310) = box27034_11_gram320_run0 :=
  box27034_11_gram320_run0_eq

def box27034_11_gram320 : Tree 12 := .close 15 0x429692b3b96332b0b3406340642042969364926442b0b460b26063406310
private theorem box27034_11_gram320_checked : box27034_11_gram320.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram319_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram320_run (by decide +kernel)

private def box27034_11_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram319_right.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260))).map Grid.toRows)
private def box27034_11_gram321_run0 : Option (Grid 12) := box27034_11_gram321_run0Rows.map Grid.ofRows
private theorem box27034_11_gram321_run0_eq : (box27034_11_gram319_right.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260)) = box27034_11_gram321_run0 := by decide +kernel

private theorem box27034_11_gram321_run : box27034_11_gram319_right.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260) = box27034_11_gram321_run0 :=
  box27034_11_gram321_run0_eq

def box27034_11_gram321 : Tree 12 := .close 6 0x64204296926442b0b460b260
private theorem box27034_11_gram321_checked : box27034_11_gram321.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram319_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram321_run (by decide +kernel)

def box27034_11_gram319 : Tree 12 := .split 2 0x61b0b410 0 6 (139699185165478) box27034_11_gram320 box27034_11_gram321
private theorem box27034_11_gram319_checked : box27034_11_gram319.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram318_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram319_run box27034_11_gram319_left_eq box27034_11_gram319_right_eq box27034_11_gram320_checked box27034_11_gram321_checked

private def box27034_11_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram318_right.bind (run row27034Orientation.signs 2 0xb430b410))).map Grid.toRows)
private def box27034_11_gram322_run0 : Option (Grid 12) := box27034_11_gram322_run0Rows.map Grid.ofRows
private theorem box27034_11_gram322_run0_eq : (box27034_11_gram318_right.bind (run row27034Orientation.signs 2 0xb430b410)) = box27034_11_gram322_run0 := by decide +kernel

private theorem box27034_11_gram322_run : box27034_11_gram318_right.bind (run row27034Orientation.signs 2 0xb430b410) = box27034_11_gram322_run0 :=
  box27034_11_gram322_run0_eq

private def box27034_11_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram322_run0 0 0 0 6 (139699185165478) false).map Grid.toRows)
private def box27034_11_gram322_left : Option (Grid 12) := box27034_11_gram322_leftRows.map Grid.ofRows
private theorem box27034_11_gram322_left_eq : splitChild? row27034Orientation.signs box27034_11_gram322_run0 0 0 0 6 (139699185165478) false = box27034_11_gram322_left := by decide +kernel

private def box27034_11_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram322_run0 0 0 0 6 (139699185165478) true).map Grid.toRows)
private def box27034_11_gram322_right : Option (Grid 12) := box27034_11_gram322_rightRows.map Grid.ofRows
private theorem box27034_11_gram322_right_eq : splitChild? row27034Orientation.signs box27034_11_gram322_run0 0 0 0 6 (139699185165478) true = box27034_11_gram322_right := by decide +kernel

private def box27034_11_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram322_left.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260))).map Grid.toRows)
private def box27034_11_gram323_run0 : Option (Grid 12) := box27034_11_gram323_run0Rows.map Grid.ofRows
private theorem box27034_11_gram323_run0_eq : (box27034_11_gram322_left.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260)) = box27034_11_gram323_run0 := by decide +kernel

private theorem box27034_11_gram323_run : box27034_11_gram322_left.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260) = box27034_11_gram323_run0 :=
  box27034_11_gram323_run0_eq

def box27034_11_gram323 : Tree 12 := .close 6 0x64204296926442b0b460b260
private theorem box27034_11_gram323_checked : box27034_11_gram323.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram322_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram323_run (by decide +kernel)

private def box27034_11_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram322_right.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260))).map Grid.toRows)
private def box27034_11_gram324_run0 : Option (Grid 12) := box27034_11_gram324_run0Rows.map Grid.ofRows
private theorem box27034_11_gram324_run0_eq : (box27034_11_gram322_right.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260)) = box27034_11_gram324_run0 := by decide +kernel

private theorem box27034_11_gram324_run : box27034_11_gram322_right.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260) = box27034_11_gram324_run0 :=
  box27034_11_gram324_run0_eq

def box27034_11_gram324 : Tree 12 := .close 6 0x64204296926442b0b460b260
private theorem box27034_11_gram324_checked : box27034_11_gram324.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram322_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram324_run (by decide +kernel)

def box27034_11_gram322 : Tree 12 := .split 2 0xb430b410 0 6 (139699185165478) box27034_11_gram323 box27034_11_gram324
private theorem box27034_11_gram322_checked : box27034_11_gram322.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram318_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram322_run box27034_11_gram322_left_eq box27034_11_gram322_right_eq box27034_11_gram323_checked box27034_11_gram324_checked

def box27034_11_gram318 : Tree 12 := .split 0 0x0 0 11 (44475290439257) box27034_11_gram319 box27034_11_gram322
private theorem box27034_11_gram318_checked : box27034_11_gram318.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram317_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram318_run box27034_11_gram318_left_eq box27034_11_gram318_right_eq box27034_11_gram319_checked box27034_11_gram322_checked

private theorem box27034_11_gram325_run : box27034_11_gram317_right.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram317_right :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram317_right

private def box27034_11_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram317_right 0 0 0 11 (44475290439257) false).map Grid.toRows)
private def box27034_11_gram325_left : Option (Grid 12) := box27034_11_gram325_leftRows.map Grid.ofRows
private theorem box27034_11_gram325_left_eq : splitChild? row27034Orientation.signs box27034_11_gram317_right 0 0 0 11 (44475290439257) false = box27034_11_gram325_left := by decide +kernel

private def box27034_11_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram317_right 0 0 0 11 (44475290439257) true).map Grid.toRows)
private def box27034_11_gram325_right : Option (Grid 12) := box27034_11_gram325_rightRows.map Grid.ofRows
private theorem box27034_11_gram325_right_eq : splitChild? row27034Orientation.signs box27034_11_gram317_right 0 0 0 11 (44475290439257) true = box27034_11_gram325_right := by decide +kernel

private def box27034_11_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram325_left.bind (run row27034Orientation.signs 5 0x50b1b260b130b410b310))).map Grid.toRows)
private def box27034_11_gram326_run0 : Option (Grid 12) := box27034_11_gram326_run0Rows.map Grid.ofRows
private theorem box27034_11_gram326_run0_eq : (box27034_11_gram325_left.bind (run row27034Orientation.signs 5 0x50b1b260b130b410b310)) = box27034_11_gram326_run0 := by decide +kernel

private theorem box27034_11_gram326_run : box27034_11_gram325_left.bind (run row27034Orientation.signs 5 0x50b1b260b130b410b310) = box27034_11_gram326_run0 :=
  box27034_11_gram326_run0_eq

private def box27034_11_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram326_run0 0 0 4 6 (-48336613357175) false).map Grid.toRows)
private def box27034_11_gram326_left : Option (Grid 12) := box27034_11_gram326_leftRows.map Grid.ofRows
private theorem box27034_11_gram326_left_eq : splitChild? row27034Orientation.signs box27034_11_gram326_run0 0 0 4 6 (-48336613357175) false = box27034_11_gram326_left := by decide +kernel

private def box27034_11_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram326_run0 0 0 4 6 (-48336613357175) true).map Grid.toRows)
private def box27034_11_gram326_right : Option (Grid 12) := box27034_11_gram326_rightRows.map Grid.ofRows
private theorem box27034_11_gram326_right_eq : splitChild? row27034Orientation.signs box27034_11_gram326_run0 0 0 4 6 (-48336613357175) true = box27034_11_gram326_right := by decide +kernel

private theorem box27034_11_gram327_run : box27034_11_gram326_left.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram326_left :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram326_left

private def box27034_11_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram326_left 0 0 0 6 (139699185165478) false).map Grid.toRows)
private def box27034_11_gram327_left : Option (Grid 12) := box27034_11_gram327_leftRows.map Grid.ofRows
private theorem box27034_11_gram327_left_eq : splitChild? row27034Orientation.signs box27034_11_gram326_left 0 0 0 6 (139699185165478) false = box27034_11_gram327_left := by decide +kernel

private def box27034_11_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram326_left 0 0 0 6 (139699185165478) true).map Grid.toRows)
private def box27034_11_gram327_right : Option (Grid 12) := box27034_11_gram327_rightRows.map Grid.ofRows
private theorem box27034_11_gram327_right_eq : splitChild? row27034Orientation.signs box27034_11_gram326_left 0 0 0 6 (139699185165478) true = box27034_11_gram327_right := by decide +kernel

private def box27034_11_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram327_left.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260))).map Grid.toRows)
private def box27034_11_gram328_run0 : Option (Grid 12) := box27034_11_gram328_run0Rows.map Grid.ofRows
private theorem box27034_11_gram328_run0_eq : (box27034_11_gram327_left.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260)) = box27034_11_gram328_run0 := by decide +kernel

private theorem box27034_11_gram328_run : box27034_11_gram327_left.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260) = box27034_11_gram328_run0 :=
  box27034_11_gram328_run0_eq

def box27034_11_gram328 : Tree 12 := .close 5 0x4296926442b0b460b260
private theorem box27034_11_gram328_checked : box27034_11_gram328.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram327_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram328_run (by decide +kernel)

private def box27034_11_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram327_right.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260))).map Grid.toRows)
private def box27034_11_gram329_run0 : Option (Grid 12) := box27034_11_gram329_run0Rows.map Grid.ofRows
private theorem box27034_11_gram329_run0_eq : (box27034_11_gram327_right.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260)) = box27034_11_gram329_run0 := by decide +kernel

private theorem box27034_11_gram329_run : box27034_11_gram327_right.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260) = box27034_11_gram329_run0 :=
  box27034_11_gram329_run0_eq

def box27034_11_gram329 : Tree 12 := .close 5 0x4296926442b0b460b260
private theorem box27034_11_gram329_checked : box27034_11_gram329.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram327_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram329_run (by decide +kernel)

def box27034_11_gram327 : Tree 12 := .split 0 0x0 0 6 (139699185165478) box27034_11_gram328 box27034_11_gram329
private theorem box27034_11_gram327_checked : box27034_11_gram327.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram326_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram327_run box27034_11_gram327_left_eq box27034_11_gram327_right_eq box27034_11_gram328_checked box27034_11_gram329_checked

private def box27034_11_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram326_right.bind (run row27034Orientation.signs 15 0xb054504154b0b4606042504142b0b460b463546363406310429661436340))).map Grid.toRows)
private def box27034_11_gram330_run0 : Option (Grid 12) := box27034_11_gram330_run0Rows.map Grid.ofRows
private theorem box27034_11_gram330_run0_eq : (box27034_11_gram326_right.bind (run row27034Orientation.signs 15 0xb054504154b0b4606042504142b0b460b463546363406310429661436340)) = box27034_11_gram330_run0 := by decide +kernel

private theorem box27034_11_gram330_run : box27034_11_gram326_right.bind (run row27034Orientation.signs 15 0xb054504154b0b4606042504142b0b460b463546363406310429661436340) = box27034_11_gram330_run0 :=
  box27034_11_gram330_run0_eq

def box27034_11_gram330 : Tree 12 := .close 15 0xb054504154b0b4606042504142b0b460b463546363406310429661436340
private theorem box27034_11_gram330_checked : box27034_11_gram330.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram326_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram330_run (by decide +kernel)

def box27034_11_gram326 : Tree 12 := .split 5 0x50b1b260b130b410b310 4 6 (-48336613357175) box27034_11_gram327 box27034_11_gram330
private theorem box27034_11_gram326_checked : box27034_11_gram326.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram325_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram326_run box27034_11_gram326_left_eq box27034_11_gram326_right_eq box27034_11_gram327_checked box27034_11_gram330_checked

private def box27034_11_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram325_right.bind (run row27034Orientation.signs 3 0xb430b410b310))).map Grid.toRows)
private def box27034_11_gram331_run0 : Option (Grid 12) := box27034_11_gram331_run0Rows.map Grid.ofRows
private theorem box27034_11_gram331_run0_eq : (box27034_11_gram325_right.bind (run row27034Orientation.signs 3 0xb430b410b310)) = box27034_11_gram331_run0 := by decide +kernel

private theorem box27034_11_gram331_run : box27034_11_gram325_right.bind (run row27034Orientation.signs 3 0xb430b410b310) = box27034_11_gram331_run0 :=
  box27034_11_gram331_run0_eq

private def box27034_11_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram331_run0 0 0 4 6 (-48336613357175) false).map Grid.toRows)
private def box27034_11_gram331_left : Option (Grid 12) := box27034_11_gram331_leftRows.map Grid.ofRows
private theorem box27034_11_gram331_left_eq : splitChild? row27034Orientation.signs box27034_11_gram331_run0 0 0 4 6 (-48336613357175) false = box27034_11_gram331_left := by decide +kernel

private def box27034_11_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram331_run0 0 0 4 6 (-48336613357175) true).map Grid.toRows)
private def box27034_11_gram331_right : Option (Grid 12) := box27034_11_gram331_rightRows.map Grid.ofRows
private theorem box27034_11_gram331_right_eq : splitChild? row27034Orientation.signs box27034_11_gram331_run0 0 0 4 6 (-48336613357175) true = box27034_11_gram331_right := by decide +kernel

private def box27034_11_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram331_left.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_11_gram332_run0 : Option (Grid 12) := box27034_11_gram332_run0Rows.map Grid.ofRows
private theorem box27034_11_gram332_run0_eq : (box27034_11_gram331_left.bind (run row27034Orientation.signs 1 0x4296)) = box27034_11_gram332_run0 := by decide +kernel

private theorem box27034_11_gram332_run : box27034_11_gram331_left.bind (run row27034Orientation.signs 1 0x4296) = box27034_11_gram332_run0 :=
  box27034_11_gram332_run0_eq

private def box27034_11_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram332_run0 0 0 0 6 (139699185165478) false).map Grid.toRows)
private def box27034_11_gram332_left : Option (Grid 12) := box27034_11_gram332_leftRows.map Grid.ofRows
private theorem box27034_11_gram332_left_eq : splitChild? row27034Orientation.signs box27034_11_gram332_run0 0 0 0 6 (139699185165478) false = box27034_11_gram332_left := by decide +kernel

private def box27034_11_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram332_run0 0 0 0 6 (139699185165478) true).map Grid.toRows)
private def box27034_11_gram332_right : Option (Grid 12) := box27034_11_gram332_rightRows.map Grid.ofRows
private theorem box27034_11_gram332_right_eq : splitChild? row27034Orientation.signs box27034_11_gram332_run0 0 0 0 6 (139699185165478) true = box27034_11_gram332_right := by decide +kernel

private def box27034_11_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram332_left.bind (run row27034Orientation.signs 7 0xb294b964926464b042b0b460b260))).map Grid.toRows)
private def box27034_11_gram333_run0 : Option (Grid 12) := box27034_11_gram333_run0Rows.map Grid.ofRows
private theorem box27034_11_gram333_run0_eq : (box27034_11_gram332_left.bind (run row27034Orientation.signs 7 0xb294b964926464b042b0b460b260)) = box27034_11_gram333_run0 := by decide +kernel

private theorem box27034_11_gram333_run : box27034_11_gram332_left.bind (run row27034Orientation.signs 7 0xb294b964926464b042b0b460b260) = box27034_11_gram333_run0 :=
  box27034_11_gram333_run0_eq

def box27034_11_gram333 : Tree 12 := .close 7 0xb294b964926464b042b0b460b260
private theorem box27034_11_gram333_checked : box27034_11_gram333.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram332_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram333_run (by decide +kernel)

private def box27034_11_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram332_right.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260))).map Grid.toRows)
private def box27034_11_gram334_run0 : Option (Grid 12) := box27034_11_gram334_run0Rows.map Grid.ofRows
private theorem box27034_11_gram334_run0_eq : (box27034_11_gram332_right.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260)) = box27034_11_gram334_run0 := by decide +kernel

private theorem box27034_11_gram334_run : box27034_11_gram332_right.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260) = box27034_11_gram334_run0 :=
  box27034_11_gram334_run0_eq

def box27034_11_gram334 : Tree 12 := .close 5 0x4296926442b0b460b260
private theorem box27034_11_gram334_checked : box27034_11_gram334.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram332_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram334_run (by decide +kernel)

def box27034_11_gram332 : Tree 12 := .split 1 0x4296 0 6 (139699185165478) box27034_11_gram333 box27034_11_gram334
private theorem box27034_11_gram332_checked : box27034_11_gram332.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram331_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram332_run box27034_11_gram332_left_eq box27034_11_gram332_right_eq box27034_11_gram333_checked box27034_11_gram334_checked

private def box27034_11_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram331_right.bind (run row27034Orientation.signs 12 0xb064604264b042b0b460b260b46363406310429661436340))).map Grid.toRows)
private def box27034_11_gram335_run0 : Option (Grid 12) := box27034_11_gram335_run0Rows.map Grid.ofRows
private theorem box27034_11_gram335_run0_eq : (box27034_11_gram331_right.bind (run row27034Orientation.signs 12 0xb064604264b042b0b460b260b46363406310429661436340)) = box27034_11_gram335_run0 := by decide +kernel

private theorem box27034_11_gram335_run : box27034_11_gram331_right.bind (run row27034Orientation.signs 12 0xb064604264b042b0b460b260b46363406310429661436340) = box27034_11_gram335_run0 :=
  box27034_11_gram335_run0_eq

def box27034_11_gram335 : Tree 12 := .close 12 0xb064604264b042b0b460b260b46363406310429661436340
private theorem box27034_11_gram335_checked : box27034_11_gram335.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram331_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram335_run (by decide +kernel)

def box27034_11_gram331 : Tree 12 := .split 3 0xb430b410b310 4 6 (-48336613357175) box27034_11_gram332 box27034_11_gram335
private theorem box27034_11_gram331_checked : box27034_11_gram331.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram325_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram331_run box27034_11_gram331_left_eq box27034_11_gram331_right_eq box27034_11_gram332_checked box27034_11_gram335_checked

def box27034_11_gram325 : Tree 12 := .split 0 0x0 0 11 (44475290439257) box27034_11_gram326 box27034_11_gram331
private theorem box27034_11_gram325_checked : box27034_11_gram325.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram317_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram325_run box27034_11_gram325_left_eq box27034_11_gram325_right_eq box27034_11_gram326_checked box27034_11_gram331_checked

def box27034_11_gram317 : Tree 12 := .split 1 0x6320 4 6 (-71177256309251) box27034_11_gram318 box27034_11_gram325
private theorem box27034_11_gram317_checked : box27034_11_gram317.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram316_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram317_run box27034_11_gram317_left_eq box27034_11_gram317_right_eq box27034_11_gram318_checked box27034_11_gram325_checked

private def box27034_11_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram316_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_11_gram336_run0 : Option (Grid 12) := box27034_11_gram336_run0Rows.map Grid.ofRows
private theorem box27034_11_gram336_run0_eq : (box27034_11_gram316_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_11_gram336_run0 := by decide +kernel

private theorem box27034_11_gram336_run : box27034_11_gram316_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_11_gram336_run0 :=
  box27034_11_gram336_run0_eq

private def box27034_11_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram336_run0 0 0 4 6 (-71177256309251) false).map Grid.toRows)
private def box27034_11_gram336_left : Option (Grid 12) := box27034_11_gram336_leftRows.map Grid.ofRows
private theorem box27034_11_gram336_left_eq : splitChild? row27034Orientation.signs box27034_11_gram336_run0 0 0 4 6 (-71177256309251) false = box27034_11_gram336_left := by decide +kernel

private def box27034_11_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram336_run0 0 0 4 6 (-71177256309251) true).map Grid.toRows)
private def box27034_11_gram336_right : Option (Grid 12) := box27034_11_gram336_rightRows.map Grid.ofRows
private theorem box27034_11_gram336_right_eq : splitChild? row27034Orientation.signs box27034_11_gram336_run0 0 0 4 6 (-71177256309251) true = box27034_11_gram336_right := by decide +kernel

private def box27034_11_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram336_left.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_11_gram337_run0 : Option (Grid 12) := box27034_11_gram337_run0Rows.map Grid.ofRows
private theorem box27034_11_gram337_run0_eq : (box27034_11_gram336_left.bind (run row27034Orientation.signs 1 0x4296)) = box27034_11_gram337_run0 := by decide +kernel

private theorem box27034_11_gram337_run : box27034_11_gram336_left.bind (run row27034Orientation.signs 1 0x4296) = box27034_11_gram337_run0 :=
  box27034_11_gram337_run0_eq

private def box27034_11_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram337_run0 0 0 0 6 (185380471069630) false).map Grid.toRows)
private def box27034_11_gram337_left : Option (Grid 12) := box27034_11_gram337_leftRows.map Grid.ofRows
private theorem box27034_11_gram337_left_eq : splitChild? row27034Orientation.signs box27034_11_gram337_run0 0 0 0 6 (185380471069630) false = box27034_11_gram337_left := by decide +kernel

private def box27034_11_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram337_run0 0 0 0 6 (185380471069630) true).map Grid.toRows)
private def box27034_11_gram337_right : Option (Grid 12) := box27034_11_gram337_rightRows.map Grid.ofRows
private theorem box27034_11_gram337_right_eq : splitChild? row27034Orientation.signs box27034_11_gram337_run0 0 0 0 6 (185380471069630) true = box27034_11_gram337_right := by decide +kernel

private def box27034_11_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram337_left.bind (run row27034Orientation.signs 7 0x42b0b260b4106310421021606140))).map Grid.toRows)
private def box27034_11_gram338_run0 : Option (Grid 12) := box27034_11_gram338_run0Rows.map Grid.ofRows
private theorem box27034_11_gram338_run0_eq : (box27034_11_gram337_left.bind (run row27034Orientation.signs 7 0x42b0b260b4106310421021606140)) = box27034_11_gram338_run0 := by decide +kernel

private theorem box27034_11_gram338_run : box27034_11_gram337_left.bind (run row27034Orientation.signs 7 0x42b0b260b4106310421021606140) = box27034_11_gram338_run0 :=
  box27034_11_gram338_run0_eq

private def box27034_11_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram338_run0 0 0 4 6 (-94017899261327) false).map Grid.toRows)
private def box27034_11_gram338_left : Option (Grid 12) := box27034_11_gram338_leftRows.map Grid.ofRows
private theorem box27034_11_gram338_left_eq : splitChild? row27034Orientation.signs box27034_11_gram338_run0 0 0 4 6 (-94017899261327) false = box27034_11_gram338_left := by decide +kernel

private def box27034_11_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram338_run0 0 0 4 6 (-94017899261327) true).map Grid.toRows)
private def box27034_11_gram338_right : Option (Grid 12) := box27034_11_gram338_rightRows.map Grid.ofRows
private theorem box27034_11_gram338_right_eq : splitChild? row27034Orientation.signs box27034_11_gram338_run0 0 0 4 6 (-94017899261327) true = box27034_11_gram338_right := by decide +kernel

private def box27034_11_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram338_left.bind (run row27034Orientation.signs 8 0x42969231321093649164426021606140))).map Grid.toRows)
private def box27034_11_gram339_run0 : Option (Grid 12) := box27034_11_gram339_run0Rows.map Grid.ofRows
private theorem box27034_11_gram339_run0_eq : (box27034_11_gram338_left.bind (run row27034Orientation.signs 8 0x42969231321093649164426021606140)) = box27034_11_gram339_run0 := by decide +kernel

private theorem box27034_11_gram339_run : box27034_11_gram338_left.bind (run row27034Orientation.signs 8 0x42969231321093649164426021606140) = box27034_11_gram339_run0 :=
  box27034_11_gram339_run0_eq

def box27034_11_gram339 : Tree 12 := .close 8 0x42969231321093649164426021606140
private theorem box27034_11_gram339_checked : box27034_11_gram339.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram338_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram339_run (by decide +kernel)

private def box27034_11_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram338_right.bind (run row27034Orientation.signs 3 0x429692644260))).map Grid.toRows)
private def box27034_11_gram340_run0 : Option (Grid 12) := box27034_11_gram340_run0Rows.map Grid.ofRows
private theorem box27034_11_gram340_run0_eq : (box27034_11_gram338_right.bind (run row27034Orientation.signs 3 0x429692644260)) = box27034_11_gram340_run0 := by decide +kernel

private theorem box27034_11_gram340_run : box27034_11_gram338_right.bind (run row27034Orientation.signs 3 0x429692644260) = box27034_11_gram340_run0 :=
  box27034_11_gram340_run0_eq

def box27034_11_gram340 : Tree 12 := .close 3 0x429692644260
private theorem box27034_11_gram340_checked : box27034_11_gram340.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram338_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram340_run (by decide +kernel)

def box27034_11_gram338 : Tree 12 := .split 7 0x42b0b260b4106310421021606140 4 6 (-94017899261327) box27034_11_gram339 box27034_11_gram340
private theorem box27034_11_gram338_checked : box27034_11_gram338.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram337_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram338_run box27034_11_gram338_left_eq box27034_11_gram338_right_eq box27034_11_gram339_checked box27034_11_gram340_checked

private def box27034_11_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram337_right.bind (run row27034Orientation.signs 24 0x6420429692b3b963b94242b0b460b2606340b410b3103210936460b2b062b26021606340631060b2b062b26061406120))).map Grid.toRows)
private def box27034_11_gram341_run0 : Option (Grid 12) := box27034_11_gram341_run0Rows.map Grid.ofRows
private theorem box27034_11_gram341_run0_eq : (box27034_11_gram337_right.bind (run row27034Orientation.signs 24 0x6420429692b3b963b94242b0b460b2606340b410b3103210936460b2b062b26021606340631060b2b062b26061406120)) = box27034_11_gram341_run0 := by decide +kernel

private theorem box27034_11_gram341_run : box27034_11_gram337_right.bind (run row27034Orientation.signs 24 0x6420429692b3b963b94242b0b460b2606340b410b3103210936460b2b062b26021606340631060b2b062b26061406120) = box27034_11_gram341_run0 :=
  box27034_11_gram341_run0_eq

def box27034_11_gram341 : Tree 12 := .close 24 0x6420429692b3b963b94242b0b460b2606340b410b3103210936460b2b062b26021606340631060b2b062b26061406120
private theorem box27034_11_gram341_checked : box27034_11_gram341.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram337_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram341_run (by decide +kernel)

def box27034_11_gram337 : Tree 12 := .split 1 0x4296 0 6 (185380471069630) box27034_11_gram338 box27034_11_gram341
private theorem box27034_11_gram337_checked : box27034_11_gram337.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram336_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram337_run box27034_11_gram337_left_eq box27034_11_gram337_right_eq box27034_11_gram338_checked box27034_11_gram341_checked

private theorem box27034_11_gram342_run : box27034_11_gram336_right.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram336_right :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram336_right

private def box27034_11_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram336_right 0 0 0 6 (185380471069630) false).map Grid.toRows)
private def box27034_11_gram342_left : Option (Grid 12) := box27034_11_gram342_leftRows.map Grid.ofRows
private theorem box27034_11_gram342_left_eq : splitChild? row27034Orientation.signs box27034_11_gram336_right 0 0 0 6 (185380471069630) false = box27034_11_gram342_left := by decide +kernel

private def box27034_11_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram336_right 0 0 0 6 (185380471069630) true).map Grid.toRows)
private def box27034_11_gram342_right : Option (Grid 12) := box27034_11_gram342_rightRows.map Grid.ofRows
private theorem box27034_11_gram342_right_eq : splitChild? row27034Orientation.signs box27034_11_gram336_right 0 0 0 6 (185380471069630) true = box27034_11_gram342_right := by decide +kernel

private def box27034_11_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram342_left.bind (run row27034Orientation.signs 9 0x42b0b260b430b4104210b062b26021606140))).map Grid.toRows)
private def box27034_11_gram343_run0 : Option (Grid 12) := box27034_11_gram343_run0Rows.map Grid.ofRows
private theorem box27034_11_gram343_run0_eq : (box27034_11_gram342_left.bind (run row27034Orientation.signs 9 0x42b0b260b430b4104210b062b26021606140)) = box27034_11_gram343_run0 := by decide +kernel

private theorem box27034_11_gram343_run : box27034_11_gram342_left.bind (run row27034Orientation.signs 9 0x42b0b260b430b4104210b062b26021606140) = box27034_11_gram343_run0 :=
  box27034_11_gram343_run0_eq

private def box27034_11_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram343_run0 0 0 4 6 (-48336613357175) false).map Grid.toRows)
private def box27034_11_gram343_left : Option (Grid 12) := box27034_11_gram343_leftRows.map Grid.ofRows
private theorem box27034_11_gram343_left_eq : splitChild? row27034Orientation.signs box27034_11_gram343_run0 0 0 4 6 (-48336613357175) false = box27034_11_gram343_left := by decide +kernel

private def box27034_11_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram343_run0 0 0 4 6 (-48336613357175) true).map Grid.toRows)
private def box27034_11_gram343_right : Option (Grid 12) := box27034_11_gram343_rightRows.map Grid.ofRows
private theorem box27034_11_gram343_right_eq : splitChild? row27034Orientation.signs box27034_11_gram343_run0 0 0 4 6 (-48336613357175) true = box27034_11_gram343_right := by decide +kernel

private def box27034_11_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram343_left.bind (run row27034Orientation.signs 3 0x429692644260))).map Grid.toRows)
private def box27034_11_gram344_run0 : Option (Grid 12) := box27034_11_gram344_run0Rows.map Grid.ofRows
private theorem box27034_11_gram344_run0_eq : (box27034_11_gram343_left.bind (run row27034Orientation.signs 3 0x429692644260)) = box27034_11_gram344_run0 := by decide +kernel

private theorem box27034_11_gram344_run : box27034_11_gram343_left.bind (run row27034Orientation.signs 3 0x429692644260) = box27034_11_gram344_run0 :=
  box27034_11_gram344_run0_eq

def box27034_11_gram344 : Tree 12 := .close 3 0x429692644260
private theorem box27034_11_gram344_checked : box27034_11_gram344.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram343_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram344_run (by decide +kernel)

private def box27034_11_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram343_right.bind (run row27034Orientation.signs 2 0x64204296))).map Grid.toRows)
private def box27034_11_gram345_run0 : Option (Grid 12) := box27034_11_gram345_run0Rows.map Grid.ofRows
private theorem box27034_11_gram345_run0_eq : (box27034_11_gram343_right.bind (run row27034Orientation.signs 2 0x64204296)) = box27034_11_gram345_run0 := by decide +kernel

private theorem box27034_11_gram345_run : box27034_11_gram343_right.bind (run row27034Orientation.signs 2 0x64204296) = box27034_11_gram345_run0 :=
  box27034_11_gram345_run0_eq

def box27034_11_gram345 : Tree 12 := .close 2 0x64204296
private theorem box27034_11_gram345_checked : box27034_11_gram345.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram343_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram345_run (by decide +kernel)

def box27034_11_gram343 : Tree 12 := .split 9 0x42b0b260b430b4104210b062b26021606140 4 6 (-48336613357175) box27034_11_gram344 box27034_11_gram345
private theorem box27034_11_gram343_checked : box27034_11_gram343.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram342_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram343_run box27034_11_gram343_left_eq box27034_11_gram343_right_eq box27034_11_gram344_checked box27034_11_gram345_checked

private def box27034_11_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram342_right.bind (run row27034Orientation.signs 20 0x3194936232b0b3406310926460b2b06242b0b460b260614060b2b062b260b41060b2b062b2606120))).map Grid.toRows)
private def box27034_11_gram346_run0 : Option (Grid 12) := box27034_11_gram346_run0Rows.map Grid.ofRows
private theorem box27034_11_gram346_run0_eq : (box27034_11_gram342_right.bind (run row27034Orientation.signs 20 0x3194936232b0b3406310926460b2b06242b0b460b260614060b2b062b260b41060b2b062b2606120)) = box27034_11_gram346_run0 := by decide +kernel

private theorem box27034_11_gram346_run : box27034_11_gram342_right.bind (run row27034Orientation.signs 20 0x3194936232b0b3406310926460b2b06242b0b460b260614060b2b062b260b41060b2b062b2606120) = box27034_11_gram346_run0 :=
  box27034_11_gram346_run0_eq

def box27034_11_gram346 : Tree 12 := .close 20 0x3194936232b0b3406310926460b2b06242b0b460b260614060b2b062b260b41060b2b062b2606120
private theorem box27034_11_gram346_checked : box27034_11_gram346.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram342_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram346_run (by decide +kernel)

def box27034_11_gram342 : Tree 12 := .split 0 0x0 0 6 (185380471069630) box27034_11_gram343 box27034_11_gram346
private theorem box27034_11_gram342_checked : box27034_11_gram342.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram336_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram342_run box27034_11_gram342_left_eq box27034_11_gram342_right_eq box27034_11_gram343_checked box27034_11_gram346_checked

def box27034_11_gram336 : Tree 12 := .split 1 0x6120 4 6 (-71177256309251) box27034_11_gram337 box27034_11_gram342
private theorem box27034_11_gram336_checked : box27034_11_gram336.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram316_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram336_run box27034_11_gram336_left_eq box27034_11_gram336_right_eq box27034_11_gram337_checked box27034_11_gram342_checked

def box27034_11_gram316 : Tree 12 := .split 0 0x0 0 6 (162539828117554) box27034_11_gram317 box27034_11_gram336
private theorem box27034_11_gram316_checked : box27034_11_gram316.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram315_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram316_run box27034_11_gram316_left_eq box27034_11_gram316_right_eq box27034_11_gram317_checked box27034_11_gram336_checked

private theorem box27034_11_gram347_run : box27034_11_gram315_right.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram315_right :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram315_right

private def box27034_11_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram315_right 0 0 0 6 (162539828117554) false).map Grid.toRows)
private def box27034_11_gram347_left : Option (Grid 12) := box27034_11_gram347_leftRows.map Grid.ofRows
private theorem box27034_11_gram347_left_eq : splitChild? row27034Orientation.signs box27034_11_gram315_right 0 0 0 6 (162539828117554) false = box27034_11_gram347_left := by decide +kernel

private def box27034_11_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram315_right 0 0 0 6 (162539828117554) true).map Grid.toRows)
private def box27034_11_gram347_right : Option (Grid 12) := box27034_11_gram347_rightRows.map Grid.ofRows
private theorem box27034_11_gram347_right_eq : splitChild? row27034Orientation.signs box27034_11_gram315_right 0 0 0 6 (162539828117554) true = box27034_11_gram347_right := by decide +kernel

private theorem box27034_11_gram348_run : box27034_11_gram347_left.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram347_left :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram347_left

private def box27034_11_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram347_left 0 0 4 6 (-71177256309251) false).map Grid.toRows)
private def box27034_11_gram348_left : Option (Grid 12) := box27034_11_gram348_leftRows.map Grid.ofRows
private theorem box27034_11_gram348_left_eq : splitChild? row27034Orientation.signs box27034_11_gram347_left 0 0 4 6 (-71177256309251) false = box27034_11_gram348_left := by decide +kernel

private def box27034_11_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram347_left 0 0 4 6 (-71177256309251) true).map Grid.toRows)
private def box27034_11_gram348_right : Option (Grid 12) := box27034_11_gram348_rightRows.map Grid.ofRows
private theorem box27034_11_gram348_right_eq : splitChild? row27034Orientation.signs box27034_11_gram347_left 0 0 4 6 (-71177256309251) true = box27034_11_gram348_right := by decide +kernel

private def box27034_11_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram348_left.bind (run row27034Orientation.signs 1 0x6140))).map Grid.toRows)
private def box27034_11_gram349_run0 : Option (Grid 12) := box27034_11_gram349_run0Rows.map Grid.ofRows
private theorem box27034_11_gram349_run0_eq : (box27034_11_gram348_left.bind (run row27034Orientation.signs 1 0x6140)) = box27034_11_gram349_run0 := by decide +kernel

private theorem box27034_11_gram349_run : box27034_11_gram348_left.bind (run row27034Orientation.signs 1 0x6140) = box27034_11_gram349_run0 :=
  box27034_11_gram349_run0_eq

private def box27034_11_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram349_run0 0 0 0 11 (91259811462814) false).map Grid.toRows)
private def box27034_11_gram349_left : Option (Grid 12) := box27034_11_gram349_leftRows.map Grid.ofRows
private theorem box27034_11_gram349_left_eq : splitChild? row27034Orientation.signs box27034_11_gram349_run0 0 0 0 11 (91259811462814) false = box27034_11_gram349_left := by decide +kernel

private def box27034_11_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram349_run0 0 0 0 11 (91259811462814) true).map Grid.toRows)
private def box27034_11_gram349_right : Option (Grid 12) := box27034_11_gram349_rightRows.map Grid.ofRows
private theorem box27034_11_gram349_right_eq : splitChild? row27034Orientation.signs box27034_11_gram349_run0 0 0 0 11 (91259811462814) true = box27034_11_gram349_right := by decide +kernel

private def box27034_11_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram349_left.bind (run row27034Orientation.signs 3 0xb430b130b310))).map Grid.toRows)
private def box27034_11_gram350_run0 : Option (Grid 12) := box27034_11_gram350_run0Rows.map Grid.ofRows
private theorem box27034_11_gram350_run0_eq : (box27034_11_gram349_left.bind (run row27034Orientation.signs 3 0xb430b130b310)) = box27034_11_gram350_run0 := by decide +kernel

private theorem box27034_11_gram350_run : box27034_11_gram349_left.bind (run row27034Orientation.signs 3 0xb430b130b310) = box27034_11_gram350_run0 :=
  box27034_11_gram350_run0_eq

private def box27034_11_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram350_run0 0 0 0 6 (139699185165478) false).map Grid.toRows)
private def box27034_11_gram350_left : Option (Grid 12) := box27034_11_gram350_leftRows.map Grid.ofRows
private theorem box27034_11_gram350_left_eq : splitChild? row27034Orientation.signs box27034_11_gram350_run0 0 0 0 6 (139699185165478) false = box27034_11_gram350_left := by decide +kernel

private def box27034_11_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram350_run0 0 0 0 6 (139699185165478) true).map Grid.toRows)
private def box27034_11_gram350_right : Option (Grid 12) := box27034_11_gram350_rightRows.map Grid.ofRows
private theorem box27034_11_gram350_right_eq : splitChild? row27034Orientation.signs box27034_11_gram350_run0 0 0 0 6 (139699185165478) true = box27034_11_gram350_right := by decide +kernel

private def box27034_11_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram350_left.bind (run row27034Orientation.signs 16 0x429692b3b963b34142b0b460b160614032109364b463614321b0b26063406310))).map Grid.toRows)
private def box27034_11_gram351_run0 : Option (Grid 12) := box27034_11_gram351_run0Rows.map Grid.ofRows
private theorem box27034_11_gram351_run0_eq : (box27034_11_gram350_left.bind (run row27034Orientation.signs 16 0x429692b3b963b34142b0b460b160614032109364b463614321b0b26063406310)) = box27034_11_gram351_run0 := by decide +kernel

private theorem box27034_11_gram351_run : box27034_11_gram350_left.bind (run row27034Orientation.signs 16 0x429692b3b963b34142b0b460b160614032109364b463614321b0b26063406310) = box27034_11_gram351_run0 :=
  box27034_11_gram351_run0_eq

def box27034_11_gram351 : Tree 12 := .close 16 0x429692b3b963b34142b0b460b160614032109364b463614321b0b26063406310
private theorem box27034_11_gram351_checked : box27034_11_gram351.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram350_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram351_run (by decide +kernel)

private def box27034_11_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram350_right.bind (run row27034Orientation.signs 9 0x4296926442b0b460b46363406310b2606120))).map Grid.toRows)
private def box27034_11_gram352_run0 : Option (Grid 12) := box27034_11_gram352_run0Rows.map Grid.ofRows
private theorem box27034_11_gram352_run0_eq : (box27034_11_gram350_right.bind (run row27034Orientation.signs 9 0x4296926442b0b460b46363406310b2606120)) = box27034_11_gram352_run0 := by decide +kernel

private theorem box27034_11_gram352_run : box27034_11_gram350_right.bind (run row27034Orientation.signs 9 0x4296926442b0b460b46363406310b2606120) = box27034_11_gram352_run0 :=
  box27034_11_gram352_run0_eq

def box27034_11_gram352 : Tree 12 := .close 9 0x4296926442b0b460b46363406310b2606120
private theorem box27034_11_gram352_checked : box27034_11_gram352.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram350_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram352_run (by decide +kernel)

def box27034_11_gram350 : Tree 12 := .split 3 0xb430b130b310 0 6 (139699185165478) box27034_11_gram351 box27034_11_gram352
private theorem box27034_11_gram350_checked : box27034_11_gram350.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram349_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram350_run box27034_11_gram350_left_eq box27034_11_gram350_right_eq box27034_11_gram351_checked box27034_11_gram352_checked

private def box27034_11_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram349_right.bind (run row27034Orientation.signs 2 0xb430b310))).map Grid.toRows)
private def box27034_11_gram353_run0 : Option (Grid 12) := box27034_11_gram353_run0Rows.map Grid.ofRows
private theorem box27034_11_gram353_run0_eq : (box27034_11_gram349_right.bind (run row27034Orientation.signs 2 0xb430b310)) = box27034_11_gram353_run0 := by decide +kernel

private theorem box27034_11_gram353_run : box27034_11_gram349_right.bind (run row27034Orientation.signs 2 0xb430b310) = box27034_11_gram353_run0 :=
  box27034_11_gram353_run0_eq

private def box27034_11_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram353_run0 0 0 0 6 (139699185165478) false).map Grid.toRows)
private def box27034_11_gram353_left : Option (Grid 12) := box27034_11_gram353_leftRows.map Grid.ofRows
private theorem box27034_11_gram353_left_eq : splitChild? row27034Orientation.signs box27034_11_gram353_run0 0 0 0 6 (139699185165478) false = box27034_11_gram353_left := by decide +kernel

private def box27034_11_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram353_run0 0 0 0 6 (139699185165478) true).map Grid.toRows)
private def box27034_11_gram353_right : Option (Grid 12) := box27034_11_gram353_rightRows.map Grid.ofRows
private theorem box27034_11_gram353_right_eq : splitChild? row27034Orientation.signs box27034_11_gram353_run0 0 0 0 6 (139699185165478) true = box27034_11_gram353_right := by decide +kernel

private def box27034_11_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram353_left.bind (run row27034Orientation.signs 4 0xb064b46363406310))).map Grid.toRows)
private def box27034_11_gram354_run0 : Option (Grid 12) := box27034_11_gram354_run0Rows.map Grid.ofRows
private theorem box27034_11_gram354_run0_eq : (box27034_11_gram353_left.bind (run row27034Orientation.signs 4 0xb064b46363406310)) = box27034_11_gram354_run0 := by decide +kernel

private theorem box27034_11_gram354_run : box27034_11_gram353_left.bind (run row27034Orientation.signs 4 0xb064b46363406310) = box27034_11_gram354_run0 :=
  box27034_11_gram354_run0_eq

def box27034_11_gram354 : Tree 12 := .close 4 0xb064b46363406310
private theorem box27034_11_gram354_checked : box27034_11_gram354.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram353_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram354_run (by decide +kernel)

private def box27034_11_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram353_right.bind (run row27034Orientation.signs 18 0x209692b490b4b96492b3b96364b042b0b4609364b46363406310321090b621b0b2606120))).map Grid.toRows)
private def box27034_11_gram355_run0 : Option (Grid 12) := box27034_11_gram355_run0Rows.map Grid.ofRows
private theorem box27034_11_gram355_run0_eq : (box27034_11_gram353_right.bind (run row27034Orientation.signs 18 0x209692b490b4b96492b3b96364b042b0b4609364b46363406310321090b621b0b2606120)) = box27034_11_gram355_run0 := by decide +kernel

private theorem box27034_11_gram355_run : box27034_11_gram353_right.bind (run row27034Orientation.signs 18 0x209692b490b4b96492b3b96364b042b0b4609364b46363406310321090b621b0b2606120) = box27034_11_gram355_run0 :=
  box27034_11_gram355_run0_eq

def box27034_11_gram355 : Tree 12 := .close 18 0x209692b490b4b96492b3b96364b042b0b4609364b46363406310321090b621b0b2606120
private theorem box27034_11_gram355_checked : box27034_11_gram355.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram353_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram355_run (by decide +kernel)

def box27034_11_gram353 : Tree 12 := .split 2 0xb430b310 0 6 (139699185165478) box27034_11_gram354 box27034_11_gram355
private theorem box27034_11_gram353_checked : box27034_11_gram353.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram349_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram353_run box27034_11_gram353_left_eq box27034_11_gram353_right_eq box27034_11_gram354_checked box27034_11_gram355_checked

def box27034_11_gram349 : Tree 12 := .split 1 0x6140 0 11 (91259811462814) box27034_11_gram350 box27034_11_gram353
private theorem box27034_11_gram349_checked : box27034_11_gram349.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram348_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram349_run box27034_11_gram349_left_eq box27034_11_gram349_right_eq box27034_11_gram350_checked box27034_11_gram353_checked

private theorem box27034_11_gram356_run : box27034_11_gram348_right.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram348_right :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram348_right

private def box27034_11_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram348_right 0 0 0 11 (91259811462814) false).map Grid.toRows)
private def box27034_11_gram356_left : Option (Grid 12) := box27034_11_gram356_leftRows.map Grid.ofRows
private theorem box27034_11_gram356_left_eq : splitChild? row27034Orientation.signs box27034_11_gram348_right 0 0 0 11 (91259811462814) false = box27034_11_gram356_left := by decide +kernel

private def box27034_11_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram348_right 0 0 0 11 (91259811462814) true).map Grid.toRows)
private def box27034_11_gram356_right : Option (Grid 12) := box27034_11_gram356_rightRows.map Grid.ofRows
private theorem box27034_11_gram356_right_eq : splitChild? row27034Orientation.signs box27034_11_gram348_right 0 0 0 11 (91259811462814) true = box27034_11_gram356_right := by decide +kernel

private def box27034_11_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram356_left.bind (run row27034Orientation.signs 7 0x42b0421021b0b260b430b130b410))).map Grid.toRows)
private def box27034_11_gram357_run0 : Option (Grid 12) := box27034_11_gram357_run0Rows.map Grid.ofRows
private theorem box27034_11_gram357_run0_eq : (box27034_11_gram356_left.bind (run row27034Orientation.signs 7 0x42b0421021b0b260b430b130b410)) = box27034_11_gram357_run0 := by decide +kernel

private theorem box27034_11_gram357_run : box27034_11_gram356_left.bind (run row27034Orientation.signs 7 0x42b0421021b0b260b430b130b410) = box27034_11_gram357_run0 :=
  box27034_11_gram357_run0_eq

private def box27034_11_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram357_run0 0 0 4 6 (-48336613357175) false).map Grid.toRows)
private def box27034_11_gram357_left : Option (Grid 12) := box27034_11_gram357_leftRows.map Grid.ofRows
private theorem box27034_11_gram357_left_eq : splitChild? row27034Orientation.signs box27034_11_gram357_run0 0 0 4 6 (-48336613357175) false = box27034_11_gram357_left := by decide +kernel

private def box27034_11_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram357_run0 0 0 4 6 (-48336613357175) true).map Grid.toRows)
private def box27034_11_gram357_right : Option (Grid 12) := box27034_11_gram357_rightRows.map Grid.ofRows
private theorem box27034_11_gram357_right_eq : splitChild? row27034Orientation.signs box27034_11_gram357_run0 0 0 4 6 (-48336613357175) true = box27034_11_gram357_right := by decide +kernel

private def box27034_11_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram357_left.bind (run row27034Orientation.signs 3 0x642042969264))).map Grid.toRows)
private def box27034_11_gram358_run0 : Option (Grid 12) := box27034_11_gram358_run0Rows.map Grid.ofRows
private theorem box27034_11_gram358_run0_eq : (box27034_11_gram357_left.bind (run row27034Orientation.signs 3 0x642042969264)) = box27034_11_gram358_run0 := by decide +kernel

private theorem box27034_11_gram358_run : box27034_11_gram357_left.bind (run row27034Orientation.signs 3 0x642042969264) = box27034_11_gram358_run0 :=
  box27034_11_gram358_run0_eq

def box27034_11_gram358 : Tree 12 := .close 3 0x642042969264
private theorem box27034_11_gram358_checked : box27034_11_gram358.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram357_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram358_run (by decide +kernel)

private def box27034_11_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram357_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_11_gram359_run0 : Option (Grid 12) := box27034_11_gram359_run0Rows.map Grid.ofRows
private theorem box27034_11_gram359_run0_eq : (box27034_11_gram357_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_11_gram359_run0 := by decide +kernel

private theorem box27034_11_gram359_run : box27034_11_gram357_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_11_gram359_run0 :=
  box27034_11_gram359_run0_eq

def box27034_11_gram359 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_11_gram359_checked : box27034_11_gram359.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram357_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram359_run (by decide +kernel)

def box27034_11_gram357 : Tree 12 := .split 7 0x42b0421021b0b260b430b130b410 4 6 (-48336613357175) box27034_11_gram358 box27034_11_gram359
private theorem box27034_11_gram357_checked : box27034_11_gram357.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram356_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram357_run box27034_11_gram357_left_eq box27034_11_gram357_right_eq box27034_11_gram358_checked box27034_11_gram359_checked

private def box27034_11_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram356_right.bind (run row27034Orientation.signs 8 0x6420421042b621b0b460b260b430b130))).map Grid.toRows)
private def box27034_11_gram360_run0 : Option (Grid 12) := box27034_11_gram360_run0Rows.map Grid.ofRows
private theorem box27034_11_gram360_run0_eq : (box27034_11_gram356_right.bind (run row27034Orientation.signs 8 0x6420421042b621b0b460b260b430b130)) = box27034_11_gram360_run0 := by decide +kernel

private theorem box27034_11_gram360_run : box27034_11_gram356_right.bind (run row27034Orientation.signs 8 0x6420421042b621b0b460b260b430b130) = box27034_11_gram360_run0 :=
  box27034_11_gram360_run0_eq

def box27034_11_gram360 : Tree 12 := .close 8 0x6420421042b621b0b460b260b430b130
private theorem box27034_11_gram360_checked : box27034_11_gram360.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram356_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram360_run (by decide +kernel)

def box27034_11_gram356 : Tree 12 := .split 0 0x0 0 11 (91259811462814) box27034_11_gram357 box27034_11_gram360
private theorem box27034_11_gram356_checked : box27034_11_gram356.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram348_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram356_run box27034_11_gram356_left_eq box27034_11_gram356_right_eq box27034_11_gram357_checked box27034_11_gram360_checked

def box27034_11_gram348 : Tree 12 := .split 0 0x0 4 6 (-71177256309251) box27034_11_gram349 box27034_11_gram356
private theorem box27034_11_gram348_checked : box27034_11_gram348.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram347_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram348_run box27034_11_gram348_left_eq box27034_11_gram348_right_eq box27034_11_gram349_checked box27034_11_gram356_checked

private def box27034_11_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram347_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_11_gram361_run0 : Option (Grid 12) := box27034_11_gram361_run0Rows.map Grid.ofRows
private theorem box27034_11_gram361_run0_eq : (box27034_11_gram347_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_11_gram361_run0 := by decide +kernel

private theorem box27034_11_gram361_run : box27034_11_gram347_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_11_gram361_run0 :=
  box27034_11_gram361_run0_eq

private def box27034_11_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram361_run0 0 0 4 6 (-71177256309251) false).map Grid.toRows)
private def box27034_11_gram361_left : Option (Grid 12) := box27034_11_gram361_leftRows.map Grid.ofRows
private theorem box27034_11_gram361_left_eq : splitChild? row27034Orientation.signs box27034_11_gram361_run0 0 0 4 6 (-71177256309251) false = box27034_11_gram361_left := by decide +kernel

private def box27034_11_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram361_run0 0 0 4 6 (-71177256309251) true).map Grid.toRows)
private def box27034_11_gram361_right : Option (Grid 12) := box27034_11_gram361_rightRows.map Grid.ofRows
private theorem box27034_11_gram361_right_eq : splitChild? row27034Orientation.signs box27034_11_gram361_run0 0 0 4 6 (-71177256309251) true = box27034_11_gram361_right := by decide +kernel

private def box27034_11_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram361_left.bind (run row27034Orientation.signs 2 0x42966140))).map Grid.toRows)
private def box27034_11_gram362_run0 : Option (Grid 12) := box27034_11_gram362_run0Rows.map Grid.ofRows
private theorem box27034_11_gram362_run0_eq : (box27034_11_gram361_left.bind (run row27034Orientation.signs 2 0x42966140)) = box27034_11_gram362_run0 := by decide +kernel

private theorem box27034_11_gram362_run : box27034_11_gram361_left.bind (run row27034Orientation.signs 2 0x42966140) = box27034_11_gram362_run0 :=
  box27034_11_gram362_run0_eq

private def box27034_11_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram362_run0 0 0 0 11 (91259811462814) false).map Grid.toRows)
private def box27034_11_gram362_left : Option (Grid 12) := box27034_11_gram362_leftRows.map Grid.ofRows
private theorem box27034_11_gram362_left_eq : splitChild? row27034Orientation.signs box27034_11_gram362_run0 0 0 0 11 (91259811462814) false = box27034_11_gram362_left := by decide +kernel

private def box27034_11_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram362_run0 0 0 0 11 (91259811462814) true).map Grid.toRows)
private def box27034_11_gram362_right : Option (Grid 12) := box27034_11_gram362_rightRows.map Grid.ofRows
private theorem box27034_11_gram362_right_eq : splitChild? row27034Orientation.signs box27034_11_gram362_run0 0 0 0 11 (91259811462814) true = box27034_11_gram362_right := by decide +kernel

private def box27034_11_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram362_left.bind (run row27034Orientation.signs 7 0x42314210321021b0b260b430b130))).map Grid.toRows)
private def box27034_11_gram363_run0 : Option (Grid 12) := box27034_11_gram363_run0Rows.map Grid.ofRows
private theorem box27034_11_gram363_run0_eq : (box27034_11_gram362_left.bind (run row27034Orientation.signs 7 0x42314210321021b0b260b430b130)) = box27034_11_gram363_run0 := by decide +kernel

private theorem box27034_11_gram363_run : box27034_11_gram362_left.bind (run row27034Orientation.signs 7 0x42314210321021b0b260b430b130) = box27034_11_gram363_run0 :=
  box27034_11_gram363_run0_eq

private def box27034_11_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram363_run0 0 0 0 6 (185380471069630) false).map Grid.toRows)
private def box27034_11_gram363_left : Option (Grid 12) := box27034_11_gram363_leftRows.map Grid.ofRows
private theorem box27034_11_gram363_left_eq : splitChild? row27034Orientation.signs box27034_11_gram363_run0 0 0 0 6 (185380471069630) false = box27034_11_gram363_left := by decide +kernel

private def box27034_11_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram363_run0 0 0 0 6 (185380471069630) true).map Grid.toRows)
private def box27034_11_gram363_right : Option (Grid 12) := box27034_11_gram363_rightRows.map Grid.ofRows
private theorem box27034_11_gram363_right_eq : splitChild? row27034Orientation.signs box27034_11_gram363_run0 0 0 0 6 (185380471069630) true = box27034_11_gram363_right := by decide +kernel

private def box27034_11_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram363_left.bind (run row27034Orientation.signs 22 0x6294926492b3b963b942b3406340b2403240b420642042969364926442b0b4606340b4106310b260b1606140))).map Grid.toRows)
private def box27034_11_gram364_run0 : Option (Grid 12) := box27034_11_gram364_run0Rows.map Grid.ofRows
private theorem box27034_11_gram364_run0_eq : (box27034_11_gram363_left.bind (run row27034Orientation.signs 22 0x6294926492b3b963b942b3406340b2403240b420642042969364926442b0b4606340b4106310b260b1606140)) = box27034_11_gram364_run0 := by decide +kernel

private theorem box27034_11_gram364_run : box27034_11_gram363_left.bind (run row27034Orientation.signs 22 0x6294926492b3b963b942b3406340b2403240b420642042969364926442b0b4606340b4106310b260b1606140) = box27034_11_gram364_run0 :=
  box27034_11_gram364_run0_eq

def box27034_11_gram364 : Tree 12 := .close 22 0x6294926492b3b963b942b3406340b2403240b420642042969364926442b0b4606340b4106310b260b1606140
private theorem box27034_11_gram364_checked : box27034_11_gram364.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram363_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram364_run (by decide +kernel)

private def box27034_11_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram363_right.bind (run row27034Orientation.signs 5 0x631060b2b26061406120))).map Grid.toRows)
private def box27034_11_gram365_run0 : Option (Grid 12) := box27034_11_gram365_run0Rows.map Grid.ofRows
private theorem box27034_11_gram365_run0_eq : (box27034_11_gram363_right.bind (run row27034Orientation.signs 5 0x631060b2b26061406120)) = box27034_11_gram365_run0 := by decide +kernel

private theorem box27034_11_gram365_run : box27034_11_gram363_right.bind (run row27034Orientation.signs 5 0x631060b2b26061406120) = box27034_11_gram365_run0 :=
  box27034_11_gram365_run0_eq

private def box27034_11_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram365_run0 0 0 4 6 (-94017899261327) false).map Grid.toRows)
private def box27034_11_gram365_left : Option (Grid 12) := box27034_11_gram365_leftRows.map Grid.ofRows
private theorem box27034_11_gram365_left_eq : splitChild? row27034Orientation.signs box27034_11_gram365_run0 0 0 4 6 (-94017899261327) false = box27034_11_gram365_left := by decide +kernel

private def box27034_11_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram365_run0 0 0 4 6 (-94017899261327) true).map Grid.toRows)
private def box27034_11_gram365_right : Option (Grid 12) := box27034_11_gram365_rightRows.map Grid.ofRows
private theorem box27034_11_gram365_right_eq : splitChild? row27034Orientation.signs box27034_11_gram365_run0 0 0 4 6 (-94017899261327) true = box27034_11_gram365_right := by decide +kernel

private def box27034_11_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram365_left.bind (run row27034Orientation.signs 20 0x42969231423121b0b140b420321042969364923121b0b1406310321093649164b460216063406140))).map Grid.toRows)
private def box27034_11_gram366_run0 : Option (Grid 12) := box27034_11_gram366_run0Rows.map Grid.ofRows
private theorem box27034_11_gram366_run0_eq : (box27034_11_gram365_left.bind (run row27034Orientation.signs 20 0x42969231423121b0b140b420321042969364923121b0b1406310321093649164b460216063406140)) = box27034_11_gram366_run0 := by decide +kernel

private theorem box27034_11_gram366_run : box27034_11_gram365_left.bind (run row27034Orientation.signs 20 0x42969231423121b0b140b420321042969364923121b0b1406310321093649164b460216063406140) = box27034_11_gram366_run0 :=
  box27034_11_gram366_run0_eq

def box27034_11_gram366 : Tree 12 := .close 20 0x42969231423121b0b140b420321042969364923121b0b1406310321093649164b460216063406140
private theorem box27034_11_gram366_checked : box27034_11_gram366.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram365_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram366_run (by decide +kernel)

private def box27034_11_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram365_right.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_11_gram367_run0 : Option (Grid 12) := box27034_11_gram367_run0Rows.map Grid.ofRows
private theorem box27034_11_gram367_run0_eq : (box27034_11_gram365_right.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_11_gram367_run0 := by decide +kernel

private theorem box27034_11_gram367_run : box27034_11_gram365_right.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_11_gram367_run0 :=
  box27034_11_gram367_run0_eq

def box27034_11_gram367 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_11_gram367_checked : box27034_11_gram367.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram365_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram367_run (by decide +kernel)

def box27034_11_gram365 : Tree 12 := .split 5 0x631060b2b26061406120 4 6 (-94017899261327) box27034_11_gram366 box27034_11_gram367
private theorem box27034_11_gram365_checked : box27034_11_gram365.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram363_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram365_run box27034_11_gram365_left_eq box27034_11_gram365_right_eq box27034_11_gram366_checked box27034_11_gram367_checked

def box27034_11_gram363 : Tree 12 := .split 7 0x42314210321021b0b260b430b130 0 6 (185380471069630) box27034_11_gram364 box27034_11_gram365
private theorem box27034_11_gram363_checked : box27034_11_gram363.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram362_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram363_run box27034_11_gram363_left_eq box27034_11_gram363_right_eq box27034_11_gram364_checked box27034_11_gram365_checked

private def box27034_11_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram362_right.bind (run row27034Orientation.signs 2 0xb430b130))).map Grid.toRows)
private def box27034_11_gram368_run0 : Option (Grid 12) := box27034_11_gram368_run0Rows.map Grid.ofRows
private theorem box27034_11_gram368_run0_eq : (box27034_11_gram362_right.bind (run row27034Orientation.signs 2 0xb430b130)) = box27034_11_gram368_run0 := by decide +kernel

private theorem box27034_11_gram368_run : box27034_11_gram362_right.bind (run row27034Orientation.signs 2 0xb430b130) = box27034_11_gram368_run0 :=
  box27034_11_gram368_run0_eq

private def box27034_11_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram368_run0 0 0 0 6 (185380471069630) false).map Grid.toRows)
private def box27034_11_gram368_left : Option (Grid 12) := box27034_11_gram368_leftRows.map Grid.ofRows
private theorem box27034_11_gram368_left_eq : splitChild? row27034Orientation.signs box27034_11_gram368_run0 0 0 0 6 (185380471069630) false = box27034_11_gram368_left := by decide +kernel

private def box27034_11_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram368_run0 0 0 0 6 (185380471069630) true).map Grid.toRows)
private def box27034_11_gram368_right : Option (Grid 12) := box27034_11_gram368_rightRows.map Grid.ofRows
private theorem box27034_11_gram368_right_eq : splitChild? row27034Orientation.signs box27034_11_gram368_run0 0 0 0 6 (185380471069630) true = box27034_11_gram368_right := by decide +kernel

private def box27034_11_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram368_left.bind (run row27034Orientation.signs 16 0x429692b3b96342b0b460b410b31063103210936421b0b260b160634061406310))).map Grid.toRows)
private def box27034_11_gram369_run0 : Option (Grid 12) := box27034_11_gram369_run0Rows.map Grid.ofRows
private theorem box27034_11_gram369_run0_eq : (box27034_11_gram368_left.bind (run row27034Orientation.signs 16 0x429692b3b96342b0b460b410b31063103210936421b0b260b160634061406310)) = box27034_11_gram369_run0 := by decide +kernel

private theorem box27034_11_gram369_run : box27034_11_gram368_left.bind (run row27034Orientation.signs 16 0x429692b3b96342b0b460b410b31063103210936421b0b260b160634061406310) = box27034_11_gram369_run0 :=
  box27034_11_gram369_run0_eq

def box27034_11_gram369 : Tree 12 := .close 16 0x429692b3b96342b0b460b410b31063103210936421b0b260b160634061406310
private theorem box27034_11_gram369_checked : box27034_11_gram369.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram368_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram369_run (by decide +kernel)

private def box27034_11_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram368_right.bind (run row27034Orientation.signs 11 0x423142b0b410b310321021b0b1206310b26061406120))).map Grid.toRows)
private def box27034_11_gram370_run0 : Option (Grid 12) := box27034_11_gram370_run0Rows.map Grid.ofRows
private theorem box27034_11_gram370_run0_eq : (box27034_11_gram368_right.bind (run row27034Orientation.signs 11 0x423142b0b410b310321021b0b1206310b26061406120)) = box27034_11_gram370_run0 := by decide +kernel

private theorem box27034_11_gram370_run : box27034_11_gram368_right.bind (run row27034Orientation.signs 11 0x423142b0b410b310321021b0b1206310b26061406120) = box27034_11_gram370_run0 :=
  box27034_11_gram370_run0_eq

private def box27034_11_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram370_run0 0 0 4 6 (-94017899261327) false).map Grid.toRows)
private def box27034_11_gram370_left : Option (Grid 12) := box27034_11_gram370_leftRows.map Grid.ofRows
private theorem box27034_11_gram370_left_eq : splitChild? row27034Orientation.signs box27034_11_gram370_run0 0 0 4 6 (-94017899261327) false = box27034_11_gram370_left := by decide +kernel

private def box27034_11_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram370_run0 0 0 4 6 (-94017899261327) true).map Grid.toRows)
private def box27034_11_gram370_right : Option (Grid 12) := box27034_11_gram370_rightRows.map Grid.ofRows
private theorem box27034_11_gram370_right_eq : splitChild? row27034Orientation.signs box27034_11_gram370_run0 0 0 4 6 (-94017899261327) true = box27034_11_gram370_right := by decide +kernel

private def box27034_11_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram370_left.bind (run row27034Orientation.signs 6 0x6240429692b3b96493646340))).map Grid.toRows)
private def box27034_11_gram371_run0 : Option (Grid 12) := box27034_11_gram371_run0Rows.map Grid.ofRows
private theorem box27034_11_gram371_run0_eq : (box27034_11_gram370_left.bind (run row27034Orientation.signs 6 0x6240429692b3b96493646340)) = box27034_11_gram371_run0 := by decide +kernel

private theorem box27034_11_gram371_run : box27034_11_gram370_left.bind (run row27034Orientation.signs 6 0x6240429692b3b96493646340) = box27034_11_gram371_run0 :=
  box27034_11_gram371_run0_eq

def box27034_11_gram371 : Tree 12 := .close 6 0x6240429692b3b96493646340
private theorem box27034_11_gram371_checked : box27034_11_gram371.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram370_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram371_run (by decide +kernel)

private def box27034_11_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram370_right.bind (run row27034Orientation.signs 4 0x6240429692644260))).map Grid.toRows)
private def box27034_11_gram372_run0 : Option (Grid 12) := box27034_11_gram372_run0Rows.map Grid.ofRows
private theorem box27034_11_gram372_run0_eq : (box27034_11_gram370_right.bind (run row27034Orientation.signs 4 0x6240429692644260)) = box27034_11_gram372_run0 := by decide +kernel

private theorem box27034_11_gram372_run : box27034_11_gram370_right.bind (run row27034Orientation.signs 4 0x6240429692644260) = box27034_11_gram372_run0 :=
  box27034_11_gram372_run0_eq

def box27034_11_gram372 : Tree 12 := .close 4 0x6240429692644260
private theorem box27034_11_gram372_checked : box27034_11_gram372.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram370_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram372_run (by decide +kernel)

def box27034_11_gram370 : Tree 12 := .split 11 0x423142b0b410b310321021b0b1206310b26061406120 4 6 (-94017899261327) box27034_11_gram371 box27034_11_gram372
private theorem box27034_11_gram370_checked : box27034_11_gram370.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram368_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram370_run box27034_11_gram370_left_eq box27034_11_gram370_right_eq box27034_11_gram371_checked box27034_11_gram372_checked

def box27034_11_gram368 : Tree 12 := .split 2 0xb430b130 0 6 (185380471069630) box27034_11_gram369 box27034_11_gram370
private theorem box27034_11_gram368_checked : box27034_11_gram368.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram362_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram368_run box27034_11_gram368_left_eq box27034_11_gram368_right_eq box27034_11_gram369_checked box27034_11_gram370_checked

def box27034_11_gram362 : Tree 12 := .split 2 0x42966140 0 11 (91259811462814) box27034_11_gram363 box27034_11_gram368
private theorem box27034_11_gram362_checked : box27034_11_gram362.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram361_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram362_run box27034_11_gram362_left_eq box27034_11_gram362_right_eq box27034_11_gram363_checked box27034_11_gram368_checked

private theorem box27034_11_gram373_run : box27034_11_gram361_right.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram361_right :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram361_right

private def box27034_11_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram361_right 0 0 0 11 (91259811462814) false).map Grid.toRows)
private def box27034_11_gram373_left : Option (Grid 12) := box27034_11_gram373_leftRows.map Grid.ofRows
private theorem box27034_11_gram373_left_eq : splitChild? row27034Orientation.signs box27034_11_gram361_right 0 0 0 11 (91259811462814) false = box27034_11_gram373_left := by decide +kernel

private def box27034_11_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram361_right 0 0 0 11 (91259811462814) true).map Grid.toRows)
private def box27034_11_gram373_right : Option (Grid 12) := box27034_11_gram373_rightRows.map Grid.ofRows
private theorem box27034_11_gram373_right_eq : splitChild? row27034Orientation.signs box27034_11_gram361_right 0 0 0 11 (91259811462814) true = box27034_11_gram373_right := by decide +kernel

private def box27034_11_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram373_left.bind (run row27034Orientation.signs 2 0xb430b310))).map Grid.toRows)
private def box27034_11_gram374_run0 : Option (Grid 12) := box27034_11_gram374_run0Rows.map Grid.ofRows
private theorem box27034_11_gram374_run0_eq : (box27034_11_gram373_left.bind (run row27034Orientation.signs 2 0xb430b310)) = box27034_11_gram374_run0 := by decide +kernel

private theorem box27034_11_gram374_run : box27034_11_gram373_left.bind (run row27034Orientation.signs 2 0xb430b310) = box27034_11_gram374_run0 :=
  box27034_11_gram374_run0_eq

private def box27034_11_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram374_run0 0 0 0 6 (185380471069630) false).map Grid.toRows)
private def box27034_11_gram374_left : Option (Grid 12) := box27034_11_gram374_leftRows.map Grid.ofRows
private theorem box27034_11_gram374_left_eq : splitChild? row27034Orientation.signs box27034_11_gram374_run0 0 0 0 6 (185380471069630) false = box27034_11_gram374_left := by decide +kernel

private def box27034_11_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram374_run0 0 0 0 6 (185380471069630) true).map Grid.toRows)
private def box27034_11_gram374_right : Option (Grid 12) := box27034_11_gram374_rightRows.map Grid.ofRows
private theorem box27034_11_gram374_right_eq : splitChild? row27034Orientation.signs box27034_11_gram374_run0 0 0 0 6 (185380471069630) true = box27034_11_gram374_right := by decide +kernel

private def box27034_11_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram374_left.bind (run row27034Orientation.signs 9 0x4296926464b042b0b460b463b26063406310))).map Grid.toRows)
private def box27034_11_gram375_run0 : Option (Grid 12) := box27034_11_gram375_run0Rows.map Grid.ofRows
private theorem box27034_11_gram375_run0_eq : (box27034_11_gram374_left.bind (run row27034Orientation.signs 9 0x4296926464b042b0b460b463b26063406310)) = box27034_11_gram375_run0 := by decide +kernel

private theorem box27034_11_gram375_run : box27034_11_gram374_left.bind (run row27034Orientation.signs 9 0x4296926464b042b0b460b463b26063406310) = box27034_11_gram375_run0 :=
  box27034_11_gram375_run0_eq

def box27034_11_gram375 : Tree 12 := .close 9 0x4296926464b042b0b460b463b26063406310
private theorem box27034_11_gram375_checked : box27034_11_gram375.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram374_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram375_run (by decide +kernel)

private def box27034_11_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram374_right.bind (run row27034Orientation.signs 7 0x42b0b460b260b410b16061406120))).map Grid.toRows)
private def box27034_11_gram376_run0 : Option (Grid 12) := box27034_11_gram376_run0Rows.map Grid.ofRows
private theorem box27034_11_gram376_run0_eq : (box27034_11_gram374_right.bind (run row27034Orientation.signs 7 0x42b0b460b260b410b16061406120)) = box27034_11_gram376_run0 := by decide +kernel

private theorem box27034_11_gram376_run : box27034_11_gram374_right.bind (run row27034Orientation.signs 7 0x42b0b460b260b410b16061406120) = box27034_11_gram376_run0 :=
  box27034_11_gram376_run0_eq

private def box27034_11_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram376_run0 0 0 4 6 (-48336613357175) false).map Grid.toRows)
private def box27034_11_gram376_left : Option (Grid 12) := box27034_11_gram376_leftRows.map Grid.ofRows
private theorem box27034_11_gram376_left_eq : splitChild? row27034Orientation.signs box27034_11_gram376_run0 0 0 4 6 (-48336613357175) false = box27034_11_gram376_left := by decide +kernel

private def box27034_11_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram376_run0 0 0 4 6 (-48336613357175) true).map Grid.toRows)
private def box27034_11_gram376_right : Option (Grid 12) := box27034_11_gram376_rightRows.map Grid.ofRows
private theorem box27034_11_gram376_right_eq : splitChild? row27034Orientation.signs box27034_11_gram376_run0 0 0 4 6 (-48336613357175) true = box27034_11_gram376_right := by decide +kernel

private def box27034_11_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram376_left.bind (run row27034Orientation.signs 2 0x42969264))).map Grid.toRows)
private def box27034_11_gram377_run0 : Option (Grid 12) := box27034_11_gram377_run0Rows.map Grid.ofRows
private theorem box27034_11_gram377_run0_eq : (box27034_11_gram376_left.bind (run row27034Orientation.signs 2 0x42969264)) = box27034_11_gram377_run0 := by decide +kernel

private theorem box27034_11_gram377_run : box27034_11_gram376_left.bind (run row27034Orientation.signs 2 0x42969264) = box27034_11_gram377_run0 :=
  box27034_11_gram377_run0_eq

def box27034_11_gram377 : Tree 12 := .close 2 0x42969264
private theorem box27034_11_gram377_checked : box27034_11_gram377.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram376_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram377_run (by decide +kernel)

private def box27034_11_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram376_right.bind (run row27034Orientation.signs 2 0x64204296))).map Grid.toRows)
private def box27034_11_gram378_run0 : Option (Grid 12) := box27034_11_gram378_run0Rows.map Grid.ofRows
private theorem box27034_11_gram378_run0_eq : (box27034_11_gram376_right.bind (run row27034Orientation.signs 2 0x64204296)) = box27034_11_gram378_run0 := by decide +kernel

private theorem box27034_11_gram378_run : box27034_11_gram376_right.bind (run row27034Orientation.signs 2 0x64204296) = box27034_11_gram378_run0 :=
  box27034_11_gram378_run0_eq

def box27034_11_gram378 : Tree 12 := .close 2 0x64204296
private theorem box27034_11_gram378_checked : box27034_11_gram378.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram376_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram378_run (by decide +kernel)

def box27034_11_gram376 : Tree 12 := .split 7 0x42b0b460b260b410b16061406120 4 6 (-48336613357175) box27034_11_gram377 box27034_11_gram378
private theorem box27034_11_gram376_checked : box27034_11_gram376.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram374_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram376_run box27034_11_gram376_left_eq box27034_11_gram376_right_eq box27034_11_gram377_checked box27034_11_gram378_checked

def box27034_11_gram374 : Tree 12 := .split 2 0xb430b310 0 6 (185380471069630) box27034_11_gram375 box27034_11_gram376
private theorem box27034_11_gram374_checked : box27034_11_gram374.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram373_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram374_run box27034_11_gram374_left_eq box27034_11_gram374_right_eq box27034_11_gram375_checked box27034_11_gram376_checked

private def box27034_11_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram373_right.bind (run row27034Orientation.signs 5 0x4231421021b0b260b430))).map Grid.toRows)
private def box27034_11_gram379_run0 : Option (Grid 12) := box27034_11_gram379_run0Rows.map Grid.ofRows
private theorem box27034_11_gram379_run0_eq : (box27034_11_gram373_right.bind (run row27034Orientation.signs 5 0x4231421021b0b260b430)) = box27034_11_gram379_run0 := by decide +kernel

private theorem box27034_11_gram379_run : box27034_11_gram373_right.bind (run row27034Orientation.signs 5 0x4231421021b0b260b430) = box27034_11_gram379_run0 :=
  box27034_11_gram379_run0_eq

private def box27034_11_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram379_run0 0 0 0 6 (185380471069630) false).map Grid.toRows)
private def box27034_11_gram379_left : Option (Grid 12) := box27034_11_gram379_leftRows.map Grid.ofRows
private theorem box27034_11_gram379_left_eq : splitChild? row27034Orientation.signs box27034_11_gram379_run0 0 0 0 6 (185380471069630) false = box27034_11_gram379_left := by decide +kernel

private def box27034_11_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram379_run0 0 0 0 6 (185380471069630) true).map Grid.toRows)
private def box27034_11_gram379_right : Option (Grid 12) := box27034_11_gram379_rightRows.map Grid.ofRows
private theorem box27034_11_gram379_right_eq : splitChild? row27034Orientation.signs box27034_11_gram379_run0 0 0 0 6 (185380471069630) true = box27034_11_gram379_right := by decide +kernel

private def box27034_11_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram379_left.bind (run row27034Orientation.signs 5 0x604242b0b460b2604260))).map Grid.toRows)
private def box27034_11_gram380_run0 : Option (Grid 12) := box27034_11_gram380_run0Rows.map Grid.ofRows
private theorem box27034_11_gram380_run0_eq : (box27034_11_gram379_left.bind (run row27034Orientation.signs 5 0x604242b0b460b2604260)) = box27034_11_gram380_run0 := by decide +kernel

private theorem box27034_11_gram380_run : box27034_11_gram379_left.bind (run row27034Orientation.signs 5 0x604242b0b460b2604260) = box27034_11_gram380_run0 :=
  box27034_11_gram380_run0_eq

def box27034_11_gram380 : Tree 12 := .close 5 0x604242b0b460b2604260
private theorem box27034_11_gram380_checked : box27034_11_gram380.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram379_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram380_run (by decide +kernel)

private def box27034_11_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram379_right.bind (run row27034Orientation.signs 9 0x4296926464b042b0b460b410b16061406120))).map Grid.toRows)
private def box27034_11_gram381_run0 : Option (Grid 12) := box27034_11_gram381_run0Rows.map Grid.ofRows
private theorem box27034_11_gram381_run0_eq : (box27034_11_gram379_right.bind (run row27034Orientation.signs 9 0x4296926464b042b0b460b410b16061406120)) = box27034_11_gram381_run0 := by decide +kernel

private theorem box27034_11_gram381_run : box27034_11_gram379_right.bind (run row27034Orientation.signs 9 0x4296926464b042b0b460b410b16061406120) = box27034_11_gram381_run0 :=
  box27034_11_gram381_run0_eq

def box27034_11_gram381 : Tree 12 := .close 9 0x4296926464b042b0b460b410b16061406120
private theorem box27034_11_gram381_checked : box27034_11_gram381.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram379_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram381_run (by decide +kernel)

def box27034_11_gram379 : Tree 12 := .split 5 0x4231421021b0b260b430 0 6 (185380471069630) box27034_11_gram380 box27034_11_gram381
private theorem box27034_11_gram379_checked : box27034_11_gram379.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram373_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram379_run box27034_11_gram379_left_eq box27034_11_gram379_right_eq box27034_11_gram380_checked box27034_11_gram381_checked

def box27034_11_gram373 : Tree 12 := .split 0 0x0 0 11 (91259811462814) box27034_11_gram374 box27034_11_gram379
private theorem box27034_11_gram373_checked : box27034_11_gram373.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram361_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram373_run box27034_11_gram373_left_eq box27034_11_gram373_right_eq box27034_11_gram374_checked box27034_11_gram379_checked

def box27034_11_gram361 : Tree 12 := .split 1 0x6120 4 6 (-71177256309251) box27034_11_gram362 box27034_11_gram373
private theorem box27034_11_gram361_checked : box27034_11_gram361.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram347_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram361_run box27034_11_gram361_left_eq box27034_11_gram361_right_eq box27034_11_gram362_checked box27034_11_gram373_checked

def box27034_11_gram347 : Tree 12 := .split 0 0x0 0 6 (162539828117554) box27034_11_gram348 box27034_11_gram361
private theorem box27034_11_gram347_checked : box27034_11_gram347.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram315_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram347_run box27034_11_gram347_left_eq box27034_11_gram347_right_eq box27034_11_gram348_checked box27034_11_gram361_checked

def box27034_11_gram315 : Tree 12 := .split 0 0x0 0 11 (67867550951036) box27034_11_gram316 box27034_11_gram347
theorem box27034_11_gram315_checked : box27034_11_gram315.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram235_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram315_run box27034_11_gram315_left_eq box27034_11_gram315_right_eq box27034_11_gram316_checked box27034_11_gram347_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
