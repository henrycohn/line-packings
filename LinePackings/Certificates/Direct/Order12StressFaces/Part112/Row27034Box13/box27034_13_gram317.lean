module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box13.Bounds

/-! # Gram checks for row 27034 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27034_13_gram317_run : box27034_13_gram243_right.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram243_right :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram243_right

private def box27034_13_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram243_right 0 0 0 11 (69250730031354) false).map Grid.toRows)
private def box27034_13_gram317_left : Option (Grid 12) := box27034_13_gram317_leftRows.map Grid.ofRows
private theorem box27034_13_gram317_left_eq : splitChild? row27034Orientation.signs box27034_13_gram243_right 0 0 0 11 (69250730031354) false = box27034_13_gram317_left := by decide +kernel

private def box27034_13_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram243_right 0 0 0 11 (69250730031354) true).map Grid.toRows)
private def box27034_13_gram317_right : Option (Grid 12) := box27034_13_gram317_rightRows.map Grid.ofRows
private theorem box27034_13_gram317_right_eq : splitChild? row27034Orientation.signs box27034_13_gram243_right 0 0 0 11 (69250730031354) true = box27034_13_gram317_right := by decide +kernel

private theorem box27034_13_gram318_run : box27034_13_gram317_left.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram317_left :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram317_left

private def box27034_13_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram317_left 0 0 0 6 (163640562402261) false).map Grid.toRows)
private def box27034_13_gram318_left : Option (Grid 12) := box27034_13_gram318_leftRows.map Grid.ofRows
private theorem box27034_13_gram318_left_eq : splitChild? row27034Orientation.signs box27034_13_gram317_left 0 0 0 6 (163640562402261) false = box27034_13_gram318_left := by decide +kernel

private def box27034_13_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram317_left 0 0 0 6 (163640562402261) true).map Grid.toRows)
private def box27034_13_gram318_right : Option (Grid 12) := box27034_13_gram318_rightRows.map Grid.ofRows
private theorem box27034_13_gram318_right_eq : splitChild? row27034Orientation.signs box27034_13_gram317_left 0 0 0 6 (163640562402261) true = box27034_13_gram318_right := by decide +kernel

private def box27034_13_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram318_left.bind (run row27034Orientation.signs 2 0x61406320))).map Grid.toRows)
private def box27034_13_gram319_run0 : Option (Grid 12) := box27034_13_gram319_run0Rows.map Grid.ofRows
private theorem box27034_13_gram319_run0_eq : (box27034_13_gram318_left.bind (run row27034Orientation.signs 2 0x61406320)) = box27034_13_gram319_run0 := by decide +kernel

private theorem box27034_13_gram319_run : box27034_13_gram318_left.bind (run row27034Orientation.signs 2 0x61406320) = box27034_13_gram319_run0 :=
  box27034_13_gram319_run0_eq

private def box27034_13_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram319_run0 0 0 4 6 (-73001715535640) false).map Grid.toRows)
private def box27034_13_gram319_left : Option (Grid 12) := box27034_13_gram319_leftRows.map Grid.ofRows
private theorem box27034_13_gram319_left_eq : splitChild? row27034Orientation.signs box27034_13_gram319_run0 0 0 4 6 (-73001715535640) false = box27034_13_gram319_left := by decide +kernel

private def box27034_13_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram319_run0 0 0 4 6 (-73001715535640) true).map Grid.toRows)
private def box27034_13_gram319_right : Option (Grid 12) := box27034_13_gram319_rightRows.map Grid.ofRows
private theorem box27034_13_gram319_right_eq : splitChild? row27034Orientation.signs box27034_13_gram319_run0 0 0 4 6 (-73001715535640) true = box27034_13_gram319_right := by decide +kernel

private def box27034_13_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram319_left.bind (run row27034Orientation.signs 1 0x6140))).map Grid.toRows)
private def box27034_13_gram320_run0 : Option (Grid 12) := box27034_13_gram320_run0Rows.map Grid.ofRows
private theorem box27034_13_gram320_run0_eq : (box27034_13_gram319_left.bind (run row27034Orientation.signs 1 0x6140)) = box27034_13_gram320_run0 := by decide +kernel

private theorem box27034_13_gram320_run : box27034_13_gram319_left.bind (run row27034Orientation.signs 1 0x6140) = box27034_13_gram320_run0 :=
  box27034_13_gram320_run0_eq

private def box27034_13_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram320_run0 0 0 0 11 (45965854063984) false).map Grid.toRows)
private def box27034_13_gram320_left : Option (Grid 12) := box27034_13_gram320_leftRows.map Grid.ofRows
private theorem box27034_13_gram320_left_eq : splitChild? row27034Orientation.signs box27034_13_gram320_run0 0 0 0 11 (45965854063984) false = box27034_13_gram320_left := by decide +kernel

private def box27034_13_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram320_run0 0 0 0 11 (45965854063984) true).map Grid.toRows)
private def box27034_13_gram320_right : Option (Grid 12) := box27034_13_gram320_rightRows.map Grid.ofRows
private theorem box27034_13_gram320_right_eq : splitChild? row27034Orientation.signs box27034_13_gram320_run0 0 0 0 11 (45965854063984) true = box27034_13_gram320_right := by decide +kernel

private def box27034_13_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram320_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_13_gram321_run0 : Option (Grid 12) := box27034_13_gram321_run0Rows.map Grid.ofRows
private theorem box27034_13_gram321_run0_eq : (box27034_13_gram320_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_13_gram321_run0 := by decide +kernel

private theorem box27034_13_gram321_run : box27034_13_gram320_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_13_gram321_run0 :=
  box27034_13_gram321_run0_eq

private def box27034_13_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram321_run0 0 0 0 6 (140980850685605) false).map Grid.toRows)
private def box27034_13_gram321_left : Option (Grid 12) := box27034_13_gram321_leftRows.map Grid.ofRows
private theorem box27034_13_gram321_left_eq : splitChild? row27034Orientation.signs box27034_13_gram321_run0 0 0 0 6 (140980850685605) false = box27034_13_gram321_left := by decide +kernel

private def box27034_13_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram321_run0 0 0 0 6 (140980850685605) true).map Grid.toRows)
private def box27034_13_gram321_right : Option (Grid 12) := box27034_13_gram321_rightRows.map Grid.ofRows
private theorem box27034_13_gram321_right_eq : splitChild? row27034Orientation.signs box27034_13_gram321_run0 0 0 0 6 (140980850685605) true = box27034_13_gram321_right := by decide +kernel

private def box27034_13_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram321_left.bind (run row27034Orientation.signs 11 0x429692b3b96332b0b340936442b0b460b26063406310))).map Grid.toRows)
private def box27034_13_gram322_run0 : Option (Grid 12) := box27034_13_gram322_run0Rows.map Grid.ofRows
private theorem box27034_13_gram322_run0_eq : (box27034_13_gram321_left.bind (run row27034Orientation.signs 11 0x429692b3b96332b0b340936442b0b460b26063406310)) = box27034_13_gram322_run0 := by decide +kernel

private theorem box27034_13_gram322_run : box27034_13_gram321_left.bind (run row27034Orientation.signs 11 0x429692b3b96332b0b340936442b0b460b26063406310) = box27034_13_gram322_run0 :=
  box27034_13_gram322_run0_eq

def box27034_13_gram322 : Tree 12 := .close 11 0x429692b3b96332b0b340936442b0b460b26063406310
private theorem box27034_13_gram322_checked : box27034_13_gram322.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram321_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram322_run (by decide +kernel)

private def box27034_13_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram321_right.bind (run row27034Orientation.signs 11 0x92769264764242b0b46064204296926442b0b460b260))).map Grid.toRows)
private def box27034_13_gram323_run0 : Option (Grid 12) := box27034_13_gram323_run0Rows.map Grid.ofRows
private theorem box27034_13_gram323_run0_eq : (box27034_13_gram321_right.bind (run row27034Orientation.signs 11 0x92769264764242b0b46064204296926442b0b460b260)) = box27034_13_gram323_run0 := by decide +kernel

private theorem box27034_13_gram323_run : box27034_13_gram321_right.bind (run row27034Orientation.signs 11 0x92769264764242b0b46064204296926442b0b460b260) = box27034_13_gram323_run0 :=
  box27034_13_gram323_run0_eq

def box27034_13_gram323 : Tree 12 := .close 11 0x92769264764242b0b46064204296926442b0b460b260
private theorem box27034_13_gram323_checked : box27034_13_gram323.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram321_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram323_run (by decide +kernel)

def box27034_13_gram321 : Tree 12 := .split 1 0xb410 0 6 (140980850685605) box27034_13_gram322 box27034_13_gram323
private theorem box27034_13_gram321_checked : box27034_13_gram321.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram320_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram321_run box27034_13_gram321_left_eq box27034_13_gram321_right_eq box27034_13_gram322_checked box27034_13_gram323_checked

private def box27034_13_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram320_right.bind (run row27034Orientation.signs 2 0xb430b410))).map Grid.toRows)
private def box27034_13_gram324_run0 : Option (Grid 12) := box27034_13_gram324_run0Rows.map Grid.ofRows
private theorem box27034_13_gram324_run0_eq : (box27034_13_gram320_right.bind (run row27034Orientation.signs 2 0xb430b410)) = box27034_13_gram324_run0 := by decide +kernel

private theorem box27034_13_gram324_run : box27034_13_gram320_right.bind (run row27034Orientation.signs 2 0xb430b410) = box27034_13_gram324_run0 :=
  box27034_13_gram324_run0_eq

private def box27034_13_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram324_run0 0 0 0 6 (140980850685605) false).map Grid.toRows)
private def box27034_13_gram324_left : Option (Grid 12) := box27034_13_gram324_leftRows.map Grid.ofRows
private theorem box27034_13_gram324_left_eq : splitChild? row27034Orientation.signs box27034_13_gram324_run0 0 0 0 6 (140980850685605) false = box27034_13_gram324_left := by decide +kernel

private def box27034_13_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram324_run0 0 0 0 6 (140980850685605) true).map Grid.toRows)
private def box27034_13_gram324_right : Option (Grid 12) := box27034_13_gram324_rightRows.map Grid.ofRows
private theorem box27034_13_gram324_right_eq : splitChild? row27034Orientation.signs box27034_13_gram324_run0 0 0 0 6 (140980850685605) true = box27034_13_gram324_right := by decide +kernel

private def box27034_13_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram324_left.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260))).map Grid.toRows)
private def box27034_13_gram325_run0 : Option (Grid 12) := box27034_13_gram325_run0Rows.map Grid.ofRows
private theorem box27034_13_gram325_run0_eq : (box27034_13_gram324_left.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260)) = box27034_13_gram325_run0 := by decide +kernel

private theorem box27034_13_gram325_run : box27034_13_gram324_left.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260) = box27034_13_gram325_run0 :=
  box27034_13_gram325_run0_eq

def box27034_13_gram325 : Tree 12 := .close 6 0x64204296926442b0b460b260
private theorem box27034_13_gram325_checked : box27034_13_gram325.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram324_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram325_run (by decide +kernel)

private def box27034_13_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram324_right.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260))).map Grid.toRows)
private def box27034_13_gram326_run0 : Option (Grid 12) := box27034_13_gram326_run0Rows.map Grid.ofRows
private theorem box27034_13_gram326_run0_eq : (box27034_13_gram324_right.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260)) = box27034_13_gram326_run0 := by decide +kernel

private theorem box27034_13_gram326_run : box27034_13_gram324_right.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260) = box27034_13_gram326_run0 :=
  box27034_13_gram326_run0_eq

def box27034_13_gram326 : Tree 12 := .close 6 0x64204296926442b0b460b260
private theorem box27034_13_gram326_checked : box27034_13_gram326.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram324_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram326_run (by decide +kernel)

def box27034_13_gram324 : Tree 12 := .split 2 0xb430b410 0 6 (140980850685605) box27034_13_gram325 box27034_13_gram326
private theorem box27034_13_gram324_checked : box27034_13_gram324.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram320_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram324_run box27034_13_gram324_left_eq box27034_13_gram324_right_eq box27034_13_gram325_checked box27034_13_gram326_checked

def box27034_13_gram320 : Tree 12 := .split 1 0x6140 0 11 (45965854063984) box27034_13_gram321 box27034_13_gram324
private theorem box27034_13_gram320_checked : box27034_13_gram320.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram319_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram320_run box27034_13_gram320_left_eq box27034_13_gram320_right_eq box27034_13_gram321_checked box27034_13_gram324_checked

private theorem box27034_13_gram327_run : box27034_13_gram319_right.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram319_right :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram319_right

private def box27034_13_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram319_right 0 0 0 11 (45965854063984) false).map Grid.toRows)
private def box27034_13_gram327_left : Option (Grid 12) := box27034_13_gram327_leftRows.map Grid.ofRows
private theorem box27034_13_gram327_left_eq : splitChild? row27034Orientation.signs box27034_13_gram319_right 0 0 0 11 (45965854063984) false = box27034_13_gram327_left := by decide +kernel

private def box27034_13_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram319_right 0 0 0 11 (45965854063984) true).map Grid.toRows)
private def box27034_13_gram327_right : Option (Grid 12) := box27034_13_gram327_rightRows.map Grid.ofRows
private theorem box27034_13_gram327_right_eq : splitChild? row27034Orientation.signs box27034_13_gram319_right 0 0 0 11 (45965854063984) true = box27034_13_gram327_right := by decide +kernel

private def box27034_13_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram327_left.bind (run row27034Orientation.signs 4 0xb260b430b410b310))).map Grid.toRows)
private def box27034_13_gram328_run0 : Option (Grid 12) := box27034_13_gram328_run0Rows.map Grid.ofRows
private theorem box27034_13_gram328_run0_eq : (box27034_13_gram327_left.bind (run row27034Orientation.signs 4 0xb260b430b410b310)) = box27034_13_gram328_run0 := by decide +kernel

private theorem box27034_13_gram328_run : box27034_13_gram327_left.bind (run row27034Orientation.signs 4 0xb260b430b410b310) = box27034_13_gram328_run0 :=
  box27034_13_gram328_run0_eq

private def box27034_13_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram328_run0 0 0 4 6 (-50342003818984) false).map Grid.toRows)
private def box27034_13_gram328_left : Option (Grid 12) := box27034_13_gram328_leftRows.map Grid.ofRows
private theorem box27034_13_gram328_left_eq : splitChild? row27034Orientation.signs box27034_13_gram328_run0 0 0 4 6 (-50342003818984) false = box27034_13_gram328_left := by decide +kernel

private def box27034_13_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram328_run0 0 0 4 6 (-50342003818984) true).map Grid.toRows)
private def box27034_13_gram328_right : Option (Grid 12) := box27034_13_gram328_rightRows.map Grid.ofRows
private theorem box27034_13_gram328_right_eq : splitChild? row27034Orientation.signs box27034_13_gram328_run0 0 0 4 6 (-50342003818984) true = box27034_13_gram328_right := by decide +kernel

private theorem box27034_13_gram329_run : box27034_13_gram328_left.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram328_left :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram328_left

private def box27034_13_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram328_left 0 0 0 6 (140980850685605) false).map Grid.toRows)
private def box27034_13_gram329_left : Option (Grid 12) := box27034_13_gram329_leftRows.map Grid.ofRows
private theorem box27034_13_gram329_left_eq : splitChild? row27034Orientation.signs box27034_13_gram328_left 0 0 0 6 (140980850685605) false = box27034_13_gram329_left := by decide +kernel

private def box27034_13_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram328_left 0 0 0 6 (140980850685605) true).map Grid.toRows)
private def box27034_13_gram329_right : Option (Grid 12) := box27034_13_gram329_rightRows.map Grid.ofRows
private theorem box27034_13_gram329_right_eq : splitChild? row27034Orientation.signs box27034_13_gram328_left 0 0 0 6 (140980850685605) true = box27034_13_gram329_right := by decide +kernel

private def box27034_13_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram329_left.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260))).map Grid.toRows)
private def box27034_13_gram330_run0 : Option (Grid 12) := box27034_13_gram330_run0Rows.map Grid.ofRows
private theorem box27034_13_gram330_run0_eq : (box27034_13_gram329_left.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260)) = box27034_13_gram330_run0 := by decide +kernel

private theorem box27034_13_gram330_run : box27034_13_gram329_left.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260) = box27034_13_gram330_run0 :=
  box27034_13_gram330_run0_eq

def box27034_13_gram330 : Tree 12 := .close 5 0x4296926442b0b460b260
private theorem box27034_13_gram330_checked : box27034_13_gram330.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram329_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram330_run (by decide +kernel)

private def box27034_13_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram329_right.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260))).map Grid.toRows)
private def box27034_13_gram331_run0 : Option (Grid 12) := box27034_13_gram331_run0Rows.map Grid.ofRows
private theorem box27034_13_gram331_run0_eq : (box27034_13_gram329_right.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260)) = box27034_13_gram331_run0 := by decide +kernel

private theorem box27034_13_gram331_run : box27034_13_gram329_right.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260) = box27034_13_gram331_run0 :=
  box27034_13_gram331_run0_eq

def box27034_13_gram331 : Tree 12 := .close 5 0x4296926442b0b460b260
private theorem box27034_13_gram331_checked : box27034_13_gram331.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram329_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram331_run (by decide +kernel)

def box27034_13_gram329 : Tree 12 := .split 0 0x0 0 6 (140980850685605) box27034_13_gram330 box27034_13_gram331
private theorem box27034_13_gram329_checked : box27034_13_gram329.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram328_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram329_run box27034_13_gram329_left_eq box27034_13_gram329_right_eq box27034_13_gram330_checked box27034_13_gram331_checked

private def box27034_13_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram328_right.bind (run row27034Orientation.signs 24 0x934193409140904393629062934132b0b3406340926491649064604242b0b4606140b463614363406310429661436340))).map Grid.toRows)
private def box27034_13_gram332_run0 : Option (Grid 12) := box27034_13_gram332_run0Rows.map Grid.ofRows
private theorem box27034_13_gram332_run0_eq : (box27034_13_gram328_right.bind (run row27034Orientation.signs 24 0x934193409140904393629062934132b0b3406340926491649064604242b0b4606140b463614363406310429661436340)) = box27034_13_gram332_run0 := by decide +kernel

private theorem box27034_13_gram332_run : box27034_13_gram328_right.bind (run row27034Orientation.signs 24 0x934193409140904393629062934132b0b3406340926491649064604242b0b4606140b463614363406310429661436340) = box27034_13_gram332_run0 :=
  box27034_13_gram332_run0_eq

def box27034_13_gram332 : Tree 12 := .close 24 0x934193409140904393629062934132b0b3406340926491649064604242b0b4606140b463614363406310429661436340
private theorem box27034_13_gram332_checked : box27034_13_gram332.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram328_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram332_run (by decide +kernel)

def box27034_13_gram328 : Tree 12 := .split 4 0xb260b430b410b310 4 6 (-50342003818984) box27034_13_gram329 box27034_13_gram332
private theorem box27034_13_gram328_checked : box27034_13_gram328.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram327_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram328_run box27034_13_gram328_left_eq box27034_13_gram328_right_eq box27034_13_gram329_checked box27034_13_gram332_checked

private def box27034_13_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram327_right.bind (run row27034Orientation.signs 3 0xb430b410b310))).map Grid.toRows)
private def box27034_13_gram333_run0 : Option (Grid 12) := box27034_13_gram333_run0Rows.map Grid.ofRows
private theorem box27034_13_gram333_run0_eq : (box27034_13_gram327_right.bind (run row27034Orientation.signs 3 0xb430b410b310)) = box27034_13_gram333_run0 := by decide +kernel

private theorem box27034_13_gram333_run : box27034_13_gram327_right.bind (run row27034Orientation.signs 3 0xb430b410b310) = box27034_13_gram333_run0 :=
  box27034_13_gram333_run0_eq

private def box27034_13_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram333_run0 0 0 4 6 (-50342003818984) false).map Grid.toRows)
private def box27034_13_gram333_left : Option (Grid 12) := box27034_13_gram333_leftRows.map Grid.ofRows
private theorem box27034_13_gram333_left_eq : splitChild? row27034Orientation.signs box27034_13_gram333_run0 0 0 4 6 (-50342003818984) false = box27034_13_gram333_left := by decide +kernel

private def box27034_13_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram333_run0 0 0 4 6 (-50342003818984) true).map Grid.toRows)
private def box27034_13_gram333_right : Option (Grid 12) := box27034_13_gram333_rightRows.map Grid.ofRows
private theorem box27034_13_gram333_right_eq : splitChild? row27034Orientation.signs box27034_13_gram333_run0 0 0 4 6 (-50342003818984) true = box27034_13_gram333_right := by decide +kernel

private def box27034_13_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram333_left.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_13_gram334_run0 : Option (Grid 12) := box27034_13_gram334_run0Rows.map Grid.ofRows
private theorem box27034_13_gram334_run0_eq : (box27034_13_gram333_left.bind (run row27034Orientation.signs 1 0x4296)) = box27034_13_gram334_run0 := by decide +kernel

private theorem box27034_13_gram334_run : box27034_13_gram333_left.bind (run row27034Orientation.signs 1 0x4296) = box27034_13_gram334_run0 :=
  box27034_13_gram334_run0_eq

private def box27034_13_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram334_run0 0 0 0 6 (140980850685605) false).map Grid.toRows)
private def box27034_13_gram334_left : Option (Grid 12) := box27034_13_gram334_leftRows.map Grid.ofRows
private theorem box27034_13_gram334_left_eq : splitChild? row27034Orientation.signs box27034_13_gram334_run0 0 0 0 6 (140980850685605) false = box27034_13_gram334_left := by decide +kernel

private def box27034_13_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram334_run0 0 0 0 6 (140980850685605) true).map Grid.toRows)
private def box27034_13_gram334_right : Option (Grid 12) := box27034_13_gram334_rightRows.map Grid.ofRows
private theorem box27034_13_gram334_right_eq : splitChild? row27034Orientation.signs box27034_13_gram334_run0 0 0 0 6 (140980850685605) true = box27034_13_gram334_right := by decide +kernel

private def box27034_13_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram334_left.bind (run row27034Orientation.signs 7 0xb294b964926464b042b0b460b260))).map Grid.toRows)
private def box27034_13_gram335_run0 : Option (Grid 12) := box27034_13_gram335_run0Rows.map Grid.ofRows
private theorem box27034_13_gram335_run0_eq : (box27034_13_gram334_left.bind (run row27034Orientation.signs 7 0xb294b964926464b042b0b460b260)) = box27034_13_gram335_run0 := by decide +kernel

private theorem box27034_13_gram335_run : box27034_13_gram334_left.bind (run row27034Orientation.signs 7 0xb294b964926464b042b0b460b260) = box27034_13_gram335_run0 :=
  box27034_13_gram335_run0_eq

def box27034_13_gram335 : Tree 12 := .close 7 0xb294b964926464b042b0b460b260
private theorem box27034_13_gram335_checked : box27034_13_gram335.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram334_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram335_run (by decide +kernel)

private def box27034_13_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram334_right.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260))).map Grid.toRows)
private def box27034_13_gram336_run0 : Option (Grid 12) := box27034_13_gram336_run0Rows.map Grid.ofRows
private theorem box27034_13_gram336_run0_eq : (box27034_13_gram334_right.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260)) = box27034_13_gram336_run0 := by decide +kernel

private theorem box27034_13_gram336_run : box27034_13_gram334_right.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260) = box27034_13_gram336_run0 :=
  box27034_13_gram336_run0_eq

def box27034_13_gram336 : Tree 12 := .close 5 0x4296926442b0b460b260
private theorem box27034_13_gram336_checked : box27034_13_gram336.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram334_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram336_run (by decide +kernel)

def box27034_13_gram334 : Tree 12 := .split 1 0x4296 0 6 (140980850685605) box27034_13_gram335 box27034_13_gram336
private theorem box27034_13_gram334_checked : box27034_13_gram334.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram333_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram334_run box27034_13_gram334_left_eq box27034_13_gram334_right_eq box27034_13_gram335_checked box27034_13_gram336_checked

private def box27034_13_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram333_right.bind (run row27034Orientation.signs 21 0x40b550b4b064604250b164b042b0b460b260b1606140b13060b4b064b463614363406310429661436340))).map Grid.toRows)
private def box27034_13_gram337_run0 : Option (Grid 12) := box27034_13_gram337_run0Rows.map Grid.ofRows
private theorem box27034_13_gram337_run0_eq : (box27034_13_gram333_right.bind (run row27034Orientation.signs 21 0x40b550b4b064604250b164b042b0b460b260b1606140b13060b4b064b463614363406310429661436340)) = box27034_13_gram337_run0 := by decide +kernel

private theorem box27034_13_gram337_run : box27034_13_gram333_right.bind (run row27034Orientation.signs 21 0x40b550b4b064604250b164b042b0b460b260b1606140b13060b4b064b463614363406310429661436340) = box27034_13_gram337_run0 :=
  box27034_13_gram337_run0_eq

def box27034_13_gram337 : Tree 12 := .close 21 0x40b550b4b064604250b164b042b0b460b260b1606140b13060b4b064b463614363406310429661436340
private theorem box27034_13_gram337_checked : box27034_13_gram337.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram333_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram337_run (by decide +kernel)

def box27034_13_gram333 : Tree 12 := .split 3 0xb430b410b310 4 6 (-50342003818984) box27034_13_gram334 box27034_13_gram337
private theorem box27034_13_gram333_checked : box27034_13_gram333.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram327_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram333_run box27034_13_gram333_left_eq box27034_13_gram333_right_eq box27034_13_gram334_checked box27034_13_gram337_checked

def box27034_13_gram327 : Tree 12 := .split 0 0x0 0 11 (45965854063984) box27034_13_gram328 box27034_13_gram333
private theorem box27034_13_gram327_checked : box27034_13_gram327.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram319_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram327_run box27034_13_gram327_left_eq box27034_13_gram327_right_eq box27034_13_gram328_checked box27034_13_gram333_checked

def box27034_13_gram319 : Tree 12 := .split 2 0x61406320 4 6 (-73001715535640) box27034_13_gram320 box27034_13_gram327
private theorem box27034_13_gram319_checked : box27034_13_gram319.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram318_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram319_run box27034_13_gram319_left_eq box27034_13_gram319_right_eq box27034_13_gram320_checked box27034_13_gram327_checked

private def box27034_13_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram318_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_13_gram338_run0 : Option (Grid 12) := box27034_13_gram338_run0Rows.map Grid.ofRows
private theorem box27034_13_gram338_run0_eq : (box27034_13_gram318_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_13_gram338_run0 := by decide +kernel

private theorem box27034_13_gram338_run : box27034_13_gram318_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_13_gram338_run0 :=
  box27034_13_gram338_run0_eq

private def box27034_13_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram338_run0 0 0 4 6 (-73001715535640) false).map Grid.toRows)
private def box27034_13_gram338_left : Option (Grid 12) := box27034_13_gram338_leftRows.map Grid.ofRows
private theorem box27034_13_gram338_left_eq : splitChild? row27034Orientation.signs box27034_13_gram338_run0 0 0 4 6 (-73001715535640) false = box27034_13_gram338_left := by decide +kernel

private def box27034_13_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram338_run0 0 0 4 6 (-73001715535640) true).map Grid.toRows)
private def box27034_13_gram338_right : Option (Grid 12) := box27034_13_gram338_rightRows.map Grid.ofRows
private theorem box27034_13_gram338_right_eq : splitChild? row27034Orientation.signs box27034_13_gram338_run0 0 0 4 6 (-73001715535640) true = box27034_13_gram338_right := by decide +kernel

private theorem box27034_13_gram339_run : box27034_13_gram338_left.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram338_left :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram338_left

private def box27034_13_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram338_left 0 0 0 6 (186300274118917) false).map Grid.toRows)
private def box27034_13_gram339_left : Option (Grid 12) := box27034_13_gram339_leftRows.map Grid.ofRows
private theorem box27034_13_gram339_left_eq : splitChild? row27034Orientation.signs box27034_13_gram338_left 0 0 0 6 (186300274118917) false = box27034_13_gram339_left := by decide +kernel

private def box27034_13_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram338_left 0 0 0 6 (186300274118917) true).map Grid.toRows)
private def box27034_13_gram339_right : Option (Grid 12) := box27034_13_gram339_rightRows.map Grid.ofRows
private theorem box27034_13_gram339_right_eq : splitChild? row27034Orientation.signs box27034_13_gram338_left 0 0 0 6 (186300274118917) true = box27034_13_gram339_right := by decide +kernel

private def box27034_13_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram339_left.bind (run row27034Orientation.signs 7 0x42b0b260b4106310421021606140))).map Grid.toRows)
private def box27034_13_gram340_run0 : Option (Grid 12) := box27034_13_gram340_run0Rows.map Grid.ofRows
private theorem box27034_13_gram340_run0_eq : (box27034_13_gram339_left.bind (run row27034Orientation.signs 7 0x42b0b260b4106310421021606140)) = box27034_13_gram340_run0 := by decide +kernel

private theorem box27034_13_gram340_run : box27034_13_gram339_left.bind (run row27034Orientation.signs 7 0x42b0b260b4106310421021606140) = box27034_13_gram340_run0 :=
  box27034_13_gram340_run0_eq

private def box27034_13_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram340_run0 0 0 4 6 (-95661427252296) false).map Grid.toRows)
private def box27034_13_gram340_left : Option (Grid 12) := box27034_13_gram340_leftRows.map Grid.ofRows
private theorem box27034_13_gram340_left_eq : splitChild? row27034Orientation.signs box27034_13_gram340_run0 0 0 4 6 (-95661427252296) false = box27034_13_gram340_left := by decide +kernel

private def box27034_13_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram340_run0 0 0 4 6 (-95661427252296) true).map Grid.toRows)
private def box27034_13_gram340_right : Option (Grid 12) := box27034_13_gram340_rightRows.map Grid.ofRows
private theorem box27034_13_gram340_right_eq : splitChild? row27034Orientation.signs box27034_13_gram340_run0 0 0 4 6 (-95661427252296) true = box27034_13_gram340_right := by decide +kernel

private def box27034_13_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram340_left.bind (run row27034Orientation.signs 7 0x6420429692313210936491644260))).map Grid.toRows)
private def box27034_13_gram341_run0 : Option (Grid 12) := box27034_13_gram341_run0Rows.map Grid.ofRows
private theorem box27034_13_gram341_run0_eq : (box27034_13_gram340_left.bind (run row27034Orientation.signs 7 0x6420429692313210936491644260)) = box27034_13_gram341_run0 := by decide +kernel

private theorem box27034_13_gram341_run : box27034_13_gram340_left.bind (run row27034Orientation.signs 7 0x6420429692313210936491644260) = box27034_13_gram341_run0 :=
  box27034_13_gram341_run0_eq

def box27034_13_gram341 : Tree 12 := .close 7 0x6420429692313210936491644260
private theorem box27034_13_gram341_checked : box27034_13_gram341.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram340_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram341_run (by decide +kernel)

private def box27034_13_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram340_right.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_13_gram342_run0 : Option (Grid 12) := box27034_13_gram342_run0Rows.map Grid.ofRows
private theorem box27034_13_gram342_run0_eq : (box27034_13_gram340_right.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_13_gram342_run0 := by decide +kernel

private theorem box27034_13_gram342_run : box27034_13_gram340_right.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_13_gram342_run0 :=
  box27034_13_gram342_run0_eq

def box27034_13_gram342 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_13_gram342_checked : box27034_13_gram342.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram340_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram342_run (by decide +kernel)

def box27034_13_gram340 : Tree 12 := .split 7 0x42b0b260b4106310421021606140 4 6 (-95661427252296) box27034_13_gram341 box27034_13_gram342
private theorem box27034_13_gram340_checked : box27034_13_gram340.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram339_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram340_run box27034_13_gram340_left_eq box27034_13_gram340_right_eq box27034_13_gram341_checked box27034_13_gram342_checked

private def box27034_13_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram339_right.bind (run row27034Orientation.signs 26 0xb094b9649062b94264b092b0b460b42092b690b64296b964926460b2b062904242b0b460b260b41060b2b062b26060b2b062b260))).map Grid.toRows)
private def box27034_13_gram343_run0 : Option (Grid 12) := box27034_13_gram343_run0Rows.map Grid.ofRows
private theorem box27034_13_gram343_run0_eq : (box27034_13_gram339_right.bind (run row27034Orientation.signs 26 0xb094b9649062b94264b092b0b460b42092b690b64296b964926460b2b062904242b0b460b260b41060b2b062b26060b2b062b260)) = box27034_13_gram343_run0 := by decide +kernel

private theorem box27034_13_gram343_run : box27034_13_gram339_right.bind (run row27034Orientation.signs 26 0xb094b9649062b94264b092b0b460b42092b690b64296b964926460b2b062904242b0b460b260b41060b2b062b26060b2b062b260) = box27034_13_gram343_run0 :=
  box27034_13_gram343_run0_eq

def box27034_13_gram343 : Tree 12 := .close 26 0xb094b9649062b94264b092b0b460b42092b690b64296b964926460b2b062904242b0b460b260b41060b2b062b26060b2b062b260
private theorem box27034_13_gram343_checked : box27034_13_gram343.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram339_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram343_run (by decide +kernel)

def box27034_13_gram339 : Tree 12 := .split 0 0x0 0 6 (186300274118917) box27034_13_gram340 box27034_13_gram343
private theorem box27034_13_gram339_checked : box27034_13_gram339.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram338_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram339_run box27034_13_gram339_left_eq box27034_13_gram339_right_eq box27034_13_gram340_checked box27034_13_gram343_checked

private theorem box27034_13_gram344_run : box27034_13_gram338_right.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram338_right :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram338_right

private def box27034_13_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram338_right 0 0 0 6 (186300274118917) false).map Grid.toRows)
private def box27034_13_gram344_left : Option (Grid 12) := box27034_13_gram344_leftRows.map Grid.ofRows
private theorem box27034_13_gram344_left_eq : splitChild? row27034Orientation.signs box27034_13_gram338_right 0 0 0 6 (186300274118917) false = box27034_13_gram344_left := by decide +kernel

private def box27034_13_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram338_right 0 0 0 6 (186300274118917) true).map Grid.toRows)
private def box27034_13_gram344_right : Option (Grid 12) := box27034_13_gram344_rightRows.map Grid.ofRows
private theorem box27034_13_gram344_right_eq : splitChild? row27034Orientation.signs box27034_13_gram338_right 0 0 0 6 (186300274118917) true = box27034_13_gram344_right := by decide +kernel

private def box27034_13_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram344_left.bind (run row27034Orientation.signs 9 0x42b0b260b430b4104210b062b26021606140))).map Grid.toRows)
private def box27034_13_gram345_run0 : Option (Grid 12) := box27034_13_gram345_run0Rows.map Grid.ofRows
private theorem box27034_13_gram345_run0_eq : (box27034_13_gram344_left.bind (run row27034Orientation.signs 9 0x42b0b260b430b4104210b062b26021606140)) = box27034_13_gram345_run0 := by decide +kernel

private theorem box27034_13_gram345_run : box27034_13_gram344_left.bind (run row27034Orientation.signs 9 0x42b0b260b430b4104210b062b26021606140) = box27034_13_gram345_run0 :=
  box27034_13_gram345_run0_eq

private def box27034_13_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram345_run0 0 0 4 6 (-50342003818984) false).map Grid.toRows)
private def box27034_13_gram345_left : Option (Grid 12) := box27034_13_gram345_leftRows.map Grid.ofRows
private theorem box27034_13_gram345_left_eq : splitChild? row27034Orientation.signs box27034_13_gram345_run0 0 0 4 6 (-50342003818984) false = box27034_13_gram345_left := by decide +kernel

private def box27034_13_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram345_run0 0 0 4 6 (-50342003818984) true).map Grid.toRows)
private def box27034_13_gram345_right : Option (Grid 12) := box27034_13_gram345_rightRows.map Grid.ofRows
private theorem box27034_13_gram345_right_eq : splitChild? row27034Orientation.signs box27034_13_gram345_run0 0 0 4 6 (-50342003818984) true = box27034_13_gram345_right := by decide +kernel

private def box27034_13_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram345_left.bind (run row27034Orientation.signs 3 0x429692644260))).map Grid.toRows)
private def box27034_13_gram346_run0 : Option (Grid 12) := box27034_13_gram346_run0Rows.map Grid.ofRows
private theorem box27034_13_gram346_run0_eq : (box27034_13_gram345_left.bind (run row27034Orientation.signs 3 0x429692644260)) = box27034_13_gram346_run0 := by decide +kernel

private theorem box27034_13_gram346_run : box27034_13_gram345_left.bind (run row27034Orientation.signs 3 0x429692644260) = box27034_13_gram346_run0 :=
  box27034_13_gram346_run0_eq

def box27034_13_gram346 : Tree 12 := .close 3 0x429692644260
private theorem box27034_13_gram346_checked : box27034_13_gram346.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram345_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram346_run (by decide +kernel)

private def box27034_13_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram345_right.bind (run row27034Orientation.signs 3 0x642042964260))).map Grid.toRows)
private def box27034_13_gram347_run0 : Option (Grid 12) := box27034_13_gram347_run0Rows.map Grid.ofRows
private theorem box27034_13_gram347_run0_eq : (box27034_13_gram345_right.bind (run row27034Orientation.signs 3 0x642042964260)) = box27034_13_gram347_run0 := by decide +kernel

private theorem box27034_13_gram347_run : box27034_13_gram345_right.bind (run row27034Orientation.signs 3 0x642042964260) = box27034_13_gram347_run0 :=
  box27034_13_gram347_run0_eq

def box27034_13_gram347 : Tree 12 := .close 3 0x642042964260
private theorem box27034_13_gram347_checked : box27034_13_gram347.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram345_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram347_run (by decide +kernel)

def box27034_13_gram345 : Tree 12 := .split 9 0x42b0b260b430b4104210b062b26021606140 4 6 (-50342003818984) box27034_13_gram346 box27034_13_gram347
private theorem box27034_13_gram345_checked : box27034_13_gram345.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram344_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram345_run box27034_13_gram345_left_eq box27034_13_gram345_right_eq box27034_13_gram346_checked box27034_13_gram347_checked

private def box27034_13_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram344_right.bind (run row27034Orientation.signs 17 0x429664b042b0b460b430926460b2b06242b0b460b260b41060b2b062b260b062b260))).map Grid.toRows)
private def box27034_13_gram348_run0 : Option (Grid 12) := box27034_13_gram348_run0Rows.map Grid.ofRows
private theorem box27034_13_gram348_run0_eq : (box27034_13_gram344_right.bind (run row27034Orientation.signs 17 0x429664b042b0b460b430926460b2b06242b0b460b260b41060b2b062b260b062b260)) = box27034_13_gram348_run0 := by decide +kernel

private theorem box27034_13_gram348_run : box27034_13_gram344_right.bind (run row27034Orientation.signs 17 0x429664b042b0b460b430926460b2b06242b0b460b260b41060b2b062b260b062b260) = box27034_13_gram348_run0 :=
  box27034_13_gram348_run0_eq

def box27034_13_gram348 : Tree 12 := .close 17 0x429664b042b0b460b430926460b2b06242b0b460b260b41060b2b062b260b062b260
private theorem box27034_13_gram348_checked : box27034_13_gram348.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram344_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram348_run (by decide +kernel)

def box27034_13_gram344 : Tree 12 := .split 0 0x0 0 6 (186300274118917) box27034_13_gram345 box27034_13_gram348
private theorem box27034_13_gram344_checked : box27034_13_gram344.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram338_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram344_run box27034_13_gram344_left_eq box27034_13_gram344_right_eq box27034_13_gram345_checked box27034_13_gram348_checked

def box27034_13_gram338 : Tree 12 := .split 1 0x6120 4 6 (-73001715535640) box27034_13_gram339 box27034_13_gram344
private theorem box27034_13_gram338_checked : box27034_13_gram338.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram318_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram338_run box27034_13_gram338_left_eq box27034_13_gram338_right_eq box27034_13_gram339_checked box27034_13_gram344_checked

def box27034_13_gram318 : Tree 12 := .split 0 0x0 0 6 (163640562402261) box27034_13_gram319 box27034_13_gram338
private theorem box27034_13_gram318_checked : box27034_13_gram318.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram317_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram318_run box27034_13_gram318_left_eq box27034_13_gram318_right_eq box27034_13_gram319_checked box27034_13_gram338_checked

private theorem box27034_13_gram349_run : box27034_13_gram317_right.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram317_right :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram317_right

private def box27034_13_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram317_right 0 0 0 6 (163640562402261) false).map Grid.toRows)
private def box27034_13_gram349_left : Option (Grid 12) := box27034_13_gram349_leftRows.map Grid.ofRows
private theorem box27034_13_gram349_left_eq : splitChild? row27034Orientation.signs box27034_13_gram317_right 0 0 0 6 (163640562402261) false = box27034_13_gram349_left := by decide +kernel

private def box27034_13_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram317_right 0 0 0 6 (163640562402261) true).map Grid.toRows)
private def box27034_13_gram349_right : Option (Grid 12) := box27034_13_gram349_rightRows.map Grid.ofRows
private theorem box27034_13_gram349_right_eq : splitChild? row27034Orientation.signs box27034_13_gram317_right 0 0 0 6 (163640562402261) true = box27034_13_gram349_right := by decide +kernel

private theorem box27034_13_gram350_run : box27034_13_gram349_left.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram349_left :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram349_left

private def box27034_13_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram349_left 0 0 4 6 (-73001715535640) false).map Grid.toRows)
private def box27034_13_gram350_left : Option (Grid 12) := box27034_13_gram350_leftRows.map Grid.ofRows
private theorem box27034_13_gram350_left_eq : splitChild? row27034Orientation.signs box27034_13_gram349_left 0 0 4 6 (-73001715535640) false = box27034_13_gram350_left := by decide +kernel

private def box27034_13_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram349_left 0 0 4 6 (-73001715535640) true).map Grid.toRows)
private def box27034_13_gram350_right : Option (Grid 12) := box27034_13_gram350_rightRows.map Grid.ofRows
private theorem box27034_13_gram350_right_eq : splitChild? row27034Orientation.signs box27034_13_gram349_left 0 0 4 6 (-73001715535640) true = box27034_13_gram350_right := by decide +kernel

private def box27034_13_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram350_left.bind (run row27034Orientation.signs 1 0x6140))).map Grid.toRows)
private def box27034_13_gram351_run0 : Option (Grid 12) := box27034_13_gram351_run0Rows.map Grid.ofRows
private theorem box27034_13_gram351_run0_eq : (box27034_13_gram350_left.bind (run row27034Orientation.signs 1 0x6140)) = box27034_13_gram351_run0 := by decide +kernel

private theorem box27034_13_gram351_run : box27034_13_gram350_left.bind (run row27034Orientation.signs 1 0x6140) = box27034_13_gram351_run0 :=
  box27034_13_gram351_run0_eq

private def box27034_13_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram351_run0 0 0 0 11 (92535605998724) false).map Grid.toRows)
private def box27034_13_gram351_left : Option (Grid 12) := box27034_13_gram351_leftRows.map Grid.ofRows
private theorem box27034_13_gram351_left_eq : splitChild? row27034Orientation.signs box27034_13_gram351_run0 0 0 0 11 (92535605998724) false = box27034_13_gram351_left := by decide +kernel

private def box27034_13_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram351_run0 0 0 0 11 (92535605998724) true).map Grid.toRows)
private def box27034_13_gram351_right : Option (Grid 12) := box27034_13_gram351_rightRows.map Grid.ofRows
private theorem box27034_13_gram351_right_eq : splitChild? row27034Orientation.signs box27034_13_gram351_run0 0 0 0 11 (92535605998724) true = box27034_13_gram351_right := by decide +kernel

private def box27034_13_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram351_left.bind (run row27034Orientation.signs 2 0xb430b310))).map Grid.toRows)
private def box27034_13_gram352_run0 : Option (Grid 12) := box27034_13_gram352_run0Rows.map Grid.ofRows
private theorem box27034_13_gram352_run0_eq : (box27034_13_gram351_left.bind (run row27034Orientation.signs 2 0xb430b310)) = box27034_13_gram352_run0 := by decide +kernel

private theorem box27034_13_gram352_run : box27034_13_gram351_left.bind (run row27034Orientation.signs 2 0xb430b310) = box27034_13_gram352_run0 :=
  box27034_13_gram352_run0_eq

private def box27034_13_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram352_run0 0 0 0 6 (140980850685605) false).map Grid.toRows)
private def box27034_13_gram352_left : Option (Grid 12) := box27034_13_gram352_leftRows.map Grid.ofRows
private theorem box27034_13_gram352_left_eq : splitChild? row27034Orientation.signs box27034_13_gram352_run0 0 0 0 6 (140980850685605) false = box27034_13_gram352_left := by decide +kernel

private def box27034_13_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram352_run0 0 0 0 6 (140980850685605) true).map Grid.toRows)
private def box27034_13_gram352_right : Option (Grid 12) := box27034_13_gram352_rightRows.map Grid.ofRows
private theorem box27034_13_gram352_right_eq : splitChild? row27034Orientation.signs box27034_13_gram352_run0 0 0 0 6 (140980850685605) true = box27034_13_gram352_right := by decide +kernel

private def box27034_13_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram352_left.bind (run row27034Orientation.signs 8 0x4296926442b0b460b463b26063406310))).map Grid.toRows)
private def box27034_13_gram353_run0 : Option (Grid 12) := box27034_13_gram353_run0Rows.map Grid.ofRows
private theorem box27034_13_gram353_run0_eq : (box27034_13_gram352_left.bind (run row27034Orientation.signs 8 0x4296926442b0b460b463b26063406310)) = box27034_13_gram353_run0 := by decide +kernel

private theorem box27034_13_gram353_run : box27034_13_gram352_left.bind (run row27034Orientation.signs 8 0x4296926442b0b460b463b26063406310) = box27034_13_gram353_run0 :=
  box27034_13_gram353_run0_eq

def box27034_13_gram353 : Tree 12 := .close 8 0x4296926442b0b460b463b26063406310
private theorem box27034_13_gram353_checked : box27034_13_gram353.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram352_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram353_run (by decide +kernel)

private def box27034_13_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram352_right.bind (run row27034Orientation.signs 10 0x64204296926442b0b460b46363406310b2606120))).map Grid.toRows)
private def box27034_13_gram354_run0 : Option (Grid 12) := box27034_13_gram354_run0Rows.map Grid.ofRows
private theorem box27034_13_gram354_run0_eq : (box27034_13_gram352_right.bind (run row27034Orientation.signs 10 0x64204296926442b0b460b46363406310b2606120)) = box27034_13_gram354_run0 := by decide +kernel

private theorem box27034_13_gram354_run : box27034_13_gram352_right.bind (run row27034Orientation.signs 10 0x64204296926442b0b460b46363406310b2606120) = box27034_13_gram354_run0 :=
  box27034_13_gram354_run0_eq

def box27034_13_gram354 : Tree 12 := .close 10 0x64204296926442b0b460b46363406310b2606120
private theorem box27034_13_gram354_checked : box27034_13_gram354.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram352_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram354_run (by decide +kernel)

def box27034_13_gram352 : Tree 12 := .split 2 0xb430b310 0 6 (140980850685605) box27034_13_gram353 box27034_13_gram354
private theorem box27034_13_gram352_checked : box27034_13_gram352.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram351_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram352_run box27034_13_gram352_left_eq box27034_13_gram352_right_eq box27034_13_gram353_checked box27034_13_gram354_checked

private def box27034_13_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram351_right.bind (run row27034Orientation.signs 2 0xb430b410))).map Grid.toRows)
private def box27034_13_gram355_run0 : Option (Grid 12) := box27034_13_gram355_run0Rows.map Grid.ofRows
private theorem box27034_13_gram355_run0_eq : (box27034_13_gram351_right.bind (run row27034Orientation.signs 2 0xb430b410)) = box27034_13_gram355_run0 := by decide +kernel

private theorem box27034_13_gram355_run : box27034_13_gram351_right.bind (run row27034Orientation.signs 2 0xb430b410) = box27034_13_gram355_run0 :=
  box27034_13_gram355_run0_eq

private def box27034_13_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram355_run0 0 0 0 6 (140980850685605) false).map Grid.toRows)
private def box27034_13_gram355_left : Option (Grid 12) := box27034_13_gram355_leftRows.map Grid.ofRows
private theorem box27034_13_gram355_left_eq : splitChild? row27034Orientation.signs box27034_13_gram355_run0 0 0 0 6 (140980850685605) false = box27034_13_gram355_left := by decide +kernel

private def box27034_13_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram355_run0 0 0 0 6 (140980850685605) true).map Grid.toRows)
private def box27034_13_gram355_right : Option (Grid 12) := box27034_13_gram355_rightRows.map Grid.ofRows
private theorem box27034_13_gram355_right_eq : splitChild? row27034Orientation.signs box27034_13_gram355_run0 0 0 0 6 (140980850685605) true = box27034_13_gram355_right := by decide +kernel

private def box27034_13_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram355_left.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_13_gram356_run0 : Option (Grid 12) := box27034_13_gram356_run0Rows.map Grid.ofRows
private theorem box27034_13_gram356_run0_eq : (box27034_13_gram355_left.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_13_gram356_run0 := by decide +kernel

private theorem box27034_13_gram356_run : box27034_13_gram355_left.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_13_gram356_run0 :=
  box27034_13_gram356_run0_eq

def box27034_13_gram356 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_13_gram356_checked : box27034_13_gram356.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram355_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram356_run (by decide +kernel)

private def box27034_13_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram355_right.bind (run row27034Orientation.signs 14 0x209692b490b4b96464b042b0b460b26090b6b4636340b31063106120))).map Grid.toRows)
private def box27034_13_gram357_run0 : Option (Grid 12) := box27034_13_gram357_run0Rows.map Grid.ofRows
private theorem box27034_13_gram357_run0_eq : (box27034_13_gram355_right.bind (run row27034Orientation.signs 14 0x209692b490b4b96464b042b0b460b26090b6b4636340b31063106120)) = box27034_13_gram357_run0 := by decide +kernel

private theorem box27034_13_gram357_run : box27034_13_gram355_right.bind (run row27034Orientation.signs 14 0x209692b490b4b96464b042b0b460b26090b6b4636340b31063106120) = box27034_13_gram357_run0 :=
  box27034_13_gram357_run0_eq

def box27034_13_gram357 : Tree 12 := .close 14 0x209692b490b4b96464b042b0b460b26090b6b4636340b31063106120
private theorem box27034_13_gram357_checked : box27034_13_gram357.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram355_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram357_run (by decide +kernel)

def box27034_13_gram355 : Tree 12 := .split 2 0xb430b410 0 6 (140980850685605) box27034_13_gram356 box27034_13_gram357
private theorem box27034_13_gram355_checked : box27034_13_gram355.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram351_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram355_run box27034_13_gram355_left_eq box27034_13_gram355_right_eq box27034_13_gram356_checked box27034_13_gram357_checked

def box27034_13_gram351 : Tree 12 := .split 1 0x6140 0 11 (92535605998724) box27034_13_gram352 box27034_13_gram355
private theorem box27034_13_gram351_checked : box27034_13_gram351.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram350_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram351_run box27034_13_gram351_left_eq box27034_13_gram351_right_eq box27034_13_gram352_checked box27034_13_gram355_checked

private theorem box27034_13_gram358_run : box27034_13_gram350_right.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram350_right :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram350_right

private def box27034_13_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram350_right 0 0 0 11 (92535605998724) false).map Grid.toRows)
private def box27034_13_gram358_left : Option (Grid 12) := box27034_13_gram358_leftRows.map Grid.ofRows
private theorem box27034_13_gram358_left_eq : splitChild? row27034Orientation.signs box27034_13_gram350_right 0 0 0 11 (92535605998724) false = box27034_13_gram358_left := by decide +kernel

private def box27034_13_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram350_right 0 0 0 11 (92535605998724) true).map Grid.toRows)
private def box27034_13_gram358_right : Option (Grid 12) := box27034_13_gram358_rightRows.map Grid.ofRows
private theorem box27034_13_gram358_right_eq : splitChild? row27034Orientation.signs box27034_13_gram350_right 0 0 0 11 (92535605998724) true = box27034_13_gram358_right := by decide +kernel

private def box27034_13_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram358_left.bind (run row27034Orientation.signs 7 0x42b0421021b0b260b430b130b410))).map Grid.toRows)
private def box27034_13_gram359_run0 : Option (Grid 12) := box27034_13_gram359_run0Rows.map Grid.ofRows
private theorem box27034_13_gram359_run0_eq : (box27034_13_gram358_left.bind (run row27034Orientation.signs 7 0x42b0421021b0b260b430b130b410)) = box27034_13_gram359_run0 := by decide +kernel

private theorem box27034_13_gram359_run : box27034_13_gram358_left.bind (run row27034Orientation.signs 7 0x42b0421021b0b260b430b130b410) = box27034_13_gram359_run0 :=
  box27034_13_gram359_run0_eq

private def box27034_13_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram359_run0 0 0 4 6 (-50342003818984) false).map Grid.toRows)
private def box27034_13_gram359_left : Option (Grid 12) := box27034_13_gram359_leftRows.map Grid.ofRows
private theorem box27034_13_gram359_left_eq : splitChild? row27034Orientation.signs box27034_13_gram359_run0 0 0 4 6 (-50342003818984) false = box27034_13_gram359_left := by decide +kernel

private def box27034_13_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram359_run0 0 0 4 6 (-50342003818984) true).map Grid.toRows)
private def box27034_13_gram359_right : Option (Grid 12) := box27034_13_gram359_rightRows.map Grid.ofRows
private theorem box27034_13_gram359_right_eq : splitChild? row27034Orientation.signs box27034_13_gram359_run0 0 0 4 6 (-50342003818984) true = box27034_13_gram359_right := by decide +kernel

private def box27034_13_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram359_left.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_13_gram360_run0 : Option (Grid 12) := box27034_13_gram360_run0Rows.map Grid.ofRows
private theorem box27034_13_gram360_run0_eq : (box27034_13_gram359_left.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_13_gram360_run0 := by decide +kernel

private theorem box27034_13_gram360_run : box27034_13_gram359_left.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_13_gram360_run0 :=
  box27034_13_gram360_run0_eq

def box27034_13_gram360 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_13_gram360_checked : box27034_13_gram360.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram359_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram360_run (by decide +kernel)

private def box27034_13_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram359_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_13_gram361_run0 : Option (Grid 12) := box27034_13_gram361_run0Rows.map Grid.ofRows
private theorem box27034_13_gram361_run0_eq : (box27034_13_gram359_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_13_gram361_run0 := by decide +kernel

private theorem box27034_13_gram361_run : box27034_13_gram359_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_13_gram361_run0 :=
  box27034_13_gram361_run0_eq

def box27034_13_gram361 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_13_gram361_checked : box27034_13_gram361.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram359_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram361_run (by decide +kernel)

def box27034_13_gram359 : Tree 12 := .split 7 0x42b0421021b0b260b430b130b410 4 6 (-50342003818984) box27034_13_gram360 box27034_13_gram361
private theorem box27034_13_gram359_checked : box27034_13_gram359.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram358_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram359_run box27034_13_gram359_left_eq box27034_13_gram359_right_eq box27034_13_gram360_checked box27034_13_gram361_checked

private def box27034_13_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram358_right.bind (run row27034Orientation.signs 8 0x6420421042b621b0b460b260b430b130))).map Grid.toRows)
private def box27034_13_gram362_run0 : Option (Grid 12) := box27034_13_gram362_run0Rows.map Grid.ofRows
private theorem box27034_13_gram362_run0_eq : (box27034_13_gram358_right.bind (run row27034Orientation.signs 8 0x6420421042b621b0b460b260b430b130)) = box27034_13_gram362_run0 := by decide +kernel

private theorem box27034_13_gram362_run : box27034_13_gram358_right.bind (run row27034Orientation.signs 8 0x6420421042b621b0b460b260b430b130) = box27034_13_gram362_run0 :=
  box27034_13_gram362_run0_eq

def box27034_13_gram362 : Tree 12 := .close 8 0x6420421042b621b0b460b260b430b130
private theorem box27034_13_gram362_checked : box27034_13_gram362.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram358_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram362_run (by decide +kernel)

def box27034_13_gram358 : Tree 12 := .split 0 0x0 0 11 (92535605998724) box27034_13_gram359 box27034_13_gram362
private theorem box27034_13_gram358_checked : box27034_13_gram358.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram350_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram358_run box27034_13_gram358_left_eq box27034_13_gram358_right_eq box27034_13_gram359_checked box27034_13_gram362_checked

def box27034_13_gram350 : Tree 12 := .split 0 0x0 4 6 (-73001715535640) box27034_13_gram351 box27034_13_gram358
private theorem box27034_13_gram350_checked : box27034_13_gram350.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram349_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram350_run box27034_13_gram350_left_eq box27034_13_gram350_right_eq box27034_13_gram351_checked box27034_13_gram358_checked

private def box27034_13_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram349_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_13_gram363_run0 : Option (Grid 12) := box27034_13_gram363_run0Rows.map Grid.ofRows
private theorem box27034_13_gram363_run0_eq : (box27034_13_gram349_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_13_gram363_run0 := by decide +kernel

private theorem box27034_13_gram363_run : box27034_13_gram349_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_13_gram363_run0 :=
  box27034_13_gram363_run0_eq

private def box27034_13_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram363_run0 0 0 4 6 (-73001715535640) false).map Grid.toRows)
private def box27034_13_gram363_left : Option (Grid 12) := box27034_13_gram363_leftRows.map Grid.ofRows
private theorem box27034_13_gram363_left_eq : splitChild? row27034Orientation.signs box27034_13_gram363_run0 0 0 4 6 (-73001715535640) false = box27034_13_gram363_left := by decide +kernel

private def box27034_13_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram363_run0 0 0 4 6 (-73001715535640) true).map Grid.toRows)
private def box27034_13_gram363_right : Option (Grid 12) := box27034_13_gram363_rightRows.map Grid.ofRows
private theorem box27034_13_gram363_right_eq : splitChild? row27034Orientation.signs box27034_13_gram363_run0 0 0 4 6 (-73001715535640) true = box27034_13_gram363_right := by decide +kernel

private def box27034_13_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram363_left.bind (run row27034Orientation.signs 2 0x42966140))).map Grid.toRows)
private def box27034_13_gram364_run0 : Option (Grid 12) := box27034_13_gram364_run0Rows.map Grid.ofRows
private theorem box27034_13_gram364_run0_eq : (box27034_13_gram363_left.bind (run row27034Orientation.signs 2 0x42966140)) = box27034_13_gram364_run0 := by decide +kernel

private theorem box27034_13_gram364_run : box27034_13_gram363_left.bind (run row27034Orientation.signs 2 0x42966140) = box27034_13_gram364_run0 :=
  box27034_13_gram364_run0_eq

private def box27034_13_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram364_run0 0 0 0 11 (92535605998724) false).map Grid.toRows)
private def box27034_13_gram364_left : Option (Grid 12) := box27034_13_gram364_leftRows.map Grid.ofRows
private theorem box27034_13_gram364_left_eq : splitChild? row27034Orientation.signs box27034_13_gram364_run0 0 0 0 11 (92535605998724) false = box27034_13_gram364_left := by decide +kernel

private def box27034_13_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram364_run0 0 0 0 11 (92535605998724) true).map Grid.toRows)
private def box27034_13_gram364_right : Option (Grid 12) := box27034_13_gram364_rightRows.map Grid.ofRows
private theorem box27034_13_gram364_right_eq : splitChild? row27034Orientation.signs box27034_13_gram364_run0 0 0 0 11 (92535605998724) true = box27034_13_gram364_right := by decide +kernel

private def box27034_13_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram364_left.bind (run row27034Orientation.signs 5 0x4231421021b0b260b130))).map Grid.toRows)
private def box27034_13_gram365_run0 : Option (Grid 12) := box27034_13_gram365_run0Rows.map Grid.ofRows
private theorem box27034_13_gram365_run0_eq : (box27034_13_gram364_left.bind (run row27034Orientation.signs 5 0x4231421021b0b260b130)) = box27034_13_gram365_run0 := by decide +kernel

private theorem box27034_13_gram365_run : box27034_13_gram364_left.bind (run row27034Orientation.signs 5 0x4231421021b0b260b130) = box27034_13_gram365_run0 :=
  box27034_13_gram365_run0_eq

private def box27034_13_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram365_run0 0 0 0 6 (186300274118917) false).map Grid.toRows)
private def box27034_13_gram365_left : Option (Grid 12) := box27034_13_gram365_leftRows.map Grid.ofRows
private theorem box27034_13_gram365_left_eq : splitChild? row27034Orientation.signs box27034_13_gram365_run0 0 0 0 6 (186300274118917) false = box27034_13_gram365_left := by decide +kernel

private def box27034_13_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram365_run0 0 0 0 6 (186300274118917) true).map Grid.toRows)
private def box27034_13_gram365_right : Option (Grid 12) := box27034_13_gram365_rightRows.map Grid.ofRows
private theorem box27034_13_gram365_right_eq : splitChild? row27034Orientation.signs box27034_13_gram365_run0 0 0 0 6 (186300274118917) true = box27034_13_gram365_right := by decide +kernel

private def box27034_13_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram365_left.bind (run row27034Orientation.signs 14 0x429692b3b963b3403240936442b0b4606340b4106310b260b1606140))).map Grid.toRows)
private def box27034_13_gram366_run0 : Option (Grid 12) := box27034_13_gram366_run0Rows.map Grid.ofRows
private theorem box27034_13_gram366_run0_eq : (box27034_13_gram365_left.bind (run row27034Orientation.signs 14 0x429692b3b963b3403240936442b0b4606340b4106310b260b1606140)) = box27034_13_gram366_run0 := by decide +kernel

private theorem box27034_13_gram366_run : box27034_13_gram365_left.bind (run row27034Orientation.signs 14 0x429692b3b963b3403240936442b0b4606340b4106310b260b1606140) = box27034_13_gram366_run0 :=
  box27034_13_gram366_run0_eq

def box27034_13_gram366 : Tree 12 := .close 14 0x429692b3b963b3403240936442b0b4606340b4106310b260b1606140
private theorem box27034_13_gram366_checked : box27034_13_gram366.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram365_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram366_run (by decide +kernel)

private def box27034_13_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram365_right.bind (run row27034Orientation.signs 6 0xb260631060b2b26061406120))).map Grid.toRows)
private def box27034_13_gram367_run0 : Option (Grid 12) := box27034_13_gram367_run0Rows.map Grid.ofRows
private theorem box27034_13_gram367_run0_eq : (box27034_13_gram365_right.bind (run row27034Orientation.signs 6 0xb260631060b2b26061406120)) = box27034_13_gram367_run0 := by decide +kernel

private theorem box27034_13_gram367_run : box27034_13_gram365_right.bind (run row27034Orientation.signs 6 0xb260631060b2b26061406120) = box27034_13_gram367_run0 :=
  box27034_13_gram367_run0_eq

private def box27034_13_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram367_run0 0 0 4 6 (-95661427252296) false).map Grid.toRows)
private def box27034_13_gram367_left : Option (Grid 12) := box27034_13_gram367_leftRows.map Grid.ofRows
private theorem box27034_13_gram367_left_eq : splitChild? row27034Orientation.signs box27034_13_gram367_run0 0 0 4 6 (-95661427252296) false = box27034_13_gram367_left := by decide +kernel

private def box27034_13_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram367_run0 0 0 4 6 (-95661427252296) true).map Grid.toRows)
private def box27034_13_gram367_right : Option (Grid 12) := box27034_13_gram367_rightRows.map Grid.ofRows
private theorem box27034_13_gram367_right_eq : splitChild? row27034Orientation.signs box27034_13_gram367_run0 0 0 4 6 (-95661427252296) true = box27034_13_gram367_right := by decide +kernel

private def box27034_13_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram367_left.bind (run row27034Orientation.signs 20 0x42969231423121b0b140b420321042969364923121b0b1406310321093649164b460216063406140))).map Grid.toRows)
private def box27034_13_gram368_run0 : Option (Grid 12) := box27034_13_gram368_run0Rows.map Grid.ofRows
private theorem box27034_13_gram368_run0_eq : (box27034_13_gram367_left.bind (run row27034Orientation.signs 20 0x42969231423121b0b140b420321042969364923121b0b1406310321093649164b460216063406140)) = box27034_13_gram368_run0 := by decide +kernel

private theorem box27034_13_gram368_run : box27034_13_gram367_left.bind (run row27034Orientation.signs 20 0x42969231423121b0b140b420321042969364923121b0b1406310321093649164b460216063406140) = box27034_13_gram368_run0 :=
  box27034_13_gram368_run0_eq

def box27034_13_gram368 : Tree 12 := .close 20 0x42969231423121b0b140b420321042969364923121b0b1406310321093649164b460216063406140
private theorem box27034_13_gram368_checked : box27034_13_gram368.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram367_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram368_run (by decide +kernel)

private def box27034_13_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram367_right.bind (run row27034Orientation.signs 4 0x6240429692644260))).map Grid.toRows)
private def box27034_13_gram369_run0 : Option (Grid 12) := box27034_13_gram369_run0Rows.map Grid.ofRows
private theorem box27034_13_gram369_run0_eq : (box27034_13_gram367_right.bind (run row27034Orientation.signs 4 0x6240429692644260)) = box27034_13_gram369_run0 := by decide +kernel

private theorem box27034_13_gram369_run : box27034_13_gram367_right.bind (run row27034Orientation.signs 4 0x6240429692644260) = box27034_13_gram369_run0 :=
  box27034_13_gram369_run0_eq

def box27034_13_gram369 : Tree 12 := .close 4 0x6240429692644260
private theorem box27034_13_gram369_checked : box27034_13_gram369.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram367_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram369_run (by decide +kernel)

def box27034_13_gram367 : Tree 12 := .split 6 0xb260631060b2b26061406120 4 6 (-95661427252296) box27034_13_gram368 box27034_13_gram369
private theorem box27034_13_gram367_checked : box27034_13_gram367.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram365_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram367_run box27034_13_gram367_left_eq box27034_13_gram367_right_eq box27034_13_gram368_checked box27034_13_gram369_checked

def box27034_13_gram365 : Tree 12 := .split 5 0x4231421021b0b260b130 0 6 (186300274118917) box27034_13_gram366 box27034_13_gram367
private theorem box27034_13_gram365_checked : box27034_13_gram365.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram364_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram365_run box27034_13_gram365_left_eq box27034_13_gram365_right_eq box27034_13_gram366_checked box27034_13_gram367_checked

private def box27034_13_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram364_right.bind (run row27034Orientation.signs 5 0x421021b0b260b430b130))).map Grid.toRows)
private def box27034_13_gram370_run0 : Option (Grid 12) := box27034_13_gram370_run0Rows.map Grid.ofRows
private theorem box27034_13_gram370_run0_eq : (box27034_13_gram364_right.bind (run row27034Orientation.signs 5 0x421021b0b260b430b130)) = box27034_13_gram370_run0 := by decide +kernel

private theorem box27034_13_gram370_run : box27034_13_gram364_right.bind (run row27034Orientation.signs 5 0x421021b0b260b430b130) = box27034_13_gram370_run0 :=
  box27034_13_gram370_run0_eq

private def box27034_13_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram370_run0 0 0 0 6 (186300274118917) false).map Grid.toRows)
private def box27034_13_gram370_left : Option (Grid 12) := box27034_13_gram370_leftRows.map Grid.ofRows
private theorem box27034_13_gram370_left_eq : splitChild? row27034Orientation.signs box27034_13_gram370_run0 0 0 0 6 (186300274118917) false = box27034_13_gram370_left := by decide +kernel

private def box27034_13_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram370_run0 0 0 0 6 (186300274118917) true).map Grid.toRows)
private def box27034_13_gram370_right : Option (Grid 12) := box27034_13_gram370_rightRows.map Grid.ofRows
private theorem box27034_13_gram370_right_eq : splitChild? row27034Orientation.signs box27034_13_gram370_run0 0 0 0 6 (186300274118917) true = box27034_13_gram370_right := by decide +kernel

private def box27034_13_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram370_left.bind (run row27034Orientation.signs 17 0x6420429692b3b96342b0b4606340b410b310631032109364b260b160634061406310))).map Grid.toRows)
private def box27034_13_gram371_run0 : Option (Grid 12) := box27034_13_gram371_run0Rows.map Grid.ofRows
private theorem box27034_13_gram371_run0_eq : (box27034_13_gram370_left.bind (run row27034Orientation.signs 17 0x6420429692b3b96342b0b4606340b410b310631032109364b260b160634061406310)) = box27034_13_gram371_run0 := by decide +kernel

private theorem box27034_13_gram371_run : box27034_13_gram370_left.bind (run row27034Orientation.signs 17 0x6420429692b3b96342b0b4606340b410b310631032109364b260b160634061406310) = box27034_13_gram371_run0 :=
  box27034_13_gram371_run0_eq

def box27034_13_gram371 : Tree 12 := .close 17 0x6420429692b3b96342b0b4606340b410b310631032109364b260b160634061406310
private theorem box27034_13_gram371_checked : box27034_13_gram371.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram370_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram371_run (by decide +kernel)

private def box27034_13_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram370_right.bind (run row27034Orientation.signs 9 0x4231b410321021b0b1206310b26061406120))).map Grid.toRows)
private def box27034_13_gram372_run0 : Option (Grid 12) := box27034_13_gram372_run0Rows.map Grid.ofRows
private theorem box27034_13_gram372_run0_eq : (box27034_13_gram370_right.bind (run row27034Orientation.signs 9 0x4231b410321021b0b1206310b26061406120)) = box27034_13_gram372_run0 := by decide +kernel

private theorem box27034_13_gram372_run : box27034_13_gram370_right.bind (run row27034Orientation.signs 9 0x4231b410321021b0b1206310b26061406120) = box27034_13_gram372_run0 :=
  box27034_13_gram372_run0_eq

private def box27034_13_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram372_run0 0 0 4 6 (-95661427252296) false).map Grid.toRows)
private def box27034_13_gram372_left : Option (Grid 12) := box27034_13_gram372_leftRows.map Grid.ofRows
private theorem box27034_13_gram372_left_eq : splitChild? row27034Orientation.signs box27034_13_gram372_run0 0 0 4 6 (-95661427252296) false = box27034_13_gram372_left := by decide +kernel

private def box27034_13_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram372_run0 0 0 4 6 (-95661427252296) true).map Grid.toRows)
private def box27034_13_gram372_right : Option (Grid 12) := box27034_13_gram372_rightRows.map Grid.ofRows
private theorem box27034_13_gram372_right_eq : splitChild? row27034Orientation.signs box27034_13_gram372_run0 0 0 4 6 (-95661427252296) true = box27034_13_gram372_right := by decide +kernel

private def box27034_13_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram372_left.bind (run row27034Orientation.signs 11 0x429692b4b96442312140b42042969231936491646340))).map Grid.toRows)
private def box27034_13_gram373_run0 : Option (Grid 12) := box27034_13_gram373_run0Rows.map Grid.ofRows
private theorem box27034_13_gram373_run0_eq : (box27034_13_gram372_left.bind (run row27034Orientation.signs 11 0x429692b4b96442312140b42042969231936491646340)) = box27034_13_gram373_run0 := by decide +kernel

private theorem box27034_13_gram373_run : box27034_13_gram372_left.bind (run row27034Orientation.signs 11 0x429692b4b96442312140b42042969231936491646340) = box27034_13_gram373_run0 :=
  box27034_13_gram373_run0_eq

def box27034_13_gram373 : Tree 12 := .close 11 0x429692b4b96442312140b42042969231936491646340
private theorem box27034_13_gram373_checked : box27034_13_gram373.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram372_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram373_run (by decide +kernel)

private def box27034_13_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram372_right.bind (run row27034Orientation.signs 7 0x429692b3b963b310936442606340))).map Grid.toRows)
private def box27034_13_gram374_run0 : Option (Grid 12) := box27034_13_gram374_run0Rows.map Grid.ofRows
private theorem box27034_13_gram374_run0_eq : (box27034_13_gram372_right.bind (run row27034Orientation.signs 7 0x429692b3b963b310936442606340)) = box27034_13_gram374_run0 := by decide +kernel

private theorem box27034_13_gram374_run : box27034_13_gram372_right.bind (run row27034Orientation.signs 7 0x429692b3b963b310936442606340) = box27034_13_gram374_run0 :=
  box27034_13_gram374_run0_eq

def box27034_13_gram374 : Tree 12 := .close 7 0x429692b3b963b310936442606340
private theorem box27034_13_gram374_checked : box27034_13_gram374.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram372_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram374_run (by decide +kernel)

def box27034_13_gram372 : Tree 12 := .split 9 0x4231b410321021b0b1206310b26061406120 4 6 (-95661427252296) box27034_13_gram373 box27034_13_gram374
private theorem box27034_13_gram372_checked : box27034_13_gram372.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram370_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram372_run box27034_13_gram372_left_eq box27034_13_gram372_right_eq box27034_13_gram373_checked box27034_13_gram374_checked

def box27034_13_gram370 : Tree 12 := .split 5 0x421021b0b260b430b130 0 6 (186300274118917) box27034_13_gram371 box27034_13_gram372
private theorem box27034_13_gram370_checked : box27034_13_gram370.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram364_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram370_run box27034_13_gram370_left_eq box27034_13_gram370_right_eq box27034_13_gram371_checked box27034_13_gram372_checked

def box27034_13_gram364 : Tree 12 := .split 2 0x42966140 0 11 (92535605998724) box27034_13_gram365 box27034_13_gram370
private theorem box27034_13_gram364_checked : box27034_13_gram364.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram363_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram364_run box27034_13_gram364_left_eq box27034_13_gram364_right_eq box27034_13_gram365_checked box27034_13_gram370_checked

private theorem box27034_13_gram375_run : box27034_13_gram363_right.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram363_right :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram363_right

private def box27034_13_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram363_right 0 0 0 11 (92535605998724) false).map Grid.toRows)
private def box27034_13_gram375_left : Option (Grid 12) := box27034_13_gram375_leftRows.map Grid.ofRows
private theorem box27034_13_gram375_left_eq : splitChild? row27034Orientation.signs box27034_13_gram363_right 0 0 0 11 (92535605998724) false = box27034_13_gram375_left := by decide +kernel

private def box27034_13_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram363_right 0 0 0 11 (92535605998724) true).map Grid.toRows)
private def box27034_13_gram375_right : Option (Grid 12) := box27034_13_gram375_rightRows.map Grid.ofRows
private theorem box27034_13_gram375_right_eq : splitChild? row27034Orientation.signs box27034_13_gram363_right 0 0 0 11 (92535605998724) true = box27034_13_gram375_right := by decide +kernel

private def box27034_13_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram375_left.bind (run row27034Orientation.signs 2 0xb430b310))).map Grid.toRows)
private def box27034_13_gram376_run0 : Option (Grid 12) := box27034_13_gram376_run0Rows.map Grid.ofRows
private theorem box27034_13_gram376_run0_eq : (box27034_13_gram375_left.bind (run row27034Orientation.signs 2 0xb430b310)) = box27034_13_gram376_run0 := by decide +kernel

private theorem box27034_13_gram376_run : box27034_13_gram375_left.bind (run row27034Orientation.signs 2 0xb430b310) = box27034_13_gram376_run0 :=
  box27034_13_gram376_run0_eq

private def box27034_13_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram376_run0 0 0 0 6 (186300274118917) false).map Grid.toRows)
private def box27034_13_gram376_left : Option (Grid 12) := box27034_13_gram376_leftRows.map Grid.ofRows
private theorem box27034_13_gram376_left_eq : splitChild? row27034Orientation.signs box27034_13_gram376_run0 0 0 0 6 (186300274118917) false = box27034_13_gram376_left := by decide +kernel

private def box27034_13_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram376_run0 0 0 0 6 (186300274118917) true).map Grid.toRows)
private def box27034_13_gram376_right : Option (Grid 12) := box27034_13_gram376_rightRows.map Grid.ofRows
private theorem box27034_13_gram376_right_eq : splitChild? row27034Orientation.signs box27034_13_gram376_run0 0 0 0 6 (186300274118917) true = box27034_13_gram376_right := by decide +kernel

private def box27034_13_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram376_left.bind (run row27034Orientation.signs 9 0x4296926464b042b0b460b463b26063406310))).map Grid.toRows)
private def box27034_13_gram377_run0 : Option (Grid 12) := box27034_13_gram377_run0Rows.map Grid.ofRows
private theorem box27034_13_gram377_run0_eq : (box27034_13_gram376_left.bind (run row27034Orientation.signs 9 0x4296926464b042b0b460b463b26063406310)) = box27034_13_gram377_run0 := by decide +kernel

private theorem box27034_13_gram377_run : box27034_13_gram376_left.bind (run row27034Orientation.signs 9 0x4296926464b042b0b460b463b26063406310) = box27034_13_gram377_run0 :=
  box27034_13_gram377_run0_eq

def box27034_13_gram377 : Tree 12 := .close 9 0x4296926464b042b0b460b463b26063406310
private theorem box27034_13_gram377_checked : box27034_13_gram377.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram376_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram377_run (by decide +kernel)

private def box27034_13_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram376_right.bind (run row27034Orientation.signs 8 0x42b0b460b41060b2b260b16061406120))).map Grid.toRows)
private def box27034_13_gram378_run0 : Option (Grid 12) := box27034_13_gram378_run0Rows.map Grid.ofRows
private theorem box27034_13_gram378_run0_eq : (box27034_13_gram376_right.bind (run row27034Orientation.signs 8 0x42b0b460b41060b2b260b16061406120)) = box27034_13_gram378_run0 := by decide +kernel

private theorem box27034_13_gram378_run : box27034_13_gram376_right.bind (run row27034Orientation.signs 8 0x42b0b460b41060b2b260b16061406120) = box27034_13_gram378_run0 :=
  box27034_13_gram378_run0_eq

private def box27034_13_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram378_run0 0 0 4 6 (-50342003818984) false).map Grid.toRows)
private def box27034_13_gram378_left : Option (Grid 12) := box27034_13_gram378_leftRows.map Grid.ofRows
private theorem box27034_13_gram378_left_eq : splitChild? row27034Orientation.signs box27034_13_gram378_run0 0 0 4 6 (-50342003818984) false = box27034_13_gram378_left := by decide +kernel

private def box27034_13_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram378_run0 0 0 4 6 (-50342003818984) true).map Grid.toRows)
private def box27034_13_gram378_right : Option (Grid 12) := box27034_13_gram378_rightRows.map Grid.ofRows
private theorem box27034_13_gram378_right_eq : splitChild? row27034Orientation.signs box27034_13_gram378_run0 0 0 4 6 (-50342003818984) true = box27034_13_gram378_right := by decide +kernel

private def box27034_13_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram378_left.bind (run row27034Orientation.signs 2 0x42969264))).map Grid.toRows)
private def box27034_13_gram379_run0 : Option (Grid 12) := box27034_13_gram379_run0Rows.map Grid.ofRows
private theorem box27034_13_gram379_run0_eq : (box27034_13_gram378_left.bind (run row27034Orientation.signs 2 0x42969264)) = box27034_13_gram379_run0 := by decide +kernel

private theorem box27034_13_gram379_run : box27034_13_gram378_left.bind (run row27034Orientation.signs 2 0x42969264) = box27034_13_gram379_run0 :=
  box27034_13_gram379_run0_eq

def box27034_13_gram379 : Tree 12 := .close 2 0x42969264
private theorem box27034_13_gram379_checked : box27034_13_gram379.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram378_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram379_run (by decide +kernel)

private def box27034_13_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram378_right.bind (run row27034Orientation.signs 2 0x64204296))).map Grid.toRows)
private def box27034_13_gram380_run0 : Option (Grid 12) := box27034_13_gram380_run0Rows.map Grid.ofRows
private theorem box27034_13_gram380_run0_eq : (box27034_13_gram378_right.bind (run row27034Orientation.signs 2 0x64204296)) = box27034_13_gram380_run0 := by decide +kernel

private theorem box27034_13_gram380_run : box27034_13_gram378_right.bind (run row27034Orientation.signs 2 0x64204296) = box27034_13_gram380_run0 :=
  box27034_13_gram380_run0_eq

def box27034_13_gram380 : Tree 12 := .close 2 0x64204296
private theorem box27034_13_gram380_checked : box27034_13_gram380.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram378_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram380_run (by decide +kernel)

def box27034_13_gram378 : Tree 12 := .split 8 0x42b0b460b41060b2b260b16061406120 4 6 (-50342003818984) box27034_13_gram379 box27034_13_gram380
private theorem box27034_13_gram378_checked : box27034_13_gram378.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram376_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram378_run box27034_13_gram378_left_eq box27034_13_gram378_right_eq box27034_13_gram379_checked box27034_13_gram380_checked

def box27034_13_gram376 : Tree 12 := .split 2 0xb430b310 0 6 (186300274118917) box27034_13_gram377 box27034_13_gram378
private theorem box27034_13_gram376_checked : box27034_13_gram376.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram375_left = true :=
  Tree.checkToFrom_split_eq box27034_13_gram376_run box27034_13_gram376_left_eq box27034_13_gram376_right_eq box27034_13_gram377_checked box27034_13_gram378_checked

private def box27034_13_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram375_right.bind (run row27034Orientation.signs 5 0x4231421021b0b260b430))).map Grid.toRows)
private def box27034_13_gram381_run0 : Option (Grid 12) := box27034_13_gram381_run0Rows.map Grid.ofRows
private theorem box27034_13_gram381_run0_eq : (box27034_13_gram375_right.bind (run row27034Orientation.signs 5 0x4231421021b0b260b430)) = box27034_13_gram381_run0 := by decide +kernel

private theorem box27034_13_gram381_run : box27034_13_gram375_right.bind (run row27034Orientation.signs 5 0x4231421021b0b260b430) = box27034_13_gram381_run0 :=
  box27034_13_gram381_run0_eq

private def box27034_13_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram381_run0 0 0 0 6 (186300274118917) false).map Grid.toRows)
private def box27034_13_gram381_left : Option (Grid 12) := box27034_13_gram381_leftRows.map Grid.ofRows
private theorem box27034_13_gram381_left_eq : splitChild? row27034Orientation.signs box27034_13_gram381_run0 0 0 0 6 (186300274118917) false = box27034_13_gram381_left := by decide +kernel

private def box27034_13_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram381_run0 0 0 0 6 (186300274118917) true).map Grid.toRows)
private def box27034_13_gram381_right : Option (Grid 12) := box27034_13_gram381_rightRows.map Grid.ofRows
private theorem box27034_13_gram381_right_eq : splitChild? row27034Orientation.signs box27034_13_gram381_run0 0 0 0 6 (186300274118917) true = box27034_13_gram381_right := by decide +kernel

private def box27034_13_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram381_left.bind (run row27034Orientation.signs 5 0x604242b0b460b2604260))).map Grid.toRows)
private def box27034_13_gram382_run0 : Option (Grid 12) := box27034_13_gram382_run0Rows.map Grid.ofRows
private theorem box27034_13_gram382_run0_eq : (box27034_13_gram381_left.bind (run row27034Orientation.signs 5 0x604242b0b460b2604260)) = box27034_13_gram382_run0 := by decide +kernel

private theorem box27034_13_gram382_run : box27034_13_gram381_left.bind (run row27034Orientation.signs 5 0x604242b0b460b2604260) = box27034_13_gram382_run0 :=
  box27034_13_gram382_run0_eq

def box27034_13_gram382 : Tree 12 := .close 5 0x604242b0b460b2604260
private theorem box27034_13_gram382_checked : box27034_13_gram382.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram381_left = true :=
  Tree.checkToFrom_close_eq box27034_13_gram382_run (by decide +kernel)

private def box27034_13_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram381_right.bind (run row27034Orientation.signs 10 0x64204296926464b042b0b460b410b16061406120))).map Grid.toRows)
private def box27034_13_gram383_run0 : Option (Grid 12) := box27034_13_gram383_run0Rows.map Grid.ofRows
private theorem box27034_13_gram383_run0_eq : (box27034_13_gram381_right.bind (run row27034Orientation.signs 10 0x64204296926464b042b0b460b410b16061406120)) = box27034_13_gram383_run0 := by decide +kernel

private theorem box27034_13_gram383_run : box27034_13_gram381_right.bind (run row27034Orientation.signs 10 0x64204296926464b042b0b460b410b16061406120) = box27034_13_gram383_run0 :=
  box27034_13_gram383_run0_eq

def box27034_13_gram383 : Tree 12 := .close 10 0x64204296926464b042b0b460b410b16061406120
private theorem box27034_13_gram383_checked : box27034_13_gram383.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram381_right = true :=
  Tree.checkToFrom_close_eq box27034_13_gram383_run (by decide +kernel)

def box27034_13_gram381 : Tree 12 := .split 5 0x4231421021b0b260b430 0 6 (186300274118917) box27034_13_gram382 box27034_13_gram383
private theorem box27034_13_gram381_checked : box27034_13_gram381.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram375_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram381_run box27034_13_gram381_left_eq box27034_13_gram381_right_eq box27034_13_gram382_checked box27034_13_gram383_checked

def box27034_13_gram375 : Tree 12 := .split 0 0x0 0 11 (92535605998724) box27034_13_gram376 box27034_13_gram381
private theorem box27034_13_gram375_checked : box27034_13_gram375.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram363_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram375_run box27034_13_gram375_left_eq box27034_13_gram375_right_eq box27034_13_gram376_checked box27034_13_gram381_checked

def box27034_13_gram363 : Tree 12 := .split 1 0x6120 4 6 (-73001715535640) box27034_13_gram364 box27034_13_gram375
private theorem box27034_13_gram363_checked : box27034_13_gram363.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram349_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram363_run box27034_13_gram363_left_eq box27034_13_gram363_right_eq box27034_13_gram364_checked box27034_13_gram375_checked

def box27034_13_gram349 : Tree 12 := .split 0 0x0 0 6 (163640562402261) box27034_13_gram350 box27034_13_gram363
private theorem box27034_13_gram349_checked : box27034_13_gram349.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram317_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram349_run box27034_13_gram349_left_eq box27034_13_gram349_right_eq box27034_13_gram350_checked box27034_13_gram363_checked

def box27034_13_gram317 : Tree 12 := .split 0 0x0 0 11 (69250730031354) box27034_13_gram318 box27034_13_gram349
theorem box27034_13_gram317_checked : box27034_13_gram317.checkToFrom row27034Orientation.signs (fun _ => false) box27034_13_gram243_right = true :=
  Tree.checkToFrom_split_eq box27034_13_gram317_run box27034_13_gram317_left_eq box27034_13_gram317_right_eq box27034_13_gram318_checked box27034_13_gram349_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
