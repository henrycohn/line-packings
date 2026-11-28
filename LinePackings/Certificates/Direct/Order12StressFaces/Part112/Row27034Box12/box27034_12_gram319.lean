module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box12.Bounds

/-! # Gram checks for row 27034 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27034_12_gram319_run : box27034_12_gram237_right.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram237_right :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram237_right

private def box27034_12_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram237_right 0 0 0 11 (68557402938539) false).map Grid.toRows)
private def box27034_12_gram319_left : Option (Grid 12) := box27034_12_gram319_leftRows.map Grid.ofRows
private theorem box27034_12_gram319_left_eq : splitChild? row27034Orientation.signs box27034_12_gram237_right 0 0 0 11 (68557402938539) false = box27034_12_gram319_left := by decide +kernel

private def box27034_12_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram237_right 0 0 0 11 (68557402938539) true).map Grid.toRows)
private def box27034_12_gram319_right : Option (Grid 12) := box27034_12_gram319_rightRows.map Grid.ofRows
private theorem box27034_12_gram319_right_eq : splitChild? row27034Orientation.signs box27034_12_gram237_right 0 0 0 11 (68557402938539) true = box27034_12_gram319_right := by decide +kernel

private theorem box27034_12_gram320_run : box27034_12_gram319_left.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram319_left :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram319_left

private def box27034_12_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram319_left 0 0 0 6 (163089952817594) false).map Grid.toRows)
private def box27034_12_gram320_left : Option (Grid 12) := box27034_12_gram320_leftRows.map Grid.ofRows
private theorem box27034_12_gram320_left_eq : splitChild? row27034Orientation.signs box27034_12_gram319_left 0 0 0 6 (163089952817594) false = box27034_12_gram320_left := by decide +kernel

private def box27034_12_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram319_left 0 0 0 6 (163089952817594) true).map Grid.toRows)
private def box27034_12_gram320_right : Option (Grid 12) := box27034_12_gram320_rightRows.map Grid.ofRows
private theorem box27034_12_gram320_right_eq : splitChild? row27034Orientation.signs box27034_12_gram319_left 0 0 0 6 (163089952817594) true = box27034_12_gram320_right := by decide +kernel

private def box27034_12_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram320_left.bind (run row27034Orientation.signs 2 0x61406320))).map Grid.toRows)
private def box27034_12_gram321_run0 : Option (Grid 12) := box27034_12_gram321_run0Rows.map Grid.ofRows
private theorem box27034_12_gram321_run0_eq : (box27034_12_gram320_left.bind (run row27034Orientation.signs 2 0x61406320)) = box27034_12_gram321_run0 := by decide +kernel

private theorem box27034_12_gram321_run : box27034_12_gram320_left.bind (run row27034Orientation.signs 2 0x61406320) = box27034_12_gram321_run0 :=
  box27034_12_gram321_run0_eq

private def box27034_12_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram321_run0 0 0 4 6 (-72088758595504) false).map Grid.toRows)
private def box27034_12_gram321_left : Option (Grid 12) := box27034_12_gram321_leftRows.map Grid.ofRows
private theorem box27034_12_gram321_left_eq : splitChild? row27034Orientation.signs box27034_12_gram321_run0 0 0 4 6 (-72088758595504) false = box27034_12_gram321_left := by decide +kernel

private def box27034_12_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram321_run0 0 0 4 6 (-72088758595504) true).map Grid.toRows)
private def box27034_12_gram321_right : Option (Grid 12) := box27034_12_gram321_rightRows.map Grid.ofRows
private theorem box27034_12_gram321_right_eq : splitChild? row27034Orientation.signs box27034_12_gram321_run0 0 0 4 6 (-72088758595504) true = box27034_12_gram321_right := by decide +kernel

private def box27034_12_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram321_left.bind (run row27034Orientation.signs 1 0x6140))).map Grid.toRows)
private def box27034_12_gram322_run0 : Option (Grid 12) := box27034_12_gram322_run0Rows.map Grid.ofRows
private theorem box27034_12_gram322_run0_eq : (box27034_12_gram321_left.bind (run row27034Orientation.signs 1 0x6140)) = box27034_12_gram322_run0 := by decide +kernel

private theorem box27034_12_gram322_run : box27034_12_gram321_left.bind (run row27034Orientation.signs 1 0x6140) = box27034_12_gram322_run0 :=
  box27034_12_gram322_run0_eq

private def box27034_12_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram322_run0 0 0 0 11 (45218545106856) false).map Grid.toRows)
private def box27034_12_gram322_left : Option (Grid 12) := box27034_12_gram322_leftRows.map Grid.ofRows
private theorem box27034_12_gram322_left_eq : splitChild? row27034Orientation.signs box27034_12_gram322_run0 0 0 0 11 (45218545106856) false = box27034_12_gram322_left := by decide +kernel

private def box27034_12_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram322_run0 0 0 0 11 (45218545106856) true).map Grid.toRows)
private def box27034_12_gram322_right : Option (Grid 12) := box27034_12_gram322_rightRows.map Grid.ofRows
private theorem box27034_12_gram322_right_eq : splitChild? row27034Orientation.signs box27034_12_gram322_run0 0 0 0 11 (45218545106856) true = box27034_12_gram322_right := by decide +kernel

private def box27034_12_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram322_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_12_gram323_run0 : Option (Grid 12) := box27034_12_gram323_run0Rows.map Grid.ofRows
private theorem box27034_12_gram323_run0_eq : (box27034_12_gram322_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_12_gram323_run0 := by decide +kernel

private theorem box27034_12_gram323_run : box27034_12_gram322_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_12_gram323_run0 :=
  box27034_12_gram323_run0_eq

private def box27034_12_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram323_run0 0 0 0 6 (140339654262071) false).map Grid.toRows)
private def box27034_12_gram323_left : Option (Grid 12) := box27034_12_gram323_leftRows.map Grid.ofRows
private theorem box27034_12_gram323_left_eq : splitChild? row27034Orientation.signs box27034_12_gram323_run0 0 0 0 6 (140339654262071) false = box27034_12_gram323_left := by decide +kernel

private def box27034_12_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram323_run0 0 0 0 6 (140339654262071) true).map Grid.toRows)
private def box27034_12_gram323_right : Option (Grid 12) := box27034_12_gram323_rightRows.map Grid.ofRows
private theorem box27034_12_gram323_right_eq : splitChild? row27034Orientation.signs box27034_12_gram323_run0 0 0 0 6 (140339654262071) true = box27034_12_gram323_right := by decide +kernel

private def box27034_12_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram323_left.bind (run row27034Orientation.signs 11 0x429692b3b96332b0b340936442b0b460b26063406310))).map Grid.toRows)
private def box27034_12_gram324_run0 : Option (Grid 12) := box27034_12_gram324_run0Rows.map Grid.ofRows
private theorem box27034_12_gram324_run0_eq : (box27034_12_gram323_left.bind (run row27034Orientation.signs 11 0x429692b3b96332b0b340936442b0b460b26063406310)) = box27034_12_gram324_run0 := by decide +kernel

private theorem box27034_12_gram324_run : box27034_12_gram323_left.bind (run row27034Orientation.signs 11 0x429692b3b96332b0b340936442b0b460b26063406310) = box27034_12_gram324_run0 :=
  box27034_12_gram324_run0_eq

def box27034_12_gram324 : Tree 12 := .close 11 0x429692b3b96332b0b340936442b0b460b26063406310
private theorem box27034_12_gram324_checked : box27034_12_gram324.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram323_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram324_run (by decide +kernel)

private def box27034_12_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram323_right.bind (run row27034Orientation.signs 7 0x624064204296926442b0b460b260))).map Grid.toRows)
private def box27034_12_gram325_run0 : Option (Grid 12) := box27034_12_gram325_run0Rows.map Grid.ofRows
private theorem box27034_12_gram325_run0_eq : (box27034_12_gram323_right.bind (run row27034Orientation.signs 7 0x624064204296926442b0b460b260)) = box27034_12_gram325_run0 := by decide +kernel

private theorem box27034_12_gram325_run : box27034_12_gram323_right.bind (run row27034Orientation.signs 7 0x624064204296926442b0b460b260) = box27034_12_gram325_run0 :=
  box27034_12_gram325_run0_eq

def box27034_12_gram325 : Tree 12 := .close 7 0x624064204296926442b0b460b260
private theorem box27034_12_gram325_checked : box27034_12_gram325.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram323_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram325_run (by decide +kernel)

def box27034_12_gram323 : Tree 12 := .split 1 0xb410 0 6 (140339654262071) box27034_12_gram324 box27034_12_gram325
private theorem box27034_12_gram323_checked : box27034_12_gram323.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram322_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram323_run box27034_12_gram323_left_eq box27034_12_gram323_right_eq box27034_12_gram324_checked box27034_12_gram325_checked

private def box27034_12_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram322_right.bind (run row27034Orientation.signs 2 0xb430b410))).map Grid.toRows)
private def box27034_12_gram326_run0 : Option (Grid 12) := box27034_12_gram326_run0Rows.map Grid.ofRows
private theorem box27034_12_gram326_run0_eq : (box27034_12_gram322_right.bind (run row27034Orientation.signs 2 0xb430b410)) = box27034_12_gram326_run0 := by decide +kernel

private theorem box27034_12_gram326_run : box27034_12_gram322_right.bind (run row27034Orientation.signs 2 0xb430b410) = box27034_12_gram326_run0 :=
  box27034_12_gram326_run0_eq

private def box27034_12_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram326_run0 0 0 0 6 (140339654262071) false).map Grid.toRows)
private def box27034_12_gram326_left : Option (Grid 12) := box27034_12_gram326_leftRows.map Grid.ofRows
private theorem box27034_12_gram326_left_eq : splitChild? row27034Orientation.signs box27034_12_gram326_run0 0 0 0 6 (140339654262071) false = box27034_12_gram326_left := by decide +kernel

private def box27034_12_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram326_run0 0 0 0 6 (140339654262071) true).map Grid.toRows)
private def box27034_12_gram326_right : Option (Grid 12) := box27034_12_gram326_rightRows.map Grid.ofRows
private theorem box27034_12_gram326_right_eq : splitChild? row27034Orientation.signs box27034_12_gram326_run0 0 0 0 6 (140339654262071) true = box27034_12_gram326_right := by decide +kernel

private def box27034_12_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram326_left.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260))).map Grid.toRows)
private def box27034_12_gram327_run0 : Option (Grid 12) := box27034_12_gram327_run0Rows.map Grid.ofRows
private theorem box27034_12_gram327_run0_eq : (box27034_12_gram326_left.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260)) = box27034_12_gram327_run0 := by decide +kernel

private theorem box27034_12_gram327_run : box27034_12_gram326_left.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260) = box27034_12_gram327_run0 :=
  box27034_12_gram327_run0_eq

def box27034_12_gram327 : Tree 12 := .close 6 0x64204296926442b0b460b260
private theorem box27034_12_gram327_checked : box27034_12_gram327.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram326_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram327_run (by decide +kernel)

private def box27034_12_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram326_right.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260))).map Grid.toRows)
private def box27034_12_gram328_run0 : Option (Grid 12) := box27034_12_gram328_run0Rows.map Grid.ofRows
private theorem box27034_12_gram328_run0_eq : (box27034_12_gram326_right.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260)) = box27034_12_gram328_run0 := by decide +kernel

private theorem box27034_12_gram328_run : box27034_12_gram326_right.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260) = box27034_12_gram328_run0 :=
  box27034_12_gram328_run0_eq

def box27034_12_gram328 : Tree 12 := .close 6 0x64204296926442b0b460b260
private theorem box27034_12_gram328_checked : box27034_12_gram328.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram326_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram328_run (by decide +kernel)

def box27034_12_gram326 : Tree 12 := .split 2 0xb430b410 0 6 (140339654262071) box27034_12_gram327 box27034_12_gram328
private theorem box27034_12_gram326_checked : box27034_12_gram326.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram322_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram326_run box27034_12_gram326_left_eq box27034_12_gram326_right_eq box27034_12_gram327_checked box27034_12_gram328_checked

def box27034_12_gram322 : Tree 12 := .split 1 0x6140 0 11 (45218545106856) box27034_12_gram323 box27034_12_gram326
private theorem box27034_12_gram322_checked : box27034_12_gram322.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram321_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram322_run box27034_12_gram322_left_eq box27034_12_gram322_right_eq box27034_12_gram323_checked box27034_12_gram326_checked

private theorem box27034_12_gram329_run : box27034_12_gram321_right.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram321_right :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram321_right

private def box27034_12_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram321_right 0 0 0 11 (45218545106856) false).map Grid.toRows)
private def box27034_12_gram329_left : Option (Grid 12) := box27034_12_gram329_leftRows.map Grid.ofRows
private theorem box27034_12_gram329_left_eq : splitChild? row27034Orientation.signs box27034_12_gram321_right 0 0 0 11 (45218545106856) false = box27034_12_gram329_left := by decide +kernel

private def box27034_12_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram321_right 0 0 0 11 (45218545106856) true).map Grid.toRows)
private def box27034_12_gram329_right : Option (Grid 12) := box27034_12_gram329_rightRows.map Grid.ofRows
private theorem box27034_12_gram329_right_eq : splitChild? row27034Orientation.signs box27034_12_gram321_right 0 0 0 11 (45218545106856) true = box27034_12_gram329_right := by decide +kernel

private def box27034_12_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram329_left.bind (run row27034Orientation.signs 6 0x50b1b260b430b130b410b310))).map Grid.toRows)
private def box27034_12_gram330_run0 : Option (Grid 12) := box27034_12_gram330_run0Rows.map Grid.ofRows
private theorem box27034_12_gram330_run0_eq : (box27034_12_gram329_left.bind (run row27034Orientation.signs 6 0x50b1b260b430b130b410b310)) = box27034_12_gram330_run0 := by decide +kernel

private theorem box27034_12_gram330_run : box27034_12_gram329_left.bind (run row27034Orientation.signs 6 0x50b1b260b430b130b410b310) = box27034_12_gram330_run0 :=
  box27034_12_gram330_run0_eq

private def box27034_12_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram330_run0 0 0 4 6 (-49338460039981) false).map Grid.toRows)
private def box27034_12_gram330_left : Option (Grid 12) := box27034_12_gram330_leftRows.map Grid.ofRows
private theorem box27034_12_gram330_left_eq : splitChild? row27034Orientation.signs box27034_12_gram330_run0 0 0 4 6 (-49338460039981) false = box27034_12_gram330_left := by decide +kernel

private def box27034_12_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram330_run0 0 0 4 6 (-49338460039981) true).map Grid.toRows)
private def box27034_12_gram330_right : Option (Grid 12) := box27034_12_gram330_rightRows.map Grid.ofRows
private theorem box27034_12_gram330_right_eq : splitChild? row27034Orientation.signs box27034_12_gram330_run0 0 0 4 6 (-49338460039981) true = box27034_12_gram330_right := by decide +kernel

private theorem box27034_12_gram331_run : box27034_12_gram330_left.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram330_left :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram330_left

private def box27034_12_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram330_left 0 0 0 6 (140339654262071) false).map Grid.toRows)
private def box27034_12_gram331_left : Option (Grid 12) := box27034_12_gram331_leftRows.map Grid.ofRows
private theorem box27034_12_gram331_left_eq : splitChild? row27034Orientation.signs box27034_12_gram330_left 0 0 0 6 (140339654262071) false = box27034_12_gram331_left := by decide +kernel

private def box27034_12_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram330_left 0 0 0 6 (140339654262071) true).map Grid.toRows)
private def box27034_12_gram331_right : Option (Grid 12) := box27034_12_gram331_rightRows.map Grid.ofRows
private theorem box27034_12_gram331_right_eq : splitChild? row27034Orientation.signs box27034_12_gram330_left 0 0 0 6 (140339654262071) true = box27034_12_gram331_right := by decide +kernel

private def box27034_12_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram331_left.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260))).map Grid.toRows)
private def box27034_12_gram332_run0 : Option (Grid 12) := box27034_12_gram332_run0Rows.map Grid.ofRows
private theorem box27034_12_gram332_run0_eq : (box27034_12_gram331_left.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260)) = box27034_12_gram332_run0 := by decide +kernel

private theorem box27034_12_gram332_run : box27034_12_gram331_left.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260) = box27034_12_gram332_run0 :=
  box27034_12_gram332_run0_eq

def box27034_12_gram332 : Tree 12 := .close 5 0x4296926442b0b460b260
private theorem box27034_12_gram332_checked : box27034_12_gram332.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram331_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram332_run (by decide +kernel)

private def box27034_12_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram331_right.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260))).map Grid.toRows)
private def box27034_12_gram333_run0 : Option (Grid 12) := box27034_12_gram333_run0Rows.map Grid.ofRows
private theorem box27034_12_gram333_run0_eq : (box27034_12_gram331_right.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260)) = box27034_12_gram333_run0 := by decide +kernel

private theorem box27034_12_gram333_run : box27034_12_gram331_right.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260) = box27034_12_gram333_run0 :=
  box27034_12_gram333_run0_eq

def box27034_12_gram333 : Tree 12 := .close 5 0x4296926442b0b460b260
private theorem box27034_12_gram333_checked : box27034_12_gram333.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram331_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram333_run (by decide +kernel)

def box27034_12_gram331 : Tree 12 := .split 0 0x0 0 6 (140339654262071) box27034_12_gram332 box27034_12_gram333
private theorem box27034_12_gram331_checked : box27034_12_gram331.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram330_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram331_run box27034_12_gram331_left_eq box27034_12_gram331_right_eq box27034_12_gram332_checked box27034_12_gram333_checked

private def box27034_12_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram330_right.bind (run row27034Orientation.signs 16 0xb054504154b0b4606042504154b042b0b460b463546363406310429661436340))).map Grid.toRows)
private def box27034_12_gram334_run0 : Option (Grid 12) := box27034_12_gram334_run0Rows.map Grid.ofRows
private theorem box27034_12_gram334_run0_eq : (box27034_12_gram330_right.bind (run row27034Orientation.signs 16 0xb054504154b0b4606042504154b042b0b460b463546363406310429661436340)) = box27034_12_gram334_run0 := by decide +kernel

private theorem box27034_12_gram334_run : box27034_12_gram330_right.bind (run row27034Orientation.signs 16 0xb054504154b0b4606042504154b042b0b460b463546363406310429661436340) = box27034_12_gram334_run0 :=
  box27034_12_gram334_run0_eq

def box27034_12_gram334 : Tree 12 := .close 16 0xb054504154b0b4606042504154b042b0b460b463546363406310429661436340
private theorem box27034_12_gram334_checked : box27034_12_gram334.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram330_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram334_run (by decide +kernel)

def box27034_12_gram330 : Tree 12 := .split 6 0x50b1b260b430b130b410b310 4 6 (-49338460039981) box27034_12_gram331 box27034_12_gram334
private theorem box27034_12_gram330_checked : box27034_12_gram330.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram329_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram330_run box27034_12_gram330_left_eq box27034_12_gram330_right_eq box27034_12_gram331_checked box27034_12_gram334_checked

private def box27034_12_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram329_right.bind (run row27034Orientation.signs 3 0xb430b410b310))).map Grid.toRows)
private def box27034_12_gram335_run0 : Option (Grid 12) := box27034_12_gram335_run0Rows.map Grid.ofRows
private theorem box27034_12_gram335_run0_eq : (box27034_12_gram329_right.bind (run row27034Orientation.signs 3 0xb430b410b310)) = box27034_12_gram335_run0 := by decide +kernel

private theorem box27034_12_gram335_run : box27034_12_gram329_right.bind (run row27034Orientation.signs 3 0xb430b410b310) = box27034_12_gram335_run0 :=
  box27034_12_gram335_run0_eq

private def box27034_12_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram335_run0 0 0 4 6 (-49338460039981) false).map Grid.toRows)
private def box27034_12_gram335_left : Option (Grid 12) := box27034_12_gram335_leftRows.map Grid.ofRows
private theorem box27034_12_gram335_left_eq : splitChild? row27034Orientation.signs box27034_12_gram335_run0 0 0 4 6 (-49338460039981) false = box27034_12_gram335_left := by decide +kernel

private def box27034_12_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram335_run0 0 0 4 6 (-49338460039981) true).map Grid.toRows)
private def box27034_12_gram335_right : Option (Grid 12) := box27034_12_gram335_rightRows.map Grid.ofRows
private theorem box27034_12_gram335_right_eq : splitChild? row27034Orientation.signs box27034_12_gram335_run0 0 0 4 6 (-49338460039981) true = box27034_12_gram335_right := by decide +kernel

private def box27034_12_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram335_left.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_12_gram336_run0 : Option (Grid 12) := box27034_12_gram336_run0Rows.map Grid.ofRows
private theorem box27034_12_gram336_run0_eq : (box27034_12_gram335_left.bind (run row27034Orientation.signs 1 0x4296)) = box27034_12_gram336_run0 := by decide +kernel

private theorem box27034_12_gram336_run : box27034_12_gram335_left.bind (run row27034Orientation.signs 1 0x4296) = box27034_12_gram336_run0 :=
  box27034_12_gram336_run0_eq

private def box27034_12_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram336_run0 0 0 0 6 (140339654262071) false).map Grid.toRows)
private def box27034_12_gram336_left : Option (Grid 12) := box27034_12_gram336_leftRows.map Grid.ofRows
private theorem box27034_12_gram336_left_eq : splitChild? row27034Orientation.signs box27034_12_gram336_run0 0 0 0 6 (140339654262071) false = box27034_12_gram336_left := by decide +kernel

private def box27034_12_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram336_run0 0 0 0 6 (140339654262071) true).map Grid.toRows)
private def box27034_12_gram336_right : Option (Grid 12) := box27034_12_gram336_rightRows.map Grid.ofRows
private theorem box27034_12_gram336_right_eq : splitChild? row27034Orientation.signs box27034_12_gram336_run0 0 0 0 6 (140339654262071) true = box27034_12_gram336_right := by decide +kernel

private def box27034_12_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram336_left.bind (run row27034Orientation.signs 7 0xb294b964926464b042b0b460b260))).map Grid.toRows)
private def box27034_12_gram337_run0 : Option (Grid 12) := box27034_12_gram337_run0Rows.map Grid.ofRows
private theorem box27034_12_gram337_run0_eq : (box27034_12_gram336_left.bind (run row27034Orientation.signs 7 0xb294b964926464b042b0b460b260)) = box27034_12_gram337_run0 := by decide +kernel

private theorem box27034_12_gram337_run : box27034_12_gram336_left.bind (run row27034Orientation.signs 7 0xb294b964926464b042b0b460b260) = box27034_12_gram337_run0 :=
  box27034_12_gram337_run0_eq

def box27034_12_gram337 : Tree 12 := .close 7 0xb294b964926464b042b0b460b260
private theorem box27034_12_gram337_checked : box27034_12_gram337.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram336_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram337_run (by decide +kernel)

private def box27034_12_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram336_right.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260))).map Grid.toRows)
private def box27034_12_gram338_run0 : Option (Grid 12) := box27034_12_gram338_run0Rows.map Grid.ofRows
private theorem box27034_12_gram338_run0_eq : (box27034_12_gram336_right.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260)) = box27034_12_gram338_run0 := by decide +kernel

private theorem box27034_12_gram338_run : box27034_12_gram336_right.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260) = box27034_12_gram338_run0 :=
  box27034_12_gram338_run0_eq

def box27034_12_gram338 : Tree 12 := .close 5 0x4296926442b0b460b260
private theorem box27034_12_gram338_checked : box27034_12_gram338.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram336_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram338_run (by decide +kernel)

def box27034_12_gram336 : Tree 12 := .split 1 0x4296 0 6 (140339654262071) box27034_12_gram337 box27034_12_gram338
private theorem box27034_12_gram336_checked : box27034_12_gram336.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram335_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram336_run box27034_12_gram336_left_eq box27034_12_gram336_right_eq box27034_12_gram337_checked box27034_12_gram338_checked

private def box27034_12_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram335_right.bind (run row27034Orientation.signs 14 0xb064604264b042b0b460b260b430b064b46363406310429661436340))).map Grid.toRows)
private def box27034_12_gram339_run0 : Option (Grid 12) := box27034_12_gram339_run0Rows.map Grid.ofRows
private theorem box27034_12_gram339_run0_eq : (box27034_12_gram335_right.bind (run row27034Orientation.signs 14 0xb064604264b042b0b460b260b430b064b46363406310429661436340)) = box27034_12_gram339_run0 := by decide +kernel

private theorem box27034_12_gram339_run : box27034_12_gram335_right.bind (run row27034Orientation.signs 14 0xb064604264b042b0b460b260b430b064b46363406310429661436340) = box27034_12_gram339_run0 :=
  box27034_12_gram339_run0_eq

def box27034_12_gram339 : Tree 12 := .close 14 0xb064604264b042b0b460b260b430b064b46363406310429661436340
private theorem box27034_12_gram339_checked : box27034_12_gram339.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram335_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram339_run (by decide +kernel)

def box27034_12_gram335 : Tree 12 := .split 3 0xb430b410b310 4 6 (-49338460039981) box27034_12_gram336 box27034_12_gram339
private theorem box27034_12_gram335_checked : box27034_12_gram335.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram329_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram335_run box27034_12_gram335_left_eq box27034_12_gram335_right_eq box27034_12_gram336_checked box27034_12_gram339_checked

def box27034_12_gram329 : Tree 12 := .split 0 0x0 0 11 (45218545106856) box27034_12_gram330 box27034_12_gram335
private theorem box27034_12_gram329_checked : box27034_12_gram329.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram321_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram329_run box27034_12_gram329_left_eq box27034_12_gram329_right_eq box27034_12_gram330_checked box27034_12_gram335_checked

def box27034_12_gram321 : Tree 12 := .split 2 0x61406320 4 6 (-72088758595504) box27034_12_gram322 box27034_12_gram329
private theorem box27034_12_gram321_checked : box27034_12_gram321.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram320_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram321_run box27034_12_gram321_left_eq box27034_12_gram321_right_eq box27034_12_gram322_checked box27034_12_gram329_checked

private def box27034_12_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram320_right.bind (run row27034Orientation.signs 3 0xb062b2606120))).map Grid.toRows)
private def box27034_12_gram340_run0 : Option (Grid 12) := box27034_12_gram340_run0Rows.map Grid.ofRows
private theorem box27034_12_gram340_run0_eq : (box27034_12_gram320_right.bind (run row27034Orientation.signs 3 0xb062b2606120)) = box27034_12_gram340_run0 := by decide +kernel

private theorem box27034_12_gram340_run : box27034_12_gram320_right.bind (run row27034Orientation.signs 3 0xb062b2606120) = box27034_12_gram340_run0 :=
  box27034_12_gram340_run0_eq

private def box27034_12_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram340_run0 0 0 4 6 (-72088758595504) false).map Grid.toRows)
private def box27034_12_gram340_left : Option (Grid 12) := box27034_12_gram340_leftRows.map Grid.ofRows
private theorem box27034_12_gram340_left_eq : splitChild? row27034Orientation.signs box27034_12_gram340_run0 0 0 4 6 (-72088758595504) false = box27034_12_gram340_left := by decide +kernel

private def box27034_12_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram340_run0 0 0 4 6 (-72088758595504) true).map Grid.toRows)
private def box27034_12_gram340_right : Option (Grid 12) := box27034_12_gram340_rightRows.map Grid.ofRows
private theorem box27034_12_gram340_right_eq : splitChild? row27034Orientation.signs box27034_12_gram340_run0 0 0 4 6 (-72088758595504) true = box27034_12_gram340_right := by decide +kernel

private theorem box27034_12_gram341_run : box27034_12_gram340_left.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram340_left :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram340_left

private def box27034_12_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram340_left 0 0 0 6 (185840251373117) false).map Grid.toRows)
private def box27034_12_gram341_left : Option (Grid 12) := box27034_12_gram341_leftRows.map Grid.ofRows
private theorem box27034_12_gram341_left_eq : splitChild? row27034Orientation.signs box27034_12_gram340_left 0 0 0 6 (185840251373117) false = box27034_12_gram341_left := by decide +kernel

private def box27034_12_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram340_left 0 0 0 6 (185840251373117) true).map Grid.toRows)
private def box27034_12_gram341_right : Option (Grid 12) := box27034_12_gram341_rightRows.map Grid.ofRows
private theorem box27034_12_gram341_right_eq : splitChild? row27034Orientation.signs box27034_12_gram340_left 0 0 0 6 (185840251373117) true = box27034_12_gram341_right := by decide +kernel

private def box27034_12_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram341_left.bind (run row27034Orientation.signs 6 0x42b0b2606310421021606140))).map Grid.toRows)
private def box27034_12_gram342_run0 : Option (Grid 12) := box27034_12_gram342_run0Rows.map Grid.ofRows
private theorem box27034_12_gram342_run0_eq : (box27034_12_gram341_left.bind (run row27034Orientation.signs 6 0x42b0b2606310421021606140)) = box27034_12_gram342_run0 := by decide +kernel

private theorem box27034_12_gram342_run : box27034_12_gram341_left.bind (run row27034Orientation.signs 6 0x42b0b2606310421021606140) = box27034_12_gram342_run0 :=
  box27034_12_gram342_run0_eq

private def box27034_12_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram342_run0 0 0 4 6 (-94839057151027) false).map Grid.toRows)
private def box27034_12_gram342_left : Option (Grid 12) := box27034_12_gram342_leftRows.map Grid.ofRows
private theorem box27034_12_gram342_left_eq : splitChild? row27034Orientation.signs box27034_12_gram342_run0 0 0 4 6 (-94839057151027) false = box27034_12_gram342_left := by decide +kernel

private def box27034_12_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram342_run0 0 0 4 6 (-94839057151027) true).map Grid.toRows)
private def box27034_12_gram342_right : Option (Grid 12) := box27034_12_gram342_rightRows.map Grid.ofRows
private theorem box27034_12_gram342_right_eq : splitChild? row27034Orientation.signs box27034_12_gram342_run0 0 0 4 6 (-94839057151027) true = box27034_12_gram342_right := by decide +kernel

private def box27034_12_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram342_left.bind (run row27034Orientation.signs 9 0x429692313210936491644260216063406140))).map Grid.toRows)
private def box27034_12_gram343_run0 : Option (Grid 12) := box27034_12_gram343_run0Rows.map Grid.ofRows
private theorem box27034_12_gram343_run0_eq : (box27034_12_gram342_left.bind (run row27034Orientation.signs 9 0x429692313210936491644260216063406140)) = box27034_12_gram343_run0 := by decide +kernel

private theorem box27034_12_gram343_run : box27034_12_gram342_left.bind (run row27034Orientation.signs 9 0x429692313210936491644260216063406140) = box27034_12_gram343_run0 :=
  box27034_12_gram343_run0_eq

def box27034_12_gram343 : Tree 12 := .close 9 0x429692313210936491644260216063406140
private theorem box27034_12_gram343_checked : box27034_12_gram343.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram342_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram343_run (by decide +kernel)

private def box27034_12_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram342_right.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_12_gram344_run0 : Option (Grid 12) := box27034_12_gram344_run0Rows.map Grid.ofRows
private theorem box27034_12_gram344_run0_eq : (box27034_12_gram342_right.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_12_gram344_run0 := by decide +kernel

private theorem box27034_12_gram344_run : box27034_12_gram342_right.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_12_gram344_run0 :=
  box27034_12_gram344_run0_eq

def box27034_12_gram344 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_12_gram344_checked : box27034_12_gram344.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram342_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram344_run (by decide +kernel)

def box27034_12_gram342 : Tree 12 := .split 6 0x42b0b2606310421021606140 4 6 (-94839057151027) box27034_12_gram343 box27034_12_gram344
private theorem box27034_12_gram342_checked : box27034_12_gram342.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram341_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram342_run box27034_12_gram342_left_eq box27034_12_gram342_right_eq box27034_12_gram343_checked box27034_12_gram344_checked

private def box27034_12_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram341_right.bind (run row27034Orientation.signs 25 0x6240429692b3b96360b2b94242b0b460b2606340b410b3103210936460b2b062b26021606340631060b2b062b26061406120))).map Grid.toRows)
private def box27034_12_gram345_run0 : Option (Grid 12) := box27034_12_gram345_run0Rows.map Grid.ofRows
private theorem box27034_12_gram345_run0_eq : (box27034_12_gram341_right.bind (run row27034Orientation.signs 25 0x6240429692b3b96360b2b94242b0b460b2606340b410b3103210936460b2b062b26021606340631060b2b062b26061406120)) = box27034_12_gram345_run0 := by decide +kernel

private theorem box27034_12_gram345_run : box27034_12_gram341_right.bind (run row27034Orientation.signs 25 0x6240429692b3b96360b2b94242b0b460b2606340b410b3103210936460b2b062b26021606340631060b2b062b26061406120) = box27034_12_gram345_run0 :=
  box27034_12_gram345_run0_eq

def box27034_12_gram345 : Tree 12 := .close 25 0x6240429692b3b96360b2b94242b0b460b2606340b410b3103210936460b2b062b26021606340631060b2b062b26061406120
private theorem box27034_12_gram345_checked : box27034_12_gram345.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram341_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram345_run (by decide +kernel)

def box27034_12_gram341 : Tree 12 := .split 0 0x0 0 6 (185840251373117) box27034_12_gram342 box27034_12_gram345
private theorem box27034_12_gram341_checked : box27034_12_gram341.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram340_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram341_run box27034_12_gram341_left_eq box27034_12_gram341_right_eq box27034_12_gram342_checked box27034_12_gram345_checked

private theorem box27034_12_gram346_run : box27034_12_gram340_right.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram340_right :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram340_right

private def box27034_12_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram340_right 0 0 0 6 (185840251373117) false).map Grid.toRows)
private def box27034_12_gram346_left : Option (Grid 12) := box27034_12_gram346_leftRows.map Grid.ofRows
private theorem box27034_12_gram346_left_eq : splitChild? row27034Orientation.signs box27034_12_gram340_right 0 0 0 6 (185840251373117) false = box27034_12_gram346_left := by decide +kernel

private def box27034_12_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram340_right 0 0 0 6 (185840251373117) true).map Grid.toRows)
private def box27034_12_gram346_right : Option (Grid 12) := box27034_12_gram346_rightRows.map Grid.ofRows
private theorem box27034_12_gram346_right_eq : splitChild? row27034Orientation.signs box27034_12_gram340_right 0 0 0 6 (185840251373117) true = box27034_12_gram346_right := by decide +kernel

private def box27034_12_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram346_left.bind (run row27034Orientation.signs 9 0x42b0b260b430b4104210b062b26021606140))).map Grid.toRows)
private def box27034_12_gram347_run0 : Option (Grid 12) := box27034_12_gram347_run0Rows.map Grid.ofRows
private theorem box27034_12_gram347_run0_eq : (box27034_12_gram346_left.bind (run row27034Orientation.signs 9 0x42b0b260b430b4104210b062b26021606140)) = box27034_12_gram347_run0 := by decide +kernel

private theorem box27034_12_gram347_run : box27034_12_gram346_left.bind (run row27034Orientation.signs 9 0x42b0b260b430b4104210b062b26021606140) = box27034_12_gram347_run0 :=
  box27034_12_gram347_run0_eq

private def box27034_12_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram347_run0 0 0 4 6 (-49338460039981) false).map Grid.toRows)
private def box27034_12_gram347_left : Option (Grid 12) := box27034_12_gram347_leftRows.map Grid.ofRows
private theorem box27034_12_gram347_left_eq : splitChild? row27034Orientation.signs box27034_12_gram347_run0 0 0 4 6 (-49338460039981) false = box27034_12_gram347_left := by decide +kernel

private def box27034_12_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram347_run0 0 0 4 6 (-49338460039981) true).map Grid.toRows)
private def box27034_12_gram347_right : Option (Grid 12) := box27034_12_gram347_rightRows.map Grid.ofRows
private theorem box27034_12_gram347_right_eq : splitChild? row27034Orientation.signs box27034_12_gram347_run0 0 0 4 6 (-49338460039981) true = box27034_12_gram347_right := by decide +kernel

private def box27034_12_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram347_left.bind (run row27034Orientation.signs 3 0x429692644260))).map Grid.toRows)
private def box27034_12_gram348_run0 : Option (Grid 12) := box27034_12_gram348_run0Rows.map Grid.ofRows
private theorem box27034_12_gram348_run0_eq : (box27034_12_gram347_left.bind (run row27034Orientation.signs 3 0x429692644260)) = box27034_12_gram348_run0 := by decide +kernel

private theorem box27034_12_gram348_run : box27034_12_gram347_left.bind (run row27034Orientation.signs 3 0x429692644260) = box27034_12_gram348_run0 :=
  box27034_12_gram348_run0_eq

def box27034_12_gram348 : Tree 12 := .close 3 0x429692644260
private theorem box27034_12_gram348_checked : box27034_12_gram348.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram347_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram348_run (by decide +kernel)

private def box27034_12_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram347_right.bind (run row27034Orientation.signs 2 0x64204296))).map Grid.toRows)
private def box27034_12_gram349_run0 : Option (Grid 12) := box27034_12_gram349_run0Rows.map Grid.ofRows
private theorem box27034_12_gram349_run0_eq : (box27034_12_gram347_right.bind (run row27034Orientation.signs 2 0x64204296)) = box27034_12_gram349_run0 := by decide +kernel

private theorem box27034_12_gram349_run : box27034_12_gram347_right.bind (run row27034Orientation.signs 2 0x64204296) = box27034_12_gram349_run0 :=
  box27034_12_gram349_run0_eq

def box27034_12_gram349 : Tree 12 := .close 2 0x64204296
private theorem box27034_12_gram349_checked : box27034_12_gram349.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram347_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram349_run (by decide +kernel)

def box27034_12_gram347 : Tree 12 := .split 9 0x42b0b260b430b4104210b062b26021606140 4 6 (-49338460039981) box27034_12_gram348 box27034_12_gram349
private theorem box27034_12_gram347_checked : box27034_12_gram347.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram346_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram347_run box27034_12_gram347_left_eq box27034_12_gram347_right_eq box27034_12_gram348_checked box27034_12_gram349_checked

private def box27034_12_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram346_right.bind (run row27034Orientation.signs 29 0x3194936292b032b0b260b340631090b6b96460b2b0629062b460b2606140b430b410926460b2b062b2604260421060b2b062b260216061406120))).map Grid.toRows)
private def box27034_12_gram350_run0 : Option (Grid 12) := box27034_12_gram350_run0Rows.map Grid.ofRows
private theorem box27034_12_gram350_run0_eq : (box27034_12_gram346_right.bind (run row27034Orientation.signs 29 0x3194936292b032b0b260b340631090b6b96460b2b0629062b460b2606140b430b410926460b2b062b2604260421060b2b062b260216061406120)) = box27034_12_gram350_run0 := by decide +kernel

private theorem box27034_12_gram350_run : box27034_12_gram346_right.bind (run row27034Orientation.signs 29 0x3194936292b032b0b260b340631090b6b96460b2b0629062b460b2606140b430b410926460b2b062b2604260421060b2b062b260216061406120) = box27034_12_gram350_run0 :=
  box27034_12_gram350_run0_eq

def box27034_12_gram350 : Tree 12 := .close 29 0x3194936292b032b0b260b340631090b6b96460b2b0629062b460b2606140b430b410926460b2b062b2604260421060b2b062b260216061406120
private theorem box27034_12_gram350_checked : box27034_12_gram350.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram346_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram350_run (by decide +kernel)

def box27034_12_gram346 : Tree 12 := .split 0 0x0 0 6 (185840251373117) box27034_12_gram347 box27034_12_gram350
private theorem box27034_12_gram346_checked : box27034_12_gram346.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram340_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram346_run box27034_12_gram346_left_eq box27034_12_gram346_right_eq box27034_12_gram347_checked box27034_12_gram350_checked

def box27034_12_gram340 : Tree 12 := .split 3 0xb062b2606120 4 6 (-72088758595504) box27034_12_gram341 box27034_12_gram346
private theorem box27034_12_gram340_checked : box27034_12_gram340.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram320_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram340_run box27034_12_gram340_left_eq box27034_12_gram340_right_eq box27034_12_gram341_checked box27034_12_gram346_checked

def box27034_12_gram320 : Tree 12 := .split 0 0x0 0 6 (163089952817594) box27034_12_gram321 box27034_12_gram340
private theorem box27034_12_gram320_checked : box27034_12_gram320.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram319_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram320_run box27034_12_gram320_left_eq box27034_12_gram320_right_eq box27034_12_gram321_checked box27034_12_gram340_checked

private theorem box27034_12_gram351_run : box27034_12_gram319_right.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram319_right :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram319_right

private def box27034_12_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram319_right 0 0 0 6 (163089952817594) false).map Grid.toRows)
private def box27034_12_gram351_left : Option (Grid 12) := box27034_12_gram351_leftRows.map Grid.ofRows
private theorem box27034_12_gram351_left_eq : splitChild? row27034Orientation.signs box27034_12_gram319_right 0 0 0 6 (163089952817594) false = box27034_12_gram351_left := by decide +kernel

private def box27034_12_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram319_right 0 0 0 6 (163089952817594) true).map Grid.toRows)
private def box27034_12_gram351_right : Option (Grid 12) := box27034_12_gram351_rightRows.map Grid.ofRows
private theorem box27034_12_gram351_right_eq : splitChild? row27034Orientation.signs box27034_12_gram319_right 0 0 0 6 (163089952817594) true = box27034_12_gram351_right := by decide +kernel

private theorem box27034_12_gram352_run : box27034_12_gram351_left.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram351_left :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram351_left

private def box27034_12_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram351_left 0 0 4 6 (-72088758595504) false).map Grid.toRows)
private def box27034_12_gram352_left : Option (Grid 12) := box27034_12_gram352_leftRows.map Grid.ofRows
private theorem box27034_12_gram352_left_eq : splitChild? row27034Orientation.signs box27034_12_gram351_left 0 0 4 6 (-72088758595504) false = box27034_12_gram352_left := by decide +kernel

private def box27034_12_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram351_left 0 0 4 6 (-72088758595504) true).map Grid.toRows)
private def box27034_12_gram352_right : Option (Grid 12) := box27034_12_gram352_rightRows.map Grid.ofRows
private theorem box27034_12_gram352_right_eq : splitChild? row27034Orientation.signs box27034_12_gram351_left 0 0 4 6 (-72088758595504) true = box27034_12_gram352_right := by decide +kernel

private def box27034_12_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram352_left.bind (run row27034Orientation.signs 1 0x6140))).map Grid.toRows)
private def box27034_12_gram353_run0 : Option (Grid 12) := box27034_12_gram353_run0Rows.map Grid.ofRows
private theorem box27034_12_gram353_run0_eq : (box27034_12_gram352_left.bind (run row27034Orientation.signs 1 0x6140)) = box27034_12_gram353_run0 := by decide +kernel

private theorem box27034_12_gram353_run : box27034_12_gram352_left.bind (run row27034Orientation.signs 1 0x6140) = box27034_12_gram353_run0 :=
  box27034_12_gram353_run0_eq

private def box27034_12_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram353_run0 0 0 0 11 (91896260770222) false).map Grid.toRows)
private def box27034_12_gram353_left : Option (Grid 12) := box27034_12_gram353_leftRows.map Grid.ofRows
private theorem box27034_12_gram353_left_eq : splitChild? row27034Orientation.signs box27034_12_gram353_run0 0 0 0 11 (91896260770222) false = box27034_12_gram353_left := by decide +kernel

private def box27034_12_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram353_run0 0 0 0 11 (91896260770222) true).map Grid.toRows)
private def box27034_12_gram353_right : Option (Grid 12) := box27034_12_gram353_rightRows.map Grid.ofRows
private theorem box27034_12_gram353_right_eq : splitChild? row27034Orientation.signs box27034_12_gram353_run0 0 0 0 11 (91896260770222) true = box27034_12_gram353_right := by decide +kernel

private def box27034_12_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram353_left.bind (run row27034Orientation.signs 3 0xb430b130b310))).map Grid.toRows)
private def box27034_12_gram354_run0 : Option (Grid 12) := box27034_12_gram354_run0Rows.map Grid.ofRows
private theorem box27034_12_gram354_run0_eq : (box27034_12_gram353_left.bind (run row27034Orientation.signs 3 0xb430b130b310)) = box27034_12_gram354_run0 := by decide +kernel

private theorem box27034_12_gram354_run : box27034_12_gram353_left.bind (run row27034Orientation.signs 3 0xb430b130b310) = box27034_12_gram354_run0 :=
  box27034_12_gram354_run0_eq

private def box27034_12_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram354_run0 0 0 0 6 (140339654262071) false).map Grid.toRows)
private def box27034_12_gram354_left : Option (Grid 12) := box27034_12_gram354_leftRows.map Grid.ofRows
private theorem box27034_12_gram354_left_eq : splitChild? row27034Orientation.signs box27034_12_gram354_run0 0 0 0 6 (140339654262071) false = box27034_12_gram354_left := by decide +kernel

private def box27034_12_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram354_run0 0 0 0 6 (140339654262071) true).map Grid.toRows)
private def box27034_12_gram354_right : Option (Grid 12) := box27034_12_gram354_rightRows.map Grid.ofRows
private theorem box27034_12_gram354_right_eq : splitChild? row27034Orientation.signs box27034_12_gram354_run0 0 0 0 6 (140339654262071) true = box27034_12_gram354_right := by decide +kernel

private def box27034_12_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram354_left.bind (run row27034Orientation.signs 16 0x429692b3b963b34142b0b460b160614032109364b463614321b0b26063406310))).map Grid.toRows)
private def box27034_12_gram355_run0 : Option (Grid 12) := box27034_12_gram355_run0Rows.map Grid.ofRows
private theorem box27034_12_gram355_run0_eq : (box27034_12_gram354_left.bind (run row27034Orientation.signs 16 0x429692b3b963b34142b0b460b160614032109364b463614321b0b26063406310)) = box27034_12_gram355_run0 := by decide +kernel

private theorem box27034_12_gram355_run : box27034_12_gram354_left.bind (run row27034Orientation.signs 16 0x429692b3b963b34142b0b460b160614032109364b463614321b0b26063406310) = box27034_12_gram355_run0 :=
  box27034_12_gram355_run0_eq

def box27034_12_gram355 : Tree 12 := .close 16 0x429692b3b963b34142b0b460b160614032109364b463614321b0b26063406310
private theorem box27034_12_gram355_checked : box27034_12_gram355.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram354_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram355_run (by decide +kernel)

private def box27034_12_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram354_right.bind (run row27034Orientation.signs 9 0x4296926442b0b460b46363406310b2606120))).map Grid.toRows)
private def box27034_12_gram356_run0 : Option (Grid 12) := box27034_12_gram356_run0Rows.map Grid.ofRows
private theorem box27034_12_gram356_run0_eq : (box27034_12_gram354_right.bind (run row27034Orientation.signs 9 0x4296926442b0b460b46363406310b2606120)) = box27034_12_gram356_run0 := by decide +kernel

private theorem box27034_12_gram356_run : box27034_12_gram354_right.bind (run row27034Orientation.signs 9 0x4296926442b0b460b46363406310b2606120) = box27034_12_gram356_run0 :=
  box27034_12_gram356_run0_eq

def box27034_12_gram356 : Tree 12 := .close 9 0x4296926442b0b460b46363406310b2606120
private theorem box27034_12_gram356_checked : box27034_12_gram356.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram354_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram356_run (by decide +kernel)

def box27034_12_gram354 : Tree 12 := .split 3 0xb430b130b310 0 6 (140339654262071) box27034_12_gram355 box27034_12_gram356
private theorem box27034_12_gram354_checked : box27034_12_gram354.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram353_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram354_run box27034_12_gram354_left_eq box27034_12_gram354_right_eq box27034_12_gram355_checked box27034_12_gram356_checked

private def box27034_12_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram353_right.bind (run row27034Orientation.signs 2 0xb430b410))).map Grid.toRows)
private def box27034_12_gram357_run0 : Option (Grid 12) := box27034_12_gram357_run0Rows.map Grid.ofRows
private theorem box27034_12_gram357_run0_eq : (box27034_12_gram353_right.bind (run row27034Orientation.signs 2 0xb430b410)) = box27034_12_gram357_run0 := by decide +kernel

private theorem box27034_12_gram357_run : box27034_12_gram353_right.bind (run row27034Orientation.signs 2 0xb430b410) = box27034_12_gram357_run0 :=
  box27034_12_gram357_run0_eq

private def box27034_12_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram357_run0 0 0 0 6 (140339654262071) false).map Grid.toRows)
private def box27034_12_gram357_left : Option (Grid 12) := box27034_12_gram357_leftRows.map Grid.ofRows
private theorem box27034_12_gram357_left_eq : splitChild? row27034Orientation.signs box27034_12_gram357_run0 0 0 0 6 (140339654262071) false = box27034_12_gram357_left := by decide +kernel

private def box27034_12_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram357_run0 0 0 0 6 (140339654262071) true).map Grid.toRows)
private def box27034_12_gram357_right : Option (Grid 12) := box27034_12_gram357_rightRows.map Grid.ofRows
private theorem box27034_12_gram357_right_eq : splitChild? row27034Orientation.signs box27034_12_gram357_run0 0 0 0 6 (140339654262071) true = box27034_12_gram357_right := by decide +kernel

private def box27034_12_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram357_left.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_12_gram358_run0 : Option (Grid 12) := box27034_12_gram358_run0Rows.map Grid.ofRows
private theorem box27034_12_gram358_run0_eq : (box27034_12_gram357_left.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_12_gram358_run0 := by decide +kernel

private theorem box27034_12_gram358_run : box27034_12_gram357_left.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_12_gram358_run0 :=
  box27034_12_gram358_run0_eq

def box27034_12_gram358 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_12_gram358_checked : box27034_12_gram358.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram357_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram358_run (by decide +kernel)

private def box27034_12_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram357_right.bind (run row27034Orientation.signs 14 0x209692b490b4b96464b042b0b460b4636340b310631090b6b2606120))).map Grid.toRows)
private def box27034_12_gram359_run0 : Option (Grid 12) := box27034_12_gram359_run0Rows.map Grid.ofRows
private theorem box27034_12_gram359_run0_eq : (box27034_12_gram357_right.bind (run row27034Orientation.signs 14 0x209692b490b4b96464b042b0b460b4636340b310631090b6b2606120)) = box27034_12_gram359_run0 := by decide +kernel

private theorem box27034_12_gram359_run : box27034_12_gram357_right.bind (run row27034Orientation.signs 14 0x209692b490b4b96464b042b0b460b4636340b310631090b6b2606120) = box27034_12_gram359_run0 :=
  box27034_12_gram359_run0_eq

def box27034_12_gram359 : Tree 12 := .close 14 0x209692b490b4b96464b042b0b460b4636340b310631090b6b2606120
private theorem box27034_12_gram359_checked : box27034_12_gram359.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram357_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram359_run (by decide +kernel)

def box27034_12_gram357 : Tree 12 := .split 2 0xb430b410 0 6 (140339654262071) box27034_12_gram358 box27034_12_gram359
private theorem box27034_12_gram357_checked : box27034_12_gram357.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram353_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram357_run box27034_12_gram357_left_eq box27034_12_gram357_right_eq box27034_12_gram358_checked box27034_12_gram359_checked

def box27034_12_gram353 : Tree 12 := .split 1 0x6140 0 11 (91896260770222) box27034_12_gram354 box27034_12_gram357
private theorem box27034_12_gram353_checked : box27034_12_gram353.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram352_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram353_run box27034_12_gram353_left_eq box27034_12_gram353_right_eq box27034_12_gram354_checked box27034_12_gram357_checked

private theorem box27034_12_gram360_run : box27034_12_gram352_right.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram352_right :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram352_right

private def box27034_12_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram352_right 0 0 0 11 (91896260770222) false).map Grid.toRows)
private def box27034_12_gram360_left : Option (Grid 12) := box27034_12_gram360_leftRows.map Grid.ofRows
private theorem box27034_12_gram360_left_eq : splitChild? row27034Orientation.signs box27034_12_gram352_right 0 0 0 11 (91896260770222) false = box27034_12_gram360_left := by decide +kernel

private def box27034_12_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram352_right 0 0 0 11 (91896260770222) true).map Grid.toRows)
private def box27034_12_gram360_right : Option (Grid 12) := box27034_12_gram360_rightRows.map Grid.ofRows
private theorem box27034_12_gram360_right_eq : splitChild? row27034Orientation.signs box27034_12_gram352_right 0 0 0 11 (91896260770222) true = box27034_12_gram360_right := by decide +kernel

private def box27034_12_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram360_left.bind (run row27034Orientation.signs 7 0x42b0421021b0b260b430b130b410))).map Grid.toRows)
private def box27034_12_gram361_run0 : Option (Grid 12) := box27034_12_gram361_run0Rows.map Grid.ofRows
private theorem box27034_12_gram361_run0_eq : (box27034_12_gram360_left.bind (run row27034Orientation.signs 7 0x42b0421021b0b260b430b130b410)) = box27034_12_gram361_run0 := by decide +kernel

private theorem box27034_12_gram361_run : box27034_12_gram360_left.bind (run row27034Orientation.signs 7 0x42b0421021b0b260b430b130b410) = box27034_12_gram361_run0 :=
  box27034_12_gram361_run0_eq

private def box27034_12_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram361_run0 0 0 4 6 (-49338460039981) false).map Grid.toRows)
private def box27034_12_gram361_left : Option (Grid 12) := box27034_12_gram361_leftRows.map Grid.ofRows
private theorem box27034_12_gram361_left_eq : splitChild? row27034Orientation.signs box27034_12_gram361_run0 0 0 4 6 (-49338460039981) false = box27034_12_gram361_left := by decide +kernel

private def box27034_12_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram361_run0 0 0 4 6 (-49338460039981) true).map Grid.toRows)
private def box27034_12_gram361_right : Option (Grid 12) := box27034_12_gram361_rightRows.map Grid.ofRows
private theorem box27034_12_gram361_right_eq : splitChild? row27034Orientation.signs box27034_12_gram361_run0 0 0 4 6 (-49338460039981) true = box27034_12_gram361_right := by decide +kernel

private def box27034_12_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram361_left.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_12_gram362_run0 : Option (Grid 12) := box27034_12_gram362_run0Rows.map Grid.ofRows
private theorem box27034_12_gram362_run0_eq : (box27034_12_gram361_left.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_12_gram362_run0 := by decide +kernel

private theorem box27034_12_gram362_run : box27034_12_gram361_left.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_12_gram362_run0 :=
  box27034_12_gram362_run0_eq

def box27034_12_gram362 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_12_gram362_checked : box27034_12_gram362.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram361_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram362_run (by decide +kernel)

private def box27034_12_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram361_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_12_gram363_run0 : Option (Grid 12) := box27034_12_gram363_run0Rows.map Grid.ofRows
private theorem box27034_12_gram363_run0_eq : (box27034_12_gram361_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_12_gram363_run0 := by decide +kernel

private theorem box27034_12_gram363_run : box27034_12_gram361_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_12_gram363_run0 :=
  box27034_12_gram363_run0_eq

def box27034_12_gram363 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_12_gram363_checked : box27034_12_gram363.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram361_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram363_run (by decide +kernel)

def box27034_12_gram361 : Tree 12 := .split 7 0x42b0421021b0b260b430b130b410 4 6 (-49338460039981) box27034_12_gram362 box27034_12_gram363
private theorem box27034_12_gram361_checked : box27034_12_gram361.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram360_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram361_run box27034_12_gram361_left_eq box27034_12_gram361_right_eq box27034_12_gram362_checked box27034_12_gram363_checked

private def box27034_12_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram360_right.bind (run row27034Orientation.signs 8 0x6420421042b621b0b460b260b430b130))).map Grid.toRows)
private def box27034_12_gram364_run0 : Option (Grid 12) := box27034_12_gram364_run0Rows.map Grid.ofRows
private theorem box27034_12_gram364_run0_eq : (box27034_12_gram360_right.bind (run row27034Orientation.signs 8 0x6420421042b621b0b460b260b430b130)) = box27034_12_gram364_run0 := by decide +kernel

private theorem box27034_12_gram364_run : box27034_12_gram360_right.bind (run row27034Orientation.signs 8 0x6420421042b621b0b460b260b430b130) = box27034_12_gram364_run0 :=
  box27034_12_gram364_run0_eq

def box27034_12_gram364 : Tree 12 := .close 8 0x6420421042b621b0b460b260b430b130
private theorem box27034_12_gram364_checked : box27034_12_gram364.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram360_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram364_run (by decide +kernel)

def box27034_12_gram360 : Tree 12 := .split 0 0x0 0 11 (91896260770222) box27034_12_gram361 box27034_12_gram364
private theorem box27034_12_gram360_checked : box27034_12_gram360.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram352_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram360_run box27034_12_gram360_left_eq box27034_12_gram360_right_eq box27034_12_gram361_checked box27034_12_gram364_checked

def box27034_12_gram352 : Tree 12 := .split 0 0x0 4 6 (-72088758595504) box27034_12_gram353 box27034_12_gram360
private theorem box27034_12_gram352_checked : box27034_12_gram352.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram351_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram352_run box27034_12_gram352_left_eq box27034_12_gram352_right_eq box27034_12_gram353_checked box27034_12_gram360_checked

private def box27034_12_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram351_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_12_gram365_run0 : Option (Grid 12) := box27034_12_gram365_run0Rows.map Grid.ofRows
private theorem box27034_12_gram365_run0_eq : (box27034_12_gram351_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_12_gram365_run0 := by decide +kernel

private theorem box27034_12_gram365_run : box27034_12_gram351_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_12_gram365_run0 :=
  box27034_12_gram365_run0_eq

private def box27034_12_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram365_run0 0 0 4 6 (-72088758595504) false).map Grid.toRows)
private def box27034_12_gram365_left : Option (Grid 12) := box27034_12_gram365_leftRows.map Grid.ofRows
private theorem box27034_12_gram365_left_eq : splitChild? row27034Orientation.signs box27034_12_gram365_run0 0 0 4 6 (-72088758595504) false = box27034_12_gram365_left := by decide +kernel

private def box27034_12_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram365_run0 0 0 4 6 (-72088758595504) true).map Grid.toRows)
private def box27034_12_gram365_right : Option (Grid 12) := box27034_12_gram365_rightRows.map Grid.ofRows
private theorem box27034_12_gram365_right_eq : splitChild? row27034Orientation.signs box27034_12_gram365_run0 0 0 4 6 (-72088758595504) true = box27034_12_gram365_right := by decide +kernel

private def box27034_12_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram365_left.bind (run row27034Orientation.signs 1 0x6140))).map Grid.toRows)
private def box27034_12_gram366_run0 : Option (Grid 12) := box27034_12_gram366_run0Rows.map Grid.ofRows
private theorem box27034_12_gram366_run0_eq : (box27034_12_gram365_left.bind (run row27034Orientation.signs 1 0x6140)) = box27034_12_gram366_run0 := by decide +kernel

private theorem box27034_12_gram366_run : box27034_12_gram365_left.bind (run row27034Orientation.signs 1 0x6140) = box27034_12_gram366_run0 :=
  box27034_12_gram366_run0_eq

private def box27034_12_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram366_run0 0 0 0 11 (91896260770222) false).map Grid.toRows)
private def box27034_12_gram366_left : Option (Grid 12) := box27034_12_gram366_leftRows.map Grid.ofRows
private theorem box27034_12_gram366_left_eq : splitChild? row27034Orientation.signs box27034_12_gram366_run0 0 0 0 11 (91896260770222) false = box27034_12_gram366_left := by decide +kernel

private def box27034_12_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram366_run0 0 0 0 11 (91896260770222) true).map Grid.toRows)
private def box27034_12_gram366_right : Option (Grid 12) := box27034_12_gram366_rightRows.map Grid.ofRows
private theorem box27034_12_gram366_right_eq : splitChild? row27034Orientation.signs box27034_12_gram366_run0 0 0 0 11 (91896260770222) true = box27034_12_gram366_right := by decide +kernel

private def box27034_12_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram366_left.bind (run row27034Orientation.signs 6 0x42314210321021b0b260b130))).map Grid.toRows)
private def box27034_12_gram367_run0 : Option (Grid 12) := box27034_12_gram367_run0Rows.map Grid.ofRows
private theorem box27034_12_gram367_run0_eq : (box27034_12_gram366_left.bind (run row27034Orientation.signs 6 0x42314210321021b0b260b130)) = box27034_12_gram367_run0 := by decide +kernel

private theorem box27034_12_gram367_run : box27034_12_gram366_left.bind (run row27034Orientation.signs 6 0x42314210321021b0b260b130) = box27034_12_gram367_run0 :=
  box27034_12_gram367_run0_eq

private def box27034_12_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram367_run0 0 0 0 6 (185840251373117) false).map Grid.toRows)
private def box27034_12_gram367_left : Option (Grid 12) := box27034_12_gram367_leftRows.map Grid.ofRows
private theorem box27034_12_gram367_left_eq : splitChild? row27034Orientation.signs box27034_12_gram367_run0 0 0 0 6 (185840251373117) false = box27034_12_gram367_left := by decide +kernel

private def box27034_12_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram367_run0 0 0 0 6 (185840251373117) true).map Grid.toRows)
private def box27034_12_gram367_right : Option (Grid 12) := box27034_12_gram367_rightRows.map Grid.ofRows
private theorem box27034_12_gram367_right_eq : splitChild? row27034Orientation.signs box27034_12_gram367_run0 0 0 0 6 (185840251373117) true = box27034_12_gram367_right := by decide +kernel

private def box27034_12_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram367_left.bind (run row27034Orientation.signs 13 0x429692b3b963b3403240936442b0b460b4106310b260b1606140))).map Grid.toRows)
private def box27034_12_gram368_run0 : Option (Grid 12) := box27034_12_gram368_run0Rows.map Grid.ofRows
private theorem box27034_12_gram368_run0_eq : (box27034_12_gram367_left.bind (run row27034Orientation.signs 13 0x429692b3b963b3403240936442b0b460b4106310b260b1606140)) = box27034_12_gram368_run0 := by decide +kernel

private theorem box27034_12_gram368_run : box27034_12_gram367_left.bind (run row27034Orientation.signs 13 0x429692b3b963b3403240936442b0b460b4106310b260b1606140) = box27034_12_gram368_run0 :=
  box27034_12_gram368_run0_eq

def box27034_12_gram368 : Tree 12 := .close 13 0x429692b3b963b3403240936442b0b460b4106310b260b1606140
private theorem box27034_12_gram368_checked : box27034_12_gram368.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram367_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram368_run (by decide +kernel)

private def box27034_12_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram367_right.bind (run row27034Orientation.signs 5 0x631060b2b26061406120))).map Grid.toRows)
private def box27034_12_gram369_run0 : Option (Grid 12) := box27034_12_gram369_run0Rows.map Grid.ofRows
private theorem box27034_12_gram369_run0_eq : (box27034_12_gram367_right.bind (run row27034Orientation.signs 5 0x631060b2b26061406120)) = box27034_12_gram369_run0 := by decide +kernel

private theorem box27034_12_gram369_run : box27034_12_gram367_right.bind (run row27034Orientation.signs 5 0x631060b2b26061406120) = box27034_12_gram369_run0 :=
  box27034_12_gram369_run0_eq

private def box27034_12_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram369_run0 0 0 4 6 (-94839057151027) false).map Grid.toRows)
private def box27034_12_gram369_left : Option (Grid 12) := box27034_12_gram369_leftRows.map Grid.ofRows
private theorem box27034_12_gram369_left_eq : splitChild? row27034Orientation.signs box27034_12_gram369_run0 0 0 4 6 (-94839057151027) false = box27034_12_gram369_left := by decide +kernel

private def box27034_12_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram369_run0 0 0 4 6 (-94839057151027) true).map Grid.toRows)
private def box27034_12_gram369_right : Option (Grid 12) := box27034_12_gram369_rightRows.map Grid.ofRows
private theorem box27034_12_gram369_right_eq : splitChild? row27034Orientation.signs box27034_12_gram369_run0 0 0 4 6 (-94839057151027) true = box27034_12_gram369_right := by decide +kernel

private def box27034_12_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram369_left.bind (run row27034Orientation.signs 20 0x42969231423121b0b140b420321042969364923121b0b1406310321093649164b460216063406140))).map Grid.toRows)
private def box27034_12_gram370_run0 : Option (Grid 12) := box27034_12_gram370_run0Rows.map Grid.ofRows
private theorem box27034_12_gram370_run0_eq : (box27034_12_gram369_left.bind (run row27034Orientation.signs 20 0x42969231423121b0b140b420321042969364923121b0b1406310321093649164b460216063406140)) = box27034_12_gram370_run0 := by decide +kernel

private theorem box27034_12_gram370_run : box27034_12_gram369_left.bind (run row27034Orientation.signs 20 0x42969231423121b0b140b420321042969364923121b0b1406310321093649164b460216063406140) = box27034_12_gram370_run0 :=
  box27034_12_gram370_run0_eq

def box27034_12_gram370 : Tree 12 := .close 20 0x42969231423121b0b140b420321042969364923121b0b1406310321093649164b460216063406140
private theorem box27034_12_gram370_checked : box27034_12_gram370.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram369_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram370_run (by decide +kernel)

private def box27034_12_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram369_right.bind (run row27034Orientation.signs 4 0x6240429692644260))).map Grid.toRows)
private def box27034_12_gram371_run0 : Option (Grid 12) := box27034_12_gram371_run0Rows.map Grid.ofRows
private theorem box27034_12_gram371_run0_eq : (box27034_12_gram369_right.bind (run row27034Orientation.signs 4 0x6240429692644260)) = box27034_12_gram371_run0 := by decide +kernel

private theorem box27034_12_gram371_run : box27034_12_gram369_right.bind (run row27034Orientation.signs 4 0x6240429692644260) = box27034_12_gram371_run0 :=
  box27034_12_gram371_run0_eq

def box27034_12_gram371 : Tree 12 := .close 4 0x6240429692644260
private theorem box27034_12_gram371_checked : box27034_12_gram371.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram369_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram371_run (by decide +kernel)

def box27034_12_gram369 : Tree 12 := .split 5 0x631060b2b26061406120 4 6 (-94839057151027) box27034_12_gram370 box27034_12_gram371
private theorem box27034_12_gram369_checked : box27034_12_gram369.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram367_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram369_run box27034_12_gram369_left_eq box27034_12_gram369_right_eq box27034_12_gram370_checked box27034_12_gram371_checked

def box27034_12_gram367 : Tree 12 := .split 6 0x42314210321021b0b260b130 0 6 (185840251373117) box27034_12_gram368 box27034_12_gram369
private theorem box27034_12_gram367_checked : box27034_12_gram367.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram366_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram367_run box27034_12_gram367_left_eq box27034_12_gram367_right_eq box27034_12_gram368_checked box27034_12_gram369_checked

private def box27034_12_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram366_right.bind (run row27034Orientation.signs 5 0x421021b0b260b430b130))).map Grid.toRows)
private def box27034_12_gram372_run0 : Option (Grid 12) := box27034_12_gram372_run0Rows.map Grid.ofRows
private theorem box27034_12_gram372_run0_eq : (box27034_12_gram366_right.bind (run row27034Orientation.signs 5 0x421021b0b260b430b130)) = box27034_12_gram372_run0 := by decide +kernel

private theorem box27034_12_gram372_run : box27034_12_gram366_right.bind (run row27034Orientation.signs 5 0x421021b0b260b430b130) = box27034_12_gram372_run0 :=
  box27034_12_gram372_run0_eq

private def box27034_12_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram372_run0 0 0 0 6 (185840251373117) false).map Grid.toRows)
private def box27034_12_gram372_left : Option (Grid 12) := box27034_12_gram372_leftRows.map Grid.ofRows
private theorem box27034_12_gram372_left_eq : splitChild? row27034Orientation.signs box27034_12_gram372_run0 0 0 0 6 (185840251373117) false = box27034_12_gram372_left := by decide +kernel

private def box27034_12_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram372_run0 0 0 0 6 (185840251373117) true).map Grid.toRows)
private def box27034_12_gram372_right : Option (Grid 12) := box27034_12_gram372_rightRows.map Grid.ofRows
private theorem box27034_12_gram372_right_eq : splitChild? row27034Orientation.signs box27034_12_gram372_run0 0 0 0 6 (185840251373117) true = box27034_12_gram372_right := by decide +kernel

private def box27034_12_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram372_left.bind (run row27034Orientation.signs 17 0x6420429692b3b96342b0b4606340b410b31063103210936421b0b260b16061406310))).map Grid.toRows)
private def box27034_12_gram373_run0 : Option (Grid 12) := box27034_12_gram373_run0Rows.map Grid.ofRows
private theorem box27034_12_gram373_run0_eq : (box27034_12_gram372_left.bind (run row27034Orientation.signs 17 0x6420429692b3b96342b0b4606340b410b31063103210936421b0b260b16061406310)) = box27034_12_gram373_run0 := by decide +kernel

private theorem box27034_12_gram373_run : box27034_12_gram372_left.bind (run row27034Orientation.signs 17 0x6420429692b3b96342b0b4606340b410b31063103210936421b0b260b16061406310) = box27034_12_gram373_run0 :=
  box27034_12_gram373_run0_eq

def box27034_12_gram373 : Tree 12 := .close 17 0x6420429692b3b96342b0b4606340b410b31063103210936421b0b260b16061406310
private theorem box27034_12_gram373_checked : box27034_12_gram373.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram372_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram373_run (by decide +kernel)

private def box27034_12_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram372_right.bind (run row27034Orientation.signs 10 0x4231b410b310321021b0b1206310b26061406120))).map Grid.toRows)
private def box27034_12_gram374_run0 : Option (Grid 12) := box27034_12_gram374_run0Rows.map Grid.ofRows
private theorem box27034_12_gram374_run0_eq : (box27034_12_gram372_right.bind (run row27034Orientation.signs 10 0x4231b410b310321021b0b1206310b26061406120)) = box27034_12_gram374_run0 := by decide +kernel

private theorem box27034_12_gram374_run : box27034_12_gram372_right.bind (run row27034Orientation.signs 10 0x4231b410b310321021b0b1206310b26061406120) = box27034_12_gram374_run0 :=
  box27034_12_gram374_run0_eq

private def box27034_12_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram374_run0 0 0 4 6 (-94839057151027) false).map Grid.toRows)
private def box27034_12_gram374_left : Option (Grid 12) := box27034_12_gram374_leftRows.map Grid.ofRows
private theorem box27034_12_gram374_left_eq : splitChild? row27034Orientation.signs box27034_12_gram374_run0 0 0 4 6 (-94839057151027) false = box27034_12_gram374_left := by decide +kernel

private def box27034_12_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram374_run0 0 0 4 6 (-94839057151027) true).map Grid.toRows)
private def box27034_12_gram374_right : Option (Grid 12) := box27034_12_gram374_rightRows.map Grid.ofRows
private theorem box27034_12_gram374_right_eq : splitChild? row27034Orientation.signs box27034_12_gram374_run0 0 0 4 6 (-94839057151027) true = box27034_12_gram374_right := by decide +kernel

private def box27034_12_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram374_left.bind (run row27034Orientation.signs 7 0x43213240429692b3b96493646340))).map Grid.toRows)
private def box27034_12_gram375_run0 : Option (Grid 12) := box27034_12_gram375_run0Rows.map Grid.ofRows
private theorem box27034_12_gram375_run0_eq : (box27034_12_gram374_left.bind (run row27034Orientation.signs 7 0x43213240429692b3b96493646340)) = box27034_12_gram375_run0 := by decide +kernel

private theorem box27034_12_gram375_run : box27034_12_gram374_left.bind (run row27034Orientation.signs 7 0x43213240429692b3b96493646340) = box27034_12_gram375_run0 :=
  box27034_12_gram375_run0_eq

def box27034_12_gram375 : Tree 12 := .close 7 0x43213240429692b3b96493646340
private theorem box27034_12_gram375_checked : box27034_12_gram375.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram374_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram375_run (by decide +kernel)

private def box27034_12_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram374_right.bind (run row27034Orientation.signs 4 0x6240429692644260))).map Grid.toRows)
private def box27034_12_gram376_run0 : Option (Grid 12) := box27034_12_gram376_run0Rows.map Grid.ofRows
private theorem box27034_12_gram376_run0_eq : (box27034_12_gram374_right.bind (run row27034Orientation.signs 4 0x6240429692644260)) = box27034_12_gram376_run0 := by decide +kernel

private theorem box27034_12_gram376_run : box27034_12_gram374_right.bind (run row27034Orientation.signs 4 0x6240429692644260) = box27034_12_gram376_run0 :=
  box27034_12_gram376_run0_eq

def box27034_12_gram376 : Tree 12 := .close 4 0x6240429692644260
private theorem box27034_12_gram376_checked : box27034_12_gram376.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram374_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram376_run (by decide +kernel)

def box27034_12_gram374 : Tree 12 := .split 10 0x4231b410b310321021b0b1206310b26061406120 4 6 (-94839057151027) box27034_12_gram375 box27034_12_gram376
private theorem box27034_12_gram374_checked : box27034_12_gram374.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram372_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram374_run box27034_12_gram374_left_eq box27034_12_gram374_right_eq box27034_12_gram375_checked box27034_12_gram376_checked

def box27034_12_gram372 : Tree 12 := .split 5 0x421021b0b260b430b130 0 6 (185840251373117) box27034_12_gram373 box27034_12_gram374
private theorem box27034_12_gram372_checked : box27034_12_gram372.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram366_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram372_run box27034_12_gram372_left_eq box27034_12_gram372_right_eq box27034_12_gram373_checked box27034_12_gram374_checked

def box27034_12_gram366 : Tree 12 := .split 1 0x6140 0 11 (91896260770222) box27034_12_gram367 box27034_12_gram372
private theorem box27034_12_gram366_checked : box27034_12_gram366.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram365_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram366_run box27034_12_gram366_left_eq box27034_12_gram366_right_eq box27034_12_gram367_checked box27034_12_gram372_checked

private theorem box27034_12_gram377_run : box27034_12_gram365_right.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram365_right :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram365_right

private def box27034_12_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram365_right 0 0 0 11 (91896260770222) false).map Grid.toRows)
private def box27034_12_gram377_left : Option (Grid 12) := box27034_12_gram377_leftRows.map Grid.ofRows
private theorem box27034_12_gram377_left_eq : splitChild? row27034Orientation.signs box27034_12_gram365_right 0 0 0 11 (91896260770222) false = box27034_12_gram377_left := by decide +kernel

private def box27034_12_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram365_right 0 0 0 11 (91896260770222) true).map Grid.toRows)
private def box27034_12_gram377_right : Option (Grid 12) := box27034_12_gram377_rightRows.map Grid.ofRows
private theorem box27034_12_gram377_right_eq : splitChild? row27034Orientation.signs box27034_12_gram365_right 0 0 0 11 (91896260770222) true = box27034_12_gram377_right := by decide +kernel

private def box27034_12_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram377_left.bind (run row27034Orientation.signs 2 0xb430b310))).map Grid.toRows)
private def box27034_12_gram378_run0 : Option (Grid 12) := box27034_12_gram378_run0Rows.map Grid.ofRows
private theorem box27034_12_gram378_run0_eq : (box27034_12_gram377_left.bind (run row27034Orientation.signs 2 0xb430b310)) = box27034_12_gram378_run0 := by decide +kernel

private theorem box27034_12_gram378_run : box27034_12_gram377_left.bind (run row27034Orientation.signs 2 0xb430b310) = box27034_12_gram378_run0 :=
  box27034_12_gram378_run0_eq

private def box27034_12_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram378_run0 0 0 0 6 (185840251373117) false).map Grid.toRows)
private def box27034_12_gram378_left : Option (Grid 12) := box27034_12_gram378_leftRows.map Grid.ofRows
private theorem box27034_12_gram378_left_eq : splitChild? row27034Orientation.signs box27034_12_gram378_run0 0 0 0 6 (185840251373117) false = box27034_12_gram378_left := by decide +kernel

private def box27034_12_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram378_run0 0 0 0 6 (185840251373117) true).map Grid.toRows)
private def box27034_12_gram378_right : Option (Grid 12) := box27034_12_gram378_rightRows.map Grid.ofRows
private theorem box27034_12_gram378_right_eq : splitChild? row27034Orientation.signs box27034_12_gram378_run0 0 0 0 6 (185840251373117) true = box27034_12_gram378_right := by decide +kernel

private def box27034_12_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram378_left.bind (run row27034Orientation.signs 9 0x4296926464b042b0b460b463b26063406310))).map Grid.toRows)
private def box27034_12_gram379_run0 : Option (Grid 12) := box27034_12_gram379_run0Rows.map Grid.ofRows
private theorem box27034_12_gram379_run0_eq : (box27034_12_gram378_left.bind (run row27034Orientation.signs 9 0x4296926464b042b0b460b463b26063406310)) = box27034_12_gram379_run0 := by decide +kernel

private theorem box27034_12_gram379_run : box27034_12_gram378_left.bind (run row27034Orientation.signs 9 0x4296926464b042b0b460b463b26063406310) = box27034_12_gram379_run0 :=
  box27034_12_gram379_run0_eq

def box27034_12_gram379 : Tree 12 := .close 9 0x4296926464b042b0b460b463b26063406310
private theorem box27034_12_gram379_checked : box27034_12_gram379.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram378_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram379_run (by decide +kernel)

private def box27034_12_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram378_right.bind (run row27034Orientation.signs 7 0x42b0b460b260b410b16061406120))).map Grid.toRows)
private def box27034_12_gram380_run0 : Option (Grid 12) := box27034_12_gram380_run0Rows.map Grid.ofRows
private theorem box27034_12_gram380_run0_eq : (box27034_12_gram378_right.bind (run row27034Orientation.signs 7 0x42b0b460b260b410b16061406120)) = box27034_12_gram380_run0 := by decide +kernel

private theorem box27034_12_gram380_run : box27034_12_gram378_right.bind (run row27034Orientation.signs 7 0x42b0b460b260b410b16061406120) = box27034_12_gram380_run0 :=
  box27034_12_gram380_run0_eq

private def box27034_12_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram380_run0 0 0 4 6 (-49338460039981) false).map Grid.toRows)
private def box27034_12_gram380_left : Option (Grid 12) := box27034_12_gram380_leftRows.map Grid.ofRows
private theorem box27034_12_gram380_left_eq : splitChild? row27034Orientation.signs box27034_12_gram380_run0 0 0 4 6 (-49338460039981) false = box27034_12_gram380_left := by decide +kernel

private def box27034_12_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram380_run0 0 0 4 6 (-49338460039981) true).map Grid.toRows)
private def box27034_12_gram380_right : Option (Grid 12) := box27034_12_gram380_rightRows.map Grid.ofRows
private theorem box27034_12_gram380_right_eq : splitChild? row27034Orientation.signs box27034_12_gram380_run0 0 0 4 6 (-49338460039981) true = box27034_12_gram380_right := by decide +kernel

private def box27034_12_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram380_left.bind (run row27034Orientation.signs 2 0x42969264))).map Grid.toRows)
private def box27034_12_gram381_run0 : Option (Grid 12) := box27034_12_gram381_run0Rows.map Grid.ofRows
private theorem box27034_12_gram381_run0_eq : (box27034_12_gram380_left.bind (run row27034Orientation.signs 2 0x42969264)) = box27034_12_gram381_run0 := by decide +kernel

private theorem box27034_12_gram381_run : box27034_12_gram380_left.bind (run row27034Orientation.signs 2 0x42969264) = box27034_12_gram381_run0 :=
  box27034_12_gram381_run0_eq

def box27034_12_gram381 : Tree 12 := .close 2 0x42969264
private theorem box27034_12_gram381_checked : box27034_12_gram381.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram380_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram381_run (by decide +kernel)

private def box27034_12_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram380_right.bind (run row27034Orientation.signs 2 0x64204296))).map Grid.toRows)
private def box27034_12_gram382_run0 : Option (Grid 12) := box27034_12_gram382_run0Rows.map Grid.ofRows
private theorem box27034_12_gram382_run0_eq : (box27034_12_gram380_right.bind (run row27034Orientation.signs 2 0x64204296)) = box27034_12_gram382_run0 := by decide +kernel

private theorem box27034_12_gram382_run : box27034_12_gram380_right.bind (run row27034Orientation.signs 2 0x64204296) = box27034_12_gram382_run0 :=
  box27034_12_gram382_run0_eq

def box27034_12_gram382 : Tree 12 := .close 2 0x64204296
private theorem box27034_12_gram382_checked : box27034_12_gram382.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram380_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram382_run (by decide +kernel)

def box27034_12_gram380 : Tree 12 := .split 7 0x42b0b460b260b410b16061406120 4 6 (-49338460039981) box27034_12_gram381 box27034_12_gram382
private theorem box27034_12_gram380_checked : box27034_12_gram380.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram378_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram380_run box27034_12_gram380_left_eq box27034_12_gram380_right_eq box27034_12_gram381_checked box27034_12_gram382_checked

def box27034_12_gram378 : Tree 12 := .split 2 0xb430b310 0 6 (185840251373117) box27034_12_gram379 box27034_12_gram380
private theorem box27034_12_gram378_checked : box27034_12_gram378.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram377_left = true :=
  Tree.checkToFrom_split_eq box27034_12_gram378_run box27034_12_gram378_left_eq box27034_12_gram378_right_eq box27034_12_gram379_checked box27034_12_gram380_checked

private def box27034_12_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram377_right.bind (run row27034Orientation.signs 5 0x4231421021b0b260b430))).map Grid.toRows)
private def box27034_12_gram383_run0 : Option (Grid 12) := box27034_12_gram383_run0Rows.map Grid.ofRows
private theorem box27034_12_gram383_run0_eq : (box27034_12_gram377_right.bind (run row27034Orientation.signs 5 0x4231421021b0b260b430)) = box27034_12_gram383_run0 := by decide +kernel

private theorem box27034_12_gram383_run : box27034_12_gram377_right.bind (run row27034Orientation.signs 5 0x4231421021b0b260b430) = box27034_12_gram383_run0 :=
  box27034_12_gram383_run0_eq

private def box27034_12_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram383_run0 0 0 0 6 (185840251373117) false).map Grid.toRows)
private def box27034_12_gram383_left : Option (Grid 12) := box27034_12_gram383_leftRows.map Grid.ofRows
private theorem box27034_12_gram383_left_eq : splitChild? row27034Orientation.signs box27034_12_gram383_run0 0 0 0 6 (185840251373117) false = box27034_12_gram383_left := by decide +kernel

private def box27034_12_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram383_run0 0 0 0 6 (185840251373117) true).map Grid.toRows)
private def box27034_12_gram383_right : Option (Grid 12) := box27034_12_gram383_rightRows.map Grid.ofRows
private theorem box27034_12_gram383_right_eq : splitChild? row27034Orientation.signs box27034_12_gram383_run0 0 0 0 6 (185840251373117) true = box27034_12_gram383_right := by decide +kernel

private def box27034_12_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram383_left.bind (run row27034Orientation.signs 5 0x604242b0b460b2604260))).map Grid.toRows)
private def box27034_12_gram384_run0 : Option (Grid 12) := box27034_12_gram384_run0Rows.map Grid.ofRows
private theorem box27034_12_gram384_run0_eq : (box27034_12_gram383_left.bind (run row27034Orientation.signs 5 0x604242b0b460b2604260)) = box27034_12_gram384_run0 := by decide +kernel

private theorem box27034_12_gram384_run : box27034_12_gram383_left.bind (run row27034Orientation.signs 5 0x604242b0b460b2604260) = box27034_12_gram384_run0 :=
  box27034_12_gram384_run0_eq

def box27034_12_gram384 : Tree 12 := .close 5 0x604242b0b460b2604260
private theorem box27034_12_gram384_checked : box27034_12_gram384.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram383_left = true :=
  Tree.checkToFrom_close_eq box27034_12_gram384_run (by decide +kernel)

private def box27034_12_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram383_right.bind (run row27034Orientation.signs 9 0x4296926464b042b0b460b410b16061406120))).map Grid.toRows)
private def box27034_12_gram385_run0 : Option (Grid 12) := box27034_12_gram385_run0Rows.map Grid.ofRows
private theorem box27034_12_gram385_run0_eq : (box27034_12_gram383_right.bind (run row27034Orientation.signs 9 0x4296926464b042b0b460b410b16061406120)) = box27034_12_gram385_run0 := by decide +kernel

private theorem box27034_12_gram385_run : box27034_12_gram383_right.bind (run row27034Orientation.signs 9 0x4296926464b042b0b460b410b16061406120) = box27034_12_gram385_run0 :=
  box27034_12_gram385_run0_eq

def box27034_12_gram385 : Tree 12 := .close 9 0x4296926464b042b0b460b410b16061406120
private theorem box27034_12_gram385_checked : box27034_12_gram385.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram383_right = true :=
  Tree.checkToFrom_close_eq box27034_12_gram385_run (by decide +kernel)

def box27034_12_gram383 : Tree 12 := .split 5 0x4231421021b0b260b430 0 6 (185840251373117) box27034_12_gram384 box27034_12_gram385
private theorem box27034_12_gram383_checked : box27034_12_gram383.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram377_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram383_run box27034_12_gram383_left_eq box27034_12_gram383_right_eq box27034_12_gram384_checked box27034_12_gram385_checked

def box27034_12_gram377 : Tree 12 := .split 0 0x0 0 11 (91896260770222) box27034_12_gram378 box27034_12_gram383
private theorem box27034_12_gram377_checked : box27034_12_gram377.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram365_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram377_run box27034_12_gram377_left_eq box27034_12_gram377_right_eq box27034_12_gram378_checked box27034_12_gram383_checked

def box27034_12_gram365 : Tree 12 := .split 1 0x6120 4 6 (-72088758595504) box27034_12_gram366 box27034_12_gram377
private theorem box27034_12_gram365_checked : box27034_12_gram365.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram351_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram365_run box27034_12_gram365_left_eq box27034_12_gram365_right_eq box27034_12_gram366_checked box27034_12_gram377_checked

def box27034_12_gram351 : Tree 12 := .split 0 0x0 0 6 (163089952817594) box27034_12_gram352 box27034_12_gram365
private theorem box27034_12_gram351_checked : box27034_12_gram351.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram319_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram351_run box27034_12_gram351_left_eq box27034_12_gram351_right_eq box27034_12_gram352_checked box27034_12_gram365_checked

def box27034_12_gram319 : Tree 12 := .split 0 0x0 0 11 (68557402938539) box27034_12_gram320 box27034_12_gram351
theorem box27034_12_gram319_checked : box27034_12_gram319.checkToFrom row27034Orientation.signs (fun _ => false) box27034_12_gram237_right = true :=
  Tree.checkToFrom_split_eq box27034_12_gram319_run box27034_12_gram319_left_eq box27034_12_gram319_right_eq box27034_12_gram320_checked box27034_12_gram351_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
