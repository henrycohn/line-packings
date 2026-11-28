module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box14.Bounds

/-! # Gram checks for row 27034 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27034_14_gram325_run : box27034_14_gram247_right.bind (run row27034Orientation.signs 0 0x0) = box27034_14_gram247_right :=
  run_from_zero row27034Orientation.signs 0 box27034_14_gram247_right

private def box27034_14_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram247_right 0 0 0 11 (69947537724178) false).map Grid.toRows)
private def box27034_14_gram325_left : Option (Grid 12) := box27034_14_gram325_leftRows.map Grid.ofRows
private theorem box27034_14_gram325_left_eq : splitChild? row27034Orientation.signs box27034_14_gram247_right 0 0 0 11 (69947537724178) false = box27034_14_gram325_left := by decide +kernel

private def box27034_14_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram247_right 0 0 0 11 (69947537724178) true).map Grid.toRows)
private def box27034_14_gram325_right : Option (Grid 12) := box27034_14_gram325_rightRows.map Grid.ofRows
private theorem box27034_14_gram325_right_eq : splitChild? row27034Orientation.signs box27034_14_gram247_right 0 0 0 11 (69947537724178) true = box27034_14_gram325_right := by decide +kernel

private theorem box27034_14_gram326_run : box27034_14_gram325_left.bind (run row27034Orientation.signs 0 0x0) = box27034_14_gram325_left :=
  run_from_zero row27034Orientation.signs 0 box27034_14_gram325_left

private def box27034_14_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram325_left 0 0 0 6 (164191656871557) false).map Grid.toRows)
private def box27034_14_gram326_left : Option (Grid 12) := box27034_14_gram326_leftRows.map Grid.ofRows
private theorem box27034_14_gram326_left_eq : splitChild? row27034Orientation.signs box27034_14_gram325_left 0 0 0 6 (164191656871557) false = box27034_14_gram326_left := by decide +kernel

private def box27034_14_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram325_left 0 0 0 6 (164191656871557) true).map Grid.toRows)
private def box27034_14_gram326_right : Option (Grid 12) := box27034_14_gram326_rightRows.map Grid.ofRows
private theorem box27034_14_gram326_right_eq : splitChild? row27034Orientation.signs box27034_14_gram325_left 0 0 0 6 (164191656871557) true = box27034_14_gram326_right := by decide +kernel

private theorem box27034_14_gram327_run : box27034_14_gram326_left.bind (run row27034Orientation.signs 0 0x0) = box27034_14_gram326_left :=
  run_from_zero row27034Orientation.signs 0 box27034_14_gram326_left

private def box27034_14_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram326_left 0 0 4 6 (-73916127129659) false).map Grid.toRows)
private def box27034_14_gram327_left : Option (Grid 12) := box27034_14_gram327_leftRows.map Grid.ofRows
private theorem box27034_14_gram327_left_eq : splitChild? row27034Orientation.signs box27034_14_gram326_left 0 0 4 6 (-73916127129659) false = box27034_14_gram327_left := by decide +kernel

private def box27034_14_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram326_left 0 0 4 6 (-73916127129659) true).map Grid.toRows)
private def box27034_14_gram327_right : Option (Grid 12) := box27034_14_gram327_rightRows.map Grid.ofRows
private theorem box27034_14_gram327_right_eq : splitChild? row27034Orientation.signs box27034_14_gram326_left 0 0 4 6 (-73916127129659) true = box27034_14_gram327_right := by decide +kernel

private def box27034_14_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram327_left.bind (run row27034Orientation.signs 1 0x6140))).map Grid.toRows)
private def box27034_14_gram328_run0 : Option (Grid 12) := box27034_14_gram328_run0Rows.map Grid.ofRows
private theorem box27034_14_gram328_run0_eq : (box27034_14_gram327_left.bind (run row27034Orientation.signs 1 0x6140)) = box27034_14_gram328_run0 := by decide +kernel

private theorem box27034_14_gram328_run : box27034_14_gram327_left.bind (run row27034Orientation.signs 1 0x6140) = box27034_14_gram328_run0 :=
  box27034_14_gram328_run0_eq

private def box27034_14_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram328_run0 0 0 0 11 (46717223721123) false).map Grid.toRows)
private def box27034_14_gram328_left : Option (Grid 12) := box27034_14_gram328_leftRows.map Grid.ofRows
private theorem box27034_14_gram328_left_eq : splitChild? row27034Orientation.signs box27034_14_gram328_run0 0 0 0 11 (46717223721123) false = box27034_14_gram328_left := by decide +kernel

private def box27034_14_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram328_run0 0 0 0 11 (46717223721123) true).map Grid.toRows)
private def box27034_14_gram328_right : Option (Grid 12) := box27034_14_gram328_rightRows.map Grid.ofRows
private theorem box27034_14_gram328_right_eq : splitChild? row27034Orientation.signs box27034_14_gram328_run0 0 0 0 11 (46717223721123) true = box27034_14_gram328_right := by decide +kernel

private def box27034_14_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram328_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_14_gram329_run0 : Option (Grid 12) := box27034_14_gram329_run0Rows.map Grid.ofRows
private theorem box27034_14_gram329_run0_eq : (box27034_14_gram328_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_14_gram329_run0 := by decide +kernel

private theorem box27034_14_gram329_run : box27034_14_gram328_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_14_gram329_run0 :=
  box27034_14_gram329_run0_eq

private def box27034_14_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram329_run0 0 0 0 6 (141622774436082) false).map Grid.toRows)
private def box27034_14_gram329_left : Option (Grid 12) := box27034_14_gram329_leftRows.map Grid.ofRows
private theorem box27034_14_gram329_left_eq : splitChild? row27034Orientation.signs box27034_14_gram329_run0 0 0 0 6 (141622774436082) false = box27034_14_gram329_left := by decide +kernel

private def box27034_14_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram329_run0 0 0 0 6 (141622774436082) true).map Grid.toRows)
private def box27034_14_gram329_right : Option (Grid 12) := box27034_14_gram329_rightRows.map Grid.ofRows
private theorem box27034_14_gram329_right_eq : splitChild? row27034Orientation.signs box27034_14_gram329_run0 0 0 0 6 (141622774436082) true = box27034_14_gram329_right := by decide +kernel

private def box27034_14_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram329_left.bind (run row27034Orientation.signs 11 0x429692b3b96332b0b340936442b0b460b26063406310))).map Grid.toRows)
private def box27034_14_gram330_run0 : Option (Grid 12) := box27034_14_gram330_run0Rows.map Grid.ofRows
private theorem box27034_14_gram330_run0_eq : (box27034_14_gram329_left.bind (run row27034Orientation.signs 11 0x429692b3b96332b0b340936442b0b460b26063406310)) = box27034_14_gram330_run0 := by decide +kernel

private theorem box27034_14_gram330_run : box27034_14_gram329_left.bind (run row27034Orientation.signs 11 0x429692b3b96332b0b340936442b0b460b26063406310) = box27034_14_gram330_run0 :=
  box27034_14_gram330_run0_eq

def box27034_14_gram330 : Tree 12 := .close 11 0x429692b3b96332b0b340936442b0b460b26063406310
private theorem box27034_14_gram330_checked : box27034_14_gram330.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram329_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram330_run (by decide +kernel)

private def box27034_14_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram329_right.bind (run row27034Orientation.signs 9 0x62406420429692644296926442b0b460b260))).map Grid.toRows)
private def box27034_14_gram331_run0 : Option (Grid 12) := box27034_14_gram331_run0Rows.map Grid.ofRows
private theorem box27034_14_gram331_run0_eq : (box27034_14_gram329_right.bind (run row27034Orientation.signs 9 0x62406420429692644296926442b0b460b260)) = box27034_14_gram331_run0 := by decide +kernel

private theorem box27034_14_gram331_run : box27034_14_gram329_right.bind (run row27034Orientation.signs 9 0x62406420429692644296926442b0b460b260) = box27034_14_gram331_run0 :=
  box27034_14_gram331_run0_eq

def box27034_14_gram331 : Tree 12 := .close 9 0x62406420429692644296926442b0b460b260
private theorem box27034_14_gram331_checked : box27034_14_gram331.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram329_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram331_run (by decide +kernel)

def box27034_14_gram329 : Tree 12 := .split 1 0xb410 0 6 (141622774436082) box27034_14_gram330 box27034_14_gram331
private theorem box27034_14_gram329_checked : box27034_14_gram329.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram328_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram329_run box27034_14_gram329_left_eq box27034_14_gram329_right_eq box27034_14_gram330_checked box27034_14_gram331_checked

private def box27034_14_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram328_right.bind (run row27034Orientation.signs 2 0xb430b410))).map Grid.toRows)
private def box27034_14_gram332_run0 : Option (Grid 12) := box27034_14_gram332_run0Rows.map Grid.ofRows
private theorem box27034_14_gram332_run0_eq : (box27034_14_gram328_right.bind (run row27034Orientation.signs 2 0xb430b410)) = box27034_14_gram332_run0 := by decide +kernel

private theorem box27034_14_gram332_run : box27034_14_gram328_right.bind (run row27034Orientation.signs 2 0xb430b410) = box27034_14_gram332_run0 :=
  box27034_14_gram332_run0_eq

private def box27034_14_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram332_run0 0 0 0 6 (141622774436082) false).map Grid.toRows)
private def box27034_14_gram332_left : Option (Grid 12) := box27034_14_gram332_leftRows.map Grid.ofRows
private theorem box27034_14_gram332_left_eq : splitChild? row27034Orientation.signs box27034_14_gram332_run0 0 0 0 6 (141622774436082) false = box27034_14_gram332_left := by decide +kernel

private def box27034_14_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram332_run0 0 0 0 6 (141622774436082) true).map Grid.toRows)
private def box27034_14_gram332_right : Option (Grid 12) := box27034_14_gram332_rightRows.map Grid.ofRows
private theorem box27034_14_gram332_right_eq : splitChild? row27034Orientation.signs box27034_14_gram332_run0 0 0 0 6 (141622774436082) true = box27034_14_gram332_right := by decide +kernel

private def box27034_14_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram332_left.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260))).map Grid.toRows)
private def box27034_14_gram333_run0 : Option (Grid 12) := box27034_14_gram333_run0Rows.map Grid.ofRows
private theorem box27034_14_gram333_run0_eq : (box27034_14_gram332_left.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260)) = box27034_14_gram333_run0 := by decide +kernel

private theorem box27034_14_gram333_run : box27034_14_gram332_left.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260) = box27034_14_gram333_run0 :=
  box27034_14_gram333_run0_eq

def box27034_14_gram333 : Tree 12 := .close 6 0x64204296926442b0b460b260
private theorem box27034_14_gram333_checked : box27034_14_gram333.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram332_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram333_run (by decide +kernel)

private def box27034_14_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram332_right.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260))).map Grid.toRows)
private def box27034_14_gram334_run0 : Option (Grid 12) := box27034_14_gram334_run0Rows.map Grid.ofRows
private theorem box27034_14_gram334_run0_eq : (box27034_14_gram332_right.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260)) = box27034_14_gram334_run0 := by decide +kernel

private theorem box27034_14_gram334_run : box27034_14_gram332_right.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260) = box27034_14_gram334_run0 :=
  box27034_14_gram334_run0_eq

def box27034_14_gram334 : Tree 12 := .close 6 0x64204296926442b0b460b260
private theorem box27034_14_gram334_checked : box27034_14_gram334.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram332_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram334_run (by decide +kernel)

def box27034_14_gram332 : Tree 12 := .split 2 0xb430b410 0 6 (141622774436082) box27034_14_gram333 box27034_14_gram334
private theorem box27034_14_gram332_checked : box27034_14_gram332.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram328_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram332_run box27034_14_gram332_left_eq box27034_14_gram332_right_eq box27034_14_gram333_checked box27034_14_gram334_checked

def box27034_14_gram328 : Tree 12 := .split 1 0x6140 0 11 (46717223721123) box27034_14_gram329 box27034_14_gram332
private theorem box27034_14_gram328_checked : box27034_14_gram328.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram327_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram328_run box27034_14_gram328_left_eq box27034_14_gram328_right_eq box27034_14_gram329_checked box27034_14_gram332_checked

private def box27034_14_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram327_right.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_14_gram335_run0 : Option (Grid 12) := box27034_14_gram335_run0Rows.map Grid.ofRows
private theorem box27034_14_gram335_run0_eq : (box27034_14_gram327_right.bind (run row27034Orientation.signs 1 0x4296)) = box27034_14_gram335_run0 := by decide +kernel

private theorem box27034_14_gram335_run : box27034_14_gram327_right.bind (run row27034Orientation.signs 1 0x4296) = box27034_14_gram335_run0 :=
  box27034_14_gram335_run0_eq

private def box27034_14_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram335_run0 0 0 0 11 (46717223721123) false).map Grid.toRows)
private def box27034_14_gram335_left : Option (Grid 12) := box27034_14_gram335_leftRows.map Grid.ofRows
private theorem box27034_14_gram335_left_eq : splitChild? row27034Orientation.signs box27034_14_gram335_run0 0 0 0 11 (46717223721123) false = box27034_14_gram335_left := by decide +kernel

private def box27034_14_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram335_run0 0 0 0 11 (46717223721123) true).map Grid.toRows)
private def box27034_14_gram335_right : Option (Grid 12) := box27034_14_gram335_rightRows.map Grid.ofRows
private theorem box27034_14_gram335_right_eq : splitChild? row27034Orientation.signs box27034_14_gram335_run0 0 0 0 11 (46717223721123) true = box27034_14_gram335_right := by decide +kernel

private def box27034_14_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram335_left.bind (run row27034Orientation.signs 3 0xb430b130b410))).map Grid.toRows)
private def box27034_14_gram336_run0 : Option (Grid 12) := box27034_14_gram336_run0Rows.map Grid.ofRows
private theorem box27034_14_gram336_run0_eq : (box27034_14_gram335_left.bind (run row27034Orientation.signs 3 0xb430b130b410)) = box27034_14_gram336_run0 := by decide +kernel

private theorem box27034_14_gram336_run : box27034_14_gram335_left.bind (run row27034Orientation.signs 3 0xb430b130b410) = box27034_14_gram336_run0 :=
  box27034_14_gram336_run0_eq

private def box27034_14_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram336_run0 0 0 0 6 (141622774436082) false).map Grid.toRows)
private def box27034_14_gram336_left : Option (Grid 12) := box27034_14_gram336_leftRows.map Grid.ofRows
private theorem box27034_14_gram336_left_eq : splitChild? row27034Orientation.signs box27034_14_gram336_run0 0 0 0 6 (141622774436082) false = box27034_14_gram336_left := by decide +kernel

private def box27034_14_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram336_run0 0 0 0 6 (141622774436082) true).map Grid.toRows)
private def box27034_14_gram336_right : Option (Grid 12) := box27034_14_gram336_rightRows.map Grid.ofRows
private theorem box27034_14_gram336_right_eq : splitChild? row27034Orientation.signs box27034_14_gram336_run0 0 0 0 6 (141622774436082) true = box27034_14_gram336_right := by decide +kernel

private def box27034_14_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram336_left.bind (run row27034Orientation.signs 21 0x906490549062954164b054b092b0b45050b39143906250b1b340b14090b6b9649364b460b26063406310))).map Grid.toRows)
private def box27034_14_gram337_run0 : Option (Grid 12) := box27034_14_gram337_run0Rows.map Grid.ofRows
private theorem box27034_14_gram337_run0_eq : (box27034_14_gram336_left.bind (run row27034Orientation.signs 21 0x906490549062954164b054b092b0b45050b39143906250b1b340b14090b6b9649364b460b26063406310)) = box27034_14_gram337_run0 := by decide +kernel

private theorem box27034_14_gram337_run : box27034_14_gram336_left.bind (run row27034Orientation.signs 21 0x906490549062954164b054b092b0b45050b39143906250b1b340b14090b6b9649364b460b26063406310) = box27034_14_gram337_run0 :=
  box27034_14_gram337_run0_eq

def box27034_14_gram337 : Tree 12 := .close 21 0x906490549062954164b054b092b0b45050b39143906250b1b340b14090b6b9649364b460b26063406310
private theorem box27034_14_gram337_checked : box27034_14_gram337.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram336_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram337_run (by decide +kernel)

private def box27034_14_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram336_right.bind (run row27034Orientation.signs 21 0x31949350954095415341504195b054b0b450b940b451504154b0906250b1b1409264906442b0b460b260))).map Grid.toRows)
private def box27034_14_gram338_run0 : Option (Grid 12) := box27034_14_gram338_run0Rows.map Grid.ofRows
private theorem box27034_14_gram338_run0_eq : (box27034_14_gram336_right.bind (run row27034Orientation.signs 21 0x31949350954095415341504195b054b0b450b940b451504154b0906250b1b1409264906442b0b460b260)) = box27034_14_gram338_run0 := by decide +kernel

private theorem box27034_14_gram338_run : box27034_14_gram336_right.bind (run row27034Orientation.signs 21 0x31949350954095415341504195b054b0b450b940b451504154b0906250b1b1409264906442b0b460b260) = box27034_14_gram338_run0 :=
  box27034_14_gram338_run0_eq

def box27034_14_gram338 : Tree 12 := .close 21 0x31949350954095415341504195b054b0b450b940b451504154b0906250b1b1409264906442b0b460b260
private theorem box27034_14_gram338_checked : box27034_14_gram338.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram336_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram338_run (by decide +kernel)

def box27034_14_gram336 : Tree 12 := .split 3 0xb430b130b410 0 6 (141622774436082) box27034_14_gram337 box27034_14_gram338
private theorem box27034_14_gram336_checked : box27034_14_gram336.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram335_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram336_run box27034_14_gram336_left_eq box27034_14_gram336_right_eq box27034_14_gram337_checked box27034_14_gram338_checked

private def box27034_14_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram335_right.bind (run row27034Orientation.signs 7 0x421021b0b260b430b130b410b310))).map Grid.toRows)
private def box27034_14_gram339_run0 : Option (Grid 12) := box27034_14_gram339_run0Rows.map Grid.ofRows
private theorem box27034_14_gram339_run0_eq : (box27034_14_gram335_right.bind (run row27034Orientation.signs 7 0x421021b0b260b430b130b410b310)) = box27034_14_gram339_run0 := by decide +kernel

private theorem box27034_14_gram339_run : box27034_14_gram335_right.bind (run row27034Orientation.signs 7 0x421021b0b260b430b130b410b310) = box27034_14_gram339_run0 :=
  box27034_14_gram339_run0_eq

private def box27034_14_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram339_run0 0 0 0 6 (141622774436082) false).map Grid.toRows)
private def box27034_14_gram339_left : Option (Grid 12) := box27034_14_gram339_leftRows.map Grid.ofRows
private theorem box27034_14_gram339_left_eq : splitChild? row27034Orientation.signs box27034_14_gram339_run0 0 0 0 6 (141622774436082) false = box27034_14_gram339_left := by decide +kernel

private def box27034_14_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram339_run0 0 0 0 6 (141622774436082) true).map Grid.toRows)
private def box27034_14_gram339_right : Option (Grid 12) := box27034_14_gram339_rightRows.map Grid.ofRows
private theorem box27034_14_gram339_right_eq : splitChild? row27034Orientation.signs box27034_14_gram339_run0 0 0 0 6 (141622774436082) true = box27034_14_gram339_right := by decide +kernel

private def box27034_14_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram339_left.bind (run row27034Orientation.signs 5 0x4296926464b042b0b460))).map Grid.toRows)
private def box27034_14_gram340_run0 : Option (Grid 12) := box27034_14_gram340_run0Rows.map Grid.ofRows
private theorem box27034_14_gram340_run0_eq : (box27034_14_gram339_left.bind (run row27034Orientation.signs 5 0x4296926464b042b0b460)) = box27034_14_gram340_run0 := by decide +kernel

private theorem box27034_14_gram340_run : box27034_14_gram339_left.bind (run row27034Orientation.signs 5 0x4296926464b042b0b460) = box27034_14_gram340_run0 :=
  box27034_14_gram340_run0_eq

def box27034_14_gram340 : Tree 12 := .close 5 0x4296926464b042b0b460
private theorem box27034_14_gram340_checked : box27034_14_gram340.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram339_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram340_run (by decide +kernel)

private def box27034_14_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram339_right.bind (run row27034Orientation.signs 32 0x309493649064904364b0b4509350954090629541504195b054b0b94090b6b96493649264906250b142b0b460b16061409264b463614342606340631042b0b2606120))).map Grid.toRows)
private def box27034_14_gram341_run0 : Option (Grid 12) := box27034_14_gram341_run0Rows.map Grid.ofRows
private theorem box27034_14_gram341_run0_eq : (box27034_14_gram339_right.bind (run row27034Orientation.signs 32 0x309493649064904364b0b4509350954090629541504195b054b0b94090b6b96493649264906250b142b0b460b16061409264b463614342606340631042b0b2606120)) = box27034_14_gram341_run0 := by decide +kernel

private def box27034_14_gram341_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram341_run0.bind (run row27034Orientation.signs 1 0x3094))).map Grid.toRows)
private def box27034_14_gram341_run32 : Option (Grid 12) := box27034_14_gram341_run32Rows.map Grid.ofRows
private theorem box27034_14_gram341_run32_eq : (box27034_14_gram341_run0.bind (run row27034Orientation.signs 1 0x3094)) = box27034_14_gram341_run32 := by decide +kernel

private theorem box27034_14_gram341_run : box27034_14_gram339_right.bind (run row27034Orientation.signs 33 0x309493649064904364b0b4509350954090629541504195b054b0b94090b6b96493649264906250b142b0b460b16061409264b463614342606340631042b0b2606120) = box27034_14_gram341_run32 :=
  run_from_eq row27034Orientation.signs 32 1 0x309493649064904364b0b4509350954090629541504195b054b0b94090b6b96493649264906250b142b0b460b16061409264b463614342606340631042b0b2606120 box27034_14_gram341_run0_eq (box27034_14_gram341_run32_eq)

def box27034_14_gram341 : Tree 12 := .close 33 0x309493649064904364b0b4509350954090629541504195b054b0b94090b6b96493649264906250b142b0b460b16061409264b463614342606340631042b0b2606120
private theorem box27034_14_gram341_checked : box27034_14_gram341.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram339_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram341_run (by decide +kernel)

def box27034_14_gram339 : Tree 12 := .split 7 0x421021b0b260b430b130b410b310 0 6 (141622774436082) box27034_14_gram340 box27034_14_gram341
private theorem box27034_14_gram339_checked : box27034_14_gram339.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram335_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram339_run box27034_14_gram339_left_eq box27034_14_gram339_right_eq box27034_14_gram340_checked box27034_14_gram341_checked

def box27034_14_gram335 : Tree 12 := .split 1 0x4296 0 11 (46717223721123) box27034_14_gram336 box27034_14_gram339
private theorem box27034_14_gram335_checked : box27034_14_gram335.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram327_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram335_run box27034_14_gram335_left_eq box27034_14_gram335_right_eq box27034_14_gram336_checked box27034_14_gram339_checked

def box27034_14_gram327 : Tree 12 := .split 0 0x0 4 6 (-73916127129659) box27034_14_gram328 box27034_14_gram335
private theorem box27034_14_gram327_checked : box27034_14_gram327.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram326_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram327_run box27034_14_gram327_left_eq box27034_14_gram327_right_eq box27034_14_gram328_checked box27034_14_gram335_checked

private def box27034_14_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram326_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_14_gram342_run0 : Option (Grid 12) := box27034_14_gram342_run0Rows.map Grid.ofRows
private theorem box27034_14_gram342_run0_eq : (box27034_14_gram326_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_14_gram342_run0 := by decide +kernel

private theorem box27034_14_gram342_run : box27034_14_gram326_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_14_gram342_run0 :=
  box27034_14_gram342_run0_eq

private def box27034_14_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram342_run0 0 0 4 6 (-73916127129659) false).map Grid.toRows)
private def box27034_14_gram342_left : Option (Grid 12) := box27034_14_gram342_leftRows.map Grid.ofRows
private theorem box27034_14_gram342_left_eq : splitChild? row27034Orientation.signs box27034_14_gram342_run0 0 0 4 6 (-73916127129659) false = box27034_14_gram342_left := by decide +kernel

private def box27034_14_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram342_run0 0 0 4 6 (-73916127129659) true).map Grid.toRows)
private def box27034_14_gram342_right : Option (Grid 12) := box27034_14_gram342_rightRows.map Grid.ofRows
private theorem box27034_14_gram342_right_eq : splitChild? row27034Orientation.signs box27034_14_gram342_run0 0 0 4 6 (-73916127129659) true = box27034_14_gram342_right := by decide +kernel

private theorem box27034_14_gram343_run : box27034_14_gram342_left.bind (run row27034Orientation.signs 0 0x0) = box27034_14_gram342_left :=
  run_from_zero row27034Orientation.signs 0 box27034_14_gram342_left

private def box27034_14_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram342_left 0 0 0 6 (186760539307031) false).map Grid.toRows)
private def box27034_14_gram343_left : Option (Grid 12) := box27034_14_gram343_leftRows.map Grid.ofRows
private theorem box27034_14_gram343_left_eq : splitChild? row27034Orientation.signs box27034_14_gram342_left 0 0 0 6 (186760539307031) false = box27034_14_gram343_left := by decide +kernel

private def box27034_14_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram342_left 0 0 0 6 (186760539307031) true).map Grid.toRows)
private def box27034_14_gram343_right : Option (Grid 12) := box27034_14_gram343_rightRows.map Grid.ofRows
private theorem box27034_14_gram343_right_eq : splitChild? row27034Orientation.signs box27034_14_gram342_left 0 0 0 6 (186760539307031) true = box27034_14_gram343_right := by decide +kernel

private def box27034_14_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram343_left.bind (run row27034Orientation.signs 7 0x42b0b260b4106310421021606140))).map Grid.toRows)
private def box27034_14_gram344_run0 : Option (Grid 12) := box27034_14_gram344_run0Rows.map Grid.ofRows
private theorem box27034_14_gram344_run0_eq : (box27034_14_gram343_left.bind (run row27034Orientation.signs 7 0x42b0b260b4106310421021606140)) = box27034_14_gram344_run0 := by decide +kernel

private theorem box27034_14_gram344_run : box27034_14_gram343_left.bind (run row27034Orientation.signs 7 0x42b0b260b4106310421021606140) = box27034_14_gram344_run0 :=
  box27034_14_gram344_run0_eq

private def box27034_14_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram344_run0 0 0 4 6 (-96485009565134) false).map Grid.toRows)
private def box27034_14_gram344_left : Option (Grid 12) := box27034_14_gram344_leftRows.map Grid.ofRows
private theorem box27034_14_gram344_left_eq : splitChild? row27034Orientation.signs box27034_14_gram344_run0 0 0 4 6 (-96485009565134) false = box27034_14_gram344_left := by decide +kernel

private def box27034_14_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram344_run0 0 0 4 6 (-96485009565134) true).map Grid.toRows)
private def box27034_14_gram344_right : Option (Grid 12) := box27034_14_gram344_rightRows.map Grid.ofRows
private theorem box27034_14_gram344_right_eq : splitChild? row27034Orientation.signs box27034_14_gram344_run0 0 0 4 6 (-96485009565134) true = box27034_14_gram344_right := by decide +kernel

private def box27034_14_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram344_left.bind (run row27034Orientation.signs 8 0x64204296923132109364916442606340))).map Grid.toRows)
private def box27034_14_gram345_run0 : Option (Grid 12) := box27034_14_gram345_run0Rows.map Grid.ofRows
private theorem box27034_14_gram345_run0_eq : (box27034_14_gram344_left.bind (run row27034Orientation.signs 8 0x64204296923132109364916442606340)) = box27034_14_gram345_run0 := by decide +kernel

private theorem box27034_14_gram345_run : box27034_14_gram344_left.bind (run row27034Orientation.signs 8 0x64204296923132109364916442606340) = box27034_14_gram345_run0 :=
  box27034_14_gram345_run0_eq

def box27034_14_gram345 : Tree 12 := .close 8 0x64204296923132109364916442606340
private theorem box27034_14_gram345_checked : box27034_14_gram345.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram344_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram345_run (by decide +kernel)

private def box27034_14_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram344_right.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_14_gram346_run0 : Option (Grid 12) := box27034_14_gram346_run0Rows.map Grid.ofRows
private theorem box27034_14_gram346_run0_eq : (box27034_14_gram344_right.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_14_gram346_run0 := by decide +kernel

private theorem box27034_14_gram346_run : box27034_14_gram344_right.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_14_gram346_run0 :=
  box27034_14_gram346_run0_eq

def box27034_14_gram346 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_14_gram346_checked : box27034_14_gram346.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram344_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram346_run (by decide +kernel)

def box27034_14_gram344 : Tree 12 := .split 7 0x42b0b260b4106310421021606140 4 6 (-96485009565134) box27034_14_gram345 box27034_14_gram346
private theorem box27034_14_gram344_checked : box27034_14_gram344.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram343_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram344_run box27034_14_gram344_left_eq box27034_14_gram344_right_eq box27034_14_gram345_checked box27034_14_gram346_checked

private def box27034_14_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram343_right.bind (run row27034Orientation.signs 23 0x429692b3b96342b0b460b260b31032109364b062b260b160216063406140b410631060b2b062b260b062b2606120))).map Grid.toRows)
private def box27034_14_gram347_run0 : Option (Grid 12) := box27034_14_gram347_run0Rows.map Grid.ofRows
private theorem box27034_14_gram347_run0_eq : (box27034_14_gram343_right.bind (run row27034Orientation.signs 23 0x429692b3b96342b0b460b260b31032109364b062b260b160216063406140b410631060b2b062b260b062b2606120)) = box27034_14_gram347_run0 := by decide +kernel

private theorem box27034_14_gram347_run : box27034_14_gram343_right.bind (run row27034Orientation.signs 23 0x429692b3b96342b0b460b260b31032109364b062b260b160216063406140b410631060b2b062b260b062b2606120) = box27034_14_gram347_run0 :=
  box27034_14_gram347_run0_eq

def box27034_14_gram347 : Tree 12 := .close 23 0x429692b3b96342b0b460b260b31032109364b062b260b160216063406140b410631060b2b062b260b062b2606120
private theorem box27034_14_gram347_checked : box27034_14_gram347.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram343_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram347_run (by decide +kernel)

def box27034_14_gram343 : Tree 12 := .split 0 0x0 0 6 (186760539307031) box27034_14_gram344 box27034_14_gram347
private theorem box27034_14_gram343_checked : box27034_14_gram343.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram342_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram343_run box27034_14_gram343_left_eq box27034_14_gram343_right_eq box27034_14_gram344_checked box27034_14_gram347_checked

private theorem box27034_14_gram348_run : box27034_14_gram342_right.bind (run row27034Orientation.signs 0 0x0) = box27034_14_gram342_right :=
  run_from_zero row27034Orientation.signs 0 box27034_14_gram342_right

private def box27034_14_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram342_right 0 0 0 6 (186760539307031) false).map Grid.toRows)
private def box27034_14_gram348_left : Option (Grid 12) := box27034_14_gram348_leftRows.map Grid.ofRows
private theorem box27034_14_gram348_left_eq : splitChild? row27034Orientation.signs box27034_14_gram342_right 0 0 0 6 (186760539307031) false = box27034_14_gram348_left := by decide +kernel

private def box27034_14_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram342_right 0 0 0 6 (186760539307031) true).map Grid.toRows)
private def box27034_14_gram348_right : Option (Grid 12) := box27034_14_gram348_rightRows.map Grid.ofRows
private theorem box27034_14_gram348_right_eq : splitChild? row27034Orientation.signs box27034_14_gram342_right 0 0 0 6 (186760539307031) true = box27034_14_gram348_right := by decide +kernel

private def box27034_14_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram348_left.bind (run row27034Orientation.signs 9 0x42b0b260b430b4104210b062b26021606140))).map Grid.toRows)
private def box27034_14_gram349_run0 : Option (Grid 12) := box27034_14_gram349_run0Rows.map Grid.ofRows
private theorem box27034_14_gram349_run0_eq : (box27034_14_gram348_left.bind (run row27034Orientation.signs 9 0x42b0b260b430b4104210b062b26021606140)) = box27034_14_gram349_run0 := by decide +kernel

private theorem box27034_14_gram349_run : box27034_14_gram348_left.bind (run row27034Orientation.signs 9 0x42b0b260b430b4104210b062b26021606140) = box27034_14_gram349_run0 :=
  box27034_14_gram349_run0_eq

private def box27034_14_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram349_run0 0 0 4 6 (-51347244694185) false).map Grid.toRows)
private def box27034_14_gram349_left : Option (Grid 12) := box27034_14_gram349_leftRows.map Grid.ofRows
private theorem box27034_14_gram349_left_eq : splitChild? row27034Orientation.signs box27034_14_gram349_run0 0 0 4 6 (-51347244694185) false = box27034_14_gram349_left := by decide +kernel

private def box27034_14_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram349_run0 0 0 4 6 (-51347244694185) true).map Grid.toRows)
private def box27034_14_gram349_right : Option (Grid 12) := box27034_14_gram349_rightRows.map Grid.ofRows
private theorem box27034_14_gram349_right_eq : splitChild? row27034Orientation.signs box27034_14_gram349_run0 0 0 4 6 (-51347244694185) true = box27034_14_gram349_right := by decide +kernel

private def box27034_14_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram349_left.bind (run row27034Orientation.signs 3 0x429692644260))).map Grid.toRows)
private def box27034_14_gram350_run0 : Option (Grid 12) := box27034_14_gram350_run0Rows.map Grid.ofRows
private theorem box27034_14_gram350_run0_eq : (box27034_14_gram349_left.bind (run row27034Orientation.signs 3 0x429692644260)) = box27034_14_gram350_run0 := by decide +kernel

private theorem box27034_14_gram350_run : box27034_14_gram349_left.bind (run row27034Orientation.signs 3 0x429692644260) = box27034_14_gram350_run0 :=
  box27034_14_gram350_run0_eq

def box27034_14_gram350 : Tree 12 := .close 3 0x429692644260
private theorem box27034_14_gram350_checked : box27034_14_gram350.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram349_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram350_run (by decide +kernel)

private def box27034_14_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram349_right.bind (run row27034Orientation.signs 5 0x64204296642042964260))).map Grid.toRows)
private def box27034_14_gram351_run0 : Option (Grid 12) := box27034_14_gram351_run0Rows.map Grid.ofRows
private theorem box27034_14_gram351_run0_eq : (box27034_14_gram349_right.bind (run row27034Orientation.signs 5 0x64204296642042964260)) = box27034_14_gram351_run0 := by decide +kernel

private theorem box27034_14_gram351_run : box27034_14_gram349_right.bind (run row27034Orientation.signs 5 0x64204296642042964260) = box27034_14_gram351_run0 :=
  box27034_14_gram351_run0_eq

def box27034_14_gram351 : Tree 12 := .close 5 0x64204296642042964260
private theorem box27034_14_gram351_checked : box27034_14_gram351.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram349_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram351_run (by decide +kernel)

def box27034_14_gram349 : Tree 12 := .split 9 0x42b0b260b430b4104210b062b26021606140 4 6 (-51347244694185) box27034_14_gram350 box27034_14_gram351
private theorem box27034_14_gram349_checked : box27034_14_gram349.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram348_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram349_run box27034_14_gram349_left_eq box27034_14_gram349_right_eq box27034_14_gram350_checked box27034_14_gram351_checked

private def box27034_14_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram348_right.bind (run row27034Orientation.signs 16 0x429664b042b0b430926460b2b06242b0b460b260b41060b2b062b260b062b260))).map Grid.toRows)
private def box27034_14_gram352_run0 : Option (Grid 12) := box27034_14_gram352_run0Rows.map Grid.ofRows
private theorem box27034_14_gram352_run0_eq : (box27034_14_gram348_right.bind (run row27034Orientation.signs 16 0x429664b042b0b430926460b2b06242b0b460b260b41060b2b062b260b062b260)) = box27034_14_gram352_run0 := by decide +kernel

private theorem box27034_14_gram352_run : box27034_14_gram348_right.bind (run row27034Orientation.signs 16 0x429664b042b0b430926460b2b06242b0b460b260b41060b2b062b260b062b260) = box27034_14_gram352_run0 :=
  box27034_14_gram352_run0_eq

def box27034_14_gram352 : Tree 12 := .close 16 0x429664b042b0b430926460b2b06242b0b460b260b41060b2b062b260b062b260
private theorem box27034_14_gram352_checked : box27034_14_gram352.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram348_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram352_run (by decide +kernel)

def box27034_14_gram348 : Tree 12 := .split 0 0x0 0 6 (186760539307031) box27034_14_gram349 box27034_14_gram352
private theorem box27034_14_gram348_checked : box27034_14_gram348.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram342_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram348_run box27034_14_gram348_left_eq box27034_14_gram348_right_eq box27034_14_gram349_checked box27034_14_gram352_checked

def box27034_14_gram342 : Tree 12 := .split 1 0x6120 4 6 (-73916127129659) box27034_14_gram343 box27034_14_gram348
private theorem box27034_14_gram342_checked : box27034_14_gram342.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram326_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram342_run box27034_14_gram342_left_eq box27034_14_gram342_right_eq box27034_14_gram343_checked box27034_14_gram348_checked

def box27034_14_gram326 : Tree 12 := .split 0 0x0 0 6 (164191656871557) box27034_14_gram327 box27034_14_gram342
private theorem box27034_14_gram326_checked : box27034_14_gram326.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram325_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram326_run box27034_14_gram326_left_eq box27034_14_gram326_right_eq box27034_14_gram327_checked box27034_14_gram342_checked

private theorem box27034_14_gram353_run : box27034_14_gram325_right.bind (run row27034Orientation.signs 0 0x0) = box27034_14_gram325_right :=
  run_from_zero row27034Orientation.signs 0 box27034_14_gram325_right

private def box27034_14_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram325_right 0 0 0 6 (164191656871557) false).map Grid.toRows)
private def box27034_14_gram353_left : Option (Grid 12) := box27034_14_gram353_leftRows.map Grid.ofRows
private theorem box27034_14_gram353_left_eq : splitChild? row27034Orientation.signs box27034_14_gram325_right 0 0 0 6 (164191656871557) false = box27034_14_gram353_left := by decide +kernel

private def box27034_14_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram325_right 0 0 0 6 (164191656871557) true).map Grid.toRows)
private def box27034_14_gram353_right : Option (Grid 12) := box27034_14_gram353_rightRows.map Grid.ofRows
private theorem box27034_14_gram353_right_eq : splitChild? row27034Orientation.signs box27034_14_gram325_right 0 0 0 6 (164191656871557) true = box27034_14_gram353_right := by decide +kernel

private theorem box27034_14_gram354_run : box27034_14_gram353_left.bind (run row27034Orientation.signs 0 0x0) = box27034_14_gram353_left :=
  run_from_zero row27034Orientation.signs 0 box27034_14_gram353_left

private def box27034_14_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram353_left 0 0 4 6 (-73916127129659) false).map Grid.toRows)
private def box27034_14_gram354_left : Option (Grid 12) := box27034_14_gram354_leftRows.map Grid.ofRows
private theorem box27034_14_gram354_left_eq : splitChild? row27034Orientation.signs box27034_14_gram353_left 0 0 4 6 (-73916127129659) false = box27034_14_gram354_left := by decide +kernel

private def box27034_14_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram353_left 0 0 4 6 (-73916127129659) true).map Grid.toRows)
private def box27034_14_gram354_right : Option (Grid 12) := box27034_14_gram354_rightRows.map Grid.ofRows
private theorem box27034_14_gram354_right_eq : splitChild? row27034Orientation.signs box27034_14_gram353_left 0 0 4 6 (-73916127129659) true = box27034_14_gram354_right := by decide +kernel

private def box27034_14_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram354_left.bind (run row27034Orientation.signs 1 0x6140))).map Grid.toRows)
private def box27034_14_gram355_run0 : Option (Grid 12) := box27034_14_gram355_run0Rows.map Grid.ofRows
private theorem box27034_14_gram355_run0_eq : (box27034_14_gram354_left.bind (run row27034Orientation.signs 1 0x6140)) = box27034_14_gram355_run0 := by decide +kernel

private theorem box27034_14_gram355_run : box27034_14_gram354_left.bind (run row27034Orientation.signs 1 0x6140) = box27034_14_gram355_run0 :=
  box27034_14_gram355_run0_eq

private def box27034_14_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram355_run0 0 0 0 11 (93177851727232) false).map Grid.toRows)
private def box27034_14_gram355_left : Option (Grid 12) := box27034_14_gram355_leftRows.map Grid.ofRows
private theorem box27034_14_gram355_left_eq : splitChild? row27034Orientation.signs box27034_14_gram355_run0 0 0 0 11 (93177851727232) false = box27034_14_gram355_left := by decide +kernel

private def box27034_14_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram355_run0 0 0 0 11 (93177851727232) true).map Grid.toRows)
private def box27034_14_gram355_right : Option (Grid 12) := box27034_14_gram355_rightRows.map Grid.ofRows
private theorem box27034_14_gram355_right_eq : splitChild? row27034Orientation.signs box27034_14_gram355_run0 0 0 0 11 (93177851727232) true = box27034_14_gram355_right := by decide +kernel

private def box27034_14_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram355_left.bind (run row27034Orientation.signs 2 0xb430b310))).map Grid.toRows)
private def box27034_14_gram356_run0 : Option (Grid 12) := box27034_14_gram356_run0Rows.map Grid.ofRows
private theorem box27034_14_gram356_run0_eq : (box27034_14_gram355_left.bind (run row27034Orientation.signs 2 0xb430b310)) = box27034_14_gram356_run0 := by decide +kernel

private theorem box27034_14_gram356_run : box27034_14_gram355_left.bind (run row27034Orientation.signs 2 0xb430b310) = box27034_14_gram356_run0 :=
  box27034_14_gram356_run0_eq

private def box27034_14_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram356_run0 0 0 0 6 (141622774436082) false).map Grid.toRows)
private def box27034_14_gram356_left : Option (Grid 12) := box27034_14_gram356_leftRows.map Grid.ofRows
private theorem box27034_14_gram356_left_eq : splitChild? row27034Orientation.signs box27034_14_gram356_run0 0 0 0 6 (141622774436082) false = box27034_14_gram356_left := by decide +kernel

private def box27034_14_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram356_run0 0 0 0 6 (141622774436082) true).map Grid.toRows)
private def box27034_14_gram356_right : Option (Grid 12) := box27034_14_gram356_rightRows.map Grid.ofRows
private theorem box27034_14_gram356_right_eq : splitChild? row27034Orientation.signs box27034_14_gram356_run0 0 0 0 6 (141622774436082) true = box27034_14_gram356_right := by decide +kernel

private def box27034_14_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram356_left.bind (run row27034Orientation.signs 9 0x4296926464b042b0b460b463b26063406310))).map Grid.toRows)
private def box27034_14_gram357_run0 : Option (Grid 12) := box27034_14_gram357_run0Rows.map Grid.ofRows
private theorem box27034_14_gram357_run0_eq : (box27034_14_gram356_left.bind (run row27034Orientation.signs 9 0x4296926464b042b0b460b463b26063406310)) = box27034_14_gram357_run0 := by decide +kernel

private theorem box27034_14_gram357_run : box27034_14_gram356_left.bind (run row27034Orientation.signs 9 0x4296926464b042b0b460b463b26063406310) = box27034_14_gram357_run0 :=
  box27034_14_gram357_run0_eq

def box27034_14_gram357 : Tree 12 := .close 9 0x4296926464b042b0b460b463b26063406310
private theorem box27034_14_gram357_checked : box27034_14_gram357.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram356_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram357_run (by decide +kernel)

private def box27034_14_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram356_right.bind (run row27034Orientation.signs 10 0x64204296926442b0b460b46363406310b2606120))).map Grid.toRows)
private def box27034_14_gram358_run0 : Option (Grid 12) := box27034_14_gram358_run0Rows.map Grid.ofRows
private theorem box27034_14_gram358_run0_eq : (box27034_14_gram356_right.bind (run row27034Orientation.signs 10 0x64204296926442b0b460b46363406310b2606120)) = box27034_14_gram358_run0 := by decide +kernel

private theorem box27034_14_gram358_run : box27034_14_gram356_right.bind (run row27034Orientation.signs 10 0x64204296926442b0b460b46363406310b2606120) = box27034_14_gram358_run0 :=
  box27034_14_gram358_run0_eq

def box27034_14_gram358 : Tree 12 := .close 10 0x64204296926442b0b460b46363406310b2606120
private theorem box27034_14_gram358_checked : box27034_14_gram358.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram356_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram358_run (by decide +kernel)

def box27034_14_gram356 : Tree 12 := .split 2 0xb430b310 0 6 (141622774436082) box27034_14_gram357 box27034_14_gram358
private theorem box27034_14_gram356_checked : box27034_14_gram356.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram355_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram356_run box27034_14_gram356_left_eq box27034_14_gram356_right_eq box27034_14_gram357_checked box27034_14_gram358_checked

private def box27034_14_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram355_right.bind (run row27034Orientation.signs 2 0xb430b410))).map Grid.toRows)
private def box27034_14_gram359_run0 : Option (Grid 12) := box27034_14_gram359_run0Rows.map Grid.ofRows
private theorem box27034_14_gram359_run0_eq : (box27034_14_gram355_right.bind (run row27034Orientation.signs 2 0xb430b410)) = box27034_14_gram359_run0 := by decide +kernel

private theorem box27034_14_gram359_run : box27034_14_gram355_right.bind (run row27034Orientation.signs 2 0xb430b410) = box27034_14_gram359_run0 :=
  box27034_14_gram359_run0_eq

private def box27034_14_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram359_run0 0 0 0 6 (141622774436082) false).map Grid.toRows)
private def box27034_14_gram359_left : Option (Grid 12) := box27034_14_gram359_leftRows.map Grid.ofRows
private theorem box27034_14_gram359_left_eq : splitChild? row27034Orientation.signs box27034_14_gram359_run0 0 0 0 6 (141622774436082) false = box27034_14_gram359_left := by decide +kernel

private def box27034_14_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram359_run0 0 0 0 6 (141622774436082) true).map Grid.toRows)
private def box27034_14_gram359_right : Option (Grid 12) := box27034_14_gram359_rightRows.map Grid.ofRows
private theorem box27034_14_gram359_right_eq : splitChild? row27034Orientation.signs box27034_14_gram359_run0 0 0 0 6 (141622774436082) true = box27034_14_gram359_right := by decide +kernel

private def box27034_14_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram359_left.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_14_gram360_run0 : Option (Grid 12) := box27034_14_gram360_run0Rows.map Grid.ofRows
private theorem box27034_14_gram360_run0_eq : (box27034_14_gram359_left.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_14_gram360_run0 := by decide +kernel

private theorem box27034_14_gram360_run : box27034_14_gram359_left.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_14_gram360_run0 :=
  box27034_14_gram360_run0_eq

def box27034_14_gram360 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_14_gram360_checked : box27034_14_gram360.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram359_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram360_run (by decide +kernel)

private def box27034_14_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram359_right.bind (run row27034Orientation.signs 14 0x209692b490b4b96464b042b0b460b26090b6b4636340b31063106120))).map Grid.toRows)
private def box27034_14_gram361_run0 : Option (Grid 12) := box27034_14_gram361_run0Rows.map Grid.ofRows
private theorem box27034_14_gram361_run0_eq : (box27034_14_gram359_right.bind (run row27034Orientation.signs 14 0x209692b490b4b96464b042b0b460b26090b6b4636340b31063106120)) = box27034_14_gram361_run0 := by decide +kernel

private theorem box27034_14_gram361_run : box27034_14_gram359_right.bind (run row27034Orientation.signs 14 0x209692b490b4b96464b042b0b460b26090b6b4636340b31063106120) = box27034_14_gram361_run0 :=
  box27034_14_gram361_run0_eq

def box27034_14_gram361 : Tree 12 := .close 14 0x209692b490b4b96464b042b0b460b26090b6b4636340b31063106120
private theorem box27034_14_gram361_checked : box27034_14_gram361.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram359_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram361_run (by decide +kernel)

def box27034_14_gram359 : Tree 12 := .split 2 0xb430b410 0 6 (141622774436082) box27034_14_gram360 box27034_14_gram361
private theorem box27034_14_gram359_checked : box27034_14_gram359.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram355_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram359_run box27034_14_gram359_left_eq box27034_14_gram359_right_eq box27034_14_gram360_checked box27034_14_gram361_checked

def box27034_14_gram355 : Tree 12 := .split 1 0x6140 0 11 (93177851727232) box27034_14_gram356 box27034_14_gram359
private theorem box27034_14_gram355_checked : box27034_14_gram355.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram354_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram355_run box27034_14_gram355_left_eq box27034_14_gram355_right_eq box27034_14_gram356_checked box27034_14_gram359_checked

private theorem box27034_14_gram362_run : box27034_14_gram354_right.bind (run row27034Orientation.signs 0 0x0) = box27034_14_gram354_right :=
  run_from_zero row27034Orientation.signs 0 box27034_14_gram354_right

private def box27034_14_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram354_right 0 0 0 11 (93177851727232) false).map Grid.toRows)
private def box27034_14_gram362_left : Option (Grid 12) := box27034_14_gram362_leftRows.map Grid.ofRows
private theorem box27034_14_gram362_left_eq : splitChild? row27034Orientation.signs box27034_14_gram354_right 0 0 0 11 (93177851727232) false = box27034_14_gram362_left := by decide +kernel

private def box27034_14_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram354_right 0 0 0 11 (93177851727232) true).map Grid.toRows)
private def box27034_14_gram362_right : Option (Grid 12) := box27034_14_gram362_rightRows.map Grid.ofRows
private theorem box27034_14_gram362_right_eq : splitChild? row27034Orientation.signs box27034_14_gram354_right 0 0 0 11 (93177851727232) true = box27034_14_gram362_right := by decide +kernel

private def box27034_14_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram362_left.bind (run row27034Orientation.signs 3 0xb430b410b310))).map Grid.toRows)
private def box27034_14_gram363_run0 : Option (Grid 12) := box27034_14_gram363_run0Rows.map Grid.ofRows
private theorem box27034_14_gram363_run0_eq : (box27034_14_gram362_left.bind (run row27034Orientation.signs 3 0xb430b410b310)) = box27034_14_gram363_run0 := by decide +kernel

private theorem box27034_14_gram363_run : box27034_14_gram362_left.bind (run row27034Orientation.signs 3 0xb430b410b310) = box27034_14_gram363_run0 :=
  box27034_14_gram363_run0_eq

private def box27034_14_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram363_run0 0 0 0 6 (141622774436082) false).map Grid.toRows)
private def box27034_14_gram363_left : Option (Grid 12) := box27034_14_gram363_leftRows.map Grid.ofRows
private theorem box27034_14_gram363_left_eq : splitChild? row27034Orientation.signs box27034_14_gram363_run0 0 0 0 6 (141622774436082) false = box27034_14_gram363_left := by decide +kernel

private def box27034_14_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram363_run0 0 0 0 6 (141622774436082) true).map Grid.toRows)
private def box27034_14_gram363_right : Option (Grid 12) := box27034_14_gram363_rightRows.map Grid.ofRows
private theorem box27034_14_gram363_right_eq : splitChild? row27034Orientation.signs box27034_14_gram363_run0 0 0 0 6 (141622774436082) true = box27034_14_gram363_right := by decide +kernel

private def box27034_14_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram363_left.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_14_gram364_run0 : Option (Grid 12) := box27034_14_gram364_run0Rows.map Grid.ofRows
private theorem box27034_14_gram364_run0_eq : (box27034_14_gram363_left.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_14_gram364_run0 := by decide +kernel

private theorem box27034_14_gram364_run : box27034_14_gram363_left.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_14_gram364_run0 :=
  box27034_14_gram364_run0_eq

def box27034_14_gram364 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_14_gram364_checked : box27034_14_gram364.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram363_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram364_run (by decide +kernel)

private def box27034_14_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram363_right.bind (run row27034Orientation.signs 5 0xb064b463634063106120))).map Grid.toRows)
private def box27034_14_gram365_run0 : Option (Grid 12) := box27034_14_gram365_run0Rows.map Grid.ofRows
private theorem box27034_14_gram365_run0_eq : (box27034_14_gram363_right.bind (run row27034Orientation.signs 5 0xb064b463634063106120)) = box27034_14_gram365_run0 := by decide +kernel

private theorem box27034_14_gram365_run : box27034_14_gram363_right.bind (run row27034Orientation.signs 5 0xb064b463634063106120) = box27034_14_gram365_run0 :=
  box27034_14_gram365_run0_eq

def box27034_14_gram365 : Tree 12 := .close 5 0xb064b463634063106120
private theorem box27034_14_gram365_checked : box27034_14_gram365.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram363_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram365_run (by decide +kernel)

def box27034_14_gram363 : Tree 12 := .split 3 0xb430b410b310 0 6 (141622774436082) box27034_14_gram364 box27034_14_gram365
private theorem box27034_14_gram363_checked : box27034_14_gram363.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram362_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram363_run box27034_14_gram363_left_eq box27034_14_gram363_right_eq box27034_14_gram364_checked box27034_14_gram365_checked

private def box27034_14_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram362_right.bind (run row27034Orientation.signs 8 0x6420421042b621b0b460b260b430b130))).map Grid.toRows)
private def box27034_14_gram366_run0 : Option (Grid 12) := box27034_14_gram366_run0Rows.map Grid.ofRows
private theorem box27034_14_gram366_run0_eq : (box27034_14_gram362_right.bind (run row27034Orientation.signs 8 0x6420421042b621b0b460b260b430b130)) = box27034_14_gram366_run0 := by decide +kernel

private theorem box27034_14_gram366_run : box27034_14_gram362_right.bind (run row27034Orientation.signs 8 0x6420421042b621b0b460b260b430b130) = box27034_14_gram366_run0 :=
  box27034_14_gram366_run0_eq

def box27034_14_gram366 : Tree 12 := .close 8 0x6420421042b621b0b460b260b430b130
private theorem box27034_14_gram366_checked : box27034_14_gram366.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram362_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram366_run (by decide +kernel)

def box27034_14_gram362 : Tree 12 := .split 0 0x0 0 11 (93177851727232) box27034_14_gram363 box27034_14_gram366
private theorem box27034_14_gram362_checked : box27034_14_gram362.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram354_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram362_run box27034_14_gram362_left_eq box27034_14_gram362_right_eq box27034_14_gram363_checked box27034_14_gram366_checked

def box27034_14_gram354 : Tree 12 := .split 0 0x0 4 6 (-73916127129659) box27034_14_gram355 box27034_14_gram362
private theorem box27034_14_gram354_checked : box27034_14_gram354.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram353_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram354_run box27034_14_gram354_left_eq box27034_14_gram354_right_eq box27034_14_gram355_checked box27034_14_gram362_checked

private def box27034_14_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram353_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_14_gram367_run0 : Option (Grid 12) := box27034_14_gram367_run0Rows.map Grid.ofRows
private theorem box27034_14_gram367_run0_eq : (box27034_14_gram353_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_14_gram367_run0 := by decide +kernel

private theorem box27034_14_gram367_run : box27034_14_gram353_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_14_gram367_run0 :=
  box27034_14_gram367_run0_eq

private def box27034_14_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram367_run0 0 0 4 6 (-73916127129659) false).map Grid.toRows)
private def box27034_14_gram367_left : Option (Grid 12) := box27034_14_gram367_leftRows.map Grid.ofRows
private theorem box27034_14_gram367_left_eq : splitChild? row27034Orientation.signs box27034_14_gram367_run0 0 0 4 6 (-73916127129659) false = box27034_14_gram367_left := by decide +kernel

private def box27034_14_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram367_run0 0 0 4 6 (-73916127129659) true).map Grid.toRows)
private def box27034_14_gram367_right : Option (Grid 12) := box27034_14_gram367_rightRows.map Grid.ofRows
private theorem box27034_14_gram367_right_eq : splitChild? row27034Orientation.signs box27034_14_gram367_run0 0 0 4 6 (-73916127129659) true = box27034_14_gram367_right := by decide +kernel

private def box27034_14_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram367_left.bind (run row27034Orientation.signs 1 0x6140))).map Grid.toRows)
private def box27034_14_gram368_run0 : Option (Grid 12) := box27034_14_gram368_run0Rows.map Grid.ofRows
private theorem box27034_14_gram368_run0_eq : (box27034_14_gram367_left.bind (run row27034Orientation.signs 1 0x6140)) = box27034_14_gram368_run0 := by decide +kernel

private theorem box27034_14_gram368_run : box27034_14_gram367_left.bind (run row27034Orientation.signs 1 0x6140) = box27034_14_gram368_run0 :=
  box27034_14_gram368_run0_eq

private def box27034_14_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram368_run0 0 0 0 11 (93177851727232) false).map Grid.toRows)
private def box27034_14_gram368_left : Option (Grid 12) := box27034_14_gram368_leftRows.map Grid.ofRows
private theorem box27034_14_gram368_left_eq : splitChild? row27034Orientation.signs box27034_14_gram368_run0 0 0 0 11 (93177851727232) false = box27034_14_gram368_left := by decide +kernel

private def box27034_14_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram368_run0 0 0 0 11 (93177851727232) true).map Grid.toRows)
private def box27034_14_gram368_right : Option (Grid 12) := box27034_14_gram368_rightRows.map Grid.ofRows
private theorem box27034_14_gram368_right_eq : splitChild? row27034Orientation.signs box27034_14_gram368_run0 0 0 0 11 (93177851727232) true = box27034_14_gram368_right := by decide +kernel

private def box27034_14_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram368_left.bind (run row27034Orientation.signs 5 0x421021b0b260b130b410))).map Grid.toRows)
private def box27034_14_gram369_run0 : Option (Grid 12) := box27034_14_gram369_run0Rows.map Grid.ofRows
private theorem box27034_14_gram369_run0_eq : (box27034_14_gram368_left.bind (run row27034Orientation.signs 5 0x421021b0b260b130b410)) = box27034_14_gram369_run0 := by decide +kernel

private theorem box27034_14_gram369_run : box27034_14_gram368_left.bind (run row27034Orientation.signs 5 0x421021b0b260b130b410) = box27034_14_gram369_run0 :=
  box27034_14_gram369_run0_eq

private def box27034_14_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram369_run0 0 0 0 6 (186760539307031) false).map Grid.toRows)
private def box27034_14_gram369_left : Option (Grid 12) := box27034_14_gram369_leftRows.map Grid.ofRows
private theorem box27034_14_gram369_left_eq : splitChild? row27034Orientation.signs box27034_14_gram369_run0 0 0 0 6 (186760539307031) false = box27034_14_gram369_left := by decide +kernel

private def box27034_14_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram369_run0 0 0 0 6 (186760539307031) true).map Grid.toRows)
private def box27034_14_gram369_right : Option (Grid 12) := box27034_14_gram369_rightRows.map Grid.ofRows
private theorem box27034_14_gram369_right_eq : splitChild? row27034Orientation.signs box27034_14_gram369_run0 0 0 0 6 (186760539307031) true = box27034_14_gram369_right := by decide +kernel

private def box27034_14_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram369_left.bind (run row27034Orientation.signs 15 0x6420429692b3b963b3403240936442b0b4606340b4106310b260b1606140))).map Grid.toRows)
private def box27034_14_gram370_run0 : Option (Grid 12) := box27034_14_gram370_run0Rows.map Grid.ofRows
private theorem box27034_14_gram370_run0_eq : (box27034_14_gram369_left.bind (run row27034Orientation.signs 15 0x6420429692b3b963b3403240936442b0b4606340b4106310b260b1606140)) = box27034_14_gram370_run0 := by decide +kernel

private theorem box27034_14_gram370_run : box27034_14_gram369_left.bind (run row27034Orientation.signs 15 0x6420429692b3b963b3403240936442b0b4606340b4106310b260b1606140) = box27034_14_gram370_run0 :=
  box27034_14_gram370_run0_eq

def box27034_14_gram370 : Tree 12 := .close 15 0x6420429692b3b963b3403240936442b0b4606340b4106310b260b1606140
private theorem box27034_14_gram370_checked : box27034_14_gram370.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram369_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram370_run (by decide +kernel)

private def box27034_14_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram369_right.bind (run row27034Orientation.signs 8 0x6310614060b2b26060b242b0b2606120))).map Grid.toRows)
private def box27034_14_gram371_run0 : Option (Grid 12) := box27034_14_gram371_run0Rows.map Grid.ofRows
private theorem box27034_14_gram371_run0_eq : (box27034_14_gram369_right.bind (run row27034Orientation.signs 8 0x6310614060b2b26060b242b0b2606120)) = box27034_14_gram371_run0 := by decide +kernel

private theorem box27034_14_gram371_run : box27034_14_gram369_right.bind (run row27034Orientation.signs 8 0x6310614060b2b26060b242b0b2606120) = box27034_14_gram371_run0 :=
  box27034_14_gram371_run0_eq

private def box27034_14_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram371_run0 0 0 4 6 (-96485009565134) false).map Grid.toRows)
private def box27034_14_gram371_left : Option (Grid 12) := box27034_14_gram371_leftRows.map Grid.ofRows
private theorem box27034_14_gram371_left_eq : splitChild? row27034Orientation.signs box27034_14_gram371_run0 0 0 4 6 (-96485009565134) false = box27034_14_gram371_left := by decide +kernel

private def box27034_14_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram371_run0 0 0 4 6 (-96485009565134) true).map Grid.toRows)
private def box27034_14_gram371_right : Option (Grid 12) := box27034_14_gram371_rightRows.map Grid.ofRows
private theorem box27034_14_gram371_right_eq : splitChild? row27034Orientation.signs box27034_14_gram371_run0 0 0 4 6 (-96485009565134) true = box27034_14_gram371_right := by decide +kernel

private def box27034_14_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram371_left.bind (run row27034Orientation.signs 20 0x42969231423121b0b140b420321042969364923121b0b1406310321093649164b460216063406140))).map Grid.toRows)
private def box27034_14_gram372_run0 : Option (Grid 12) := box27034_14_gram372_run0Rows.map Grid.ofRows
private theorem box27034_14_gram372_run0_eq : (box27034_14_gram371_left.bind (run row27034Orientation.signs 20 0x42969231423121b0b140b420321042969364923121b0b1406310321093649164b460216063406140)) = box27034_14_gram372_run0 := by decide +kernel

private theorem box27034_14_gram372_run : box27034_14_gram371_left.bind (run row27034Orientation.signs 20 0x42969231423121b0b140b420321042969364923121b0b1406310321093649164b460216063406140) = box27034_14_gram372_run0 :=
  box27034_14_gram372_run0_eq

def box27034_14_gram372 : Tree 12 := .close 20 0x42969231423121b0b140b420321042969364923121b0b1406310321093649164b460216063406140
private theorem box27034_14_gram372_checked : box27034_14_gram372.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram371_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram372_run (by decide +kernel)

private def box27034_14_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram371_right.bind (run row27034Orientation.signs 10 0x64204296923121b0321093649164426063406140))).map Grid.toRows)
private def box27034_14_gram373_run0 : Option (Grid 12) := box27034_14_gram373_run0Rows.map Grid.ofRows
private theorem box27034_14_gram373_run0_eq : (box27034_14_gram371_right.bind (run row27034Orientation.signs 10 0x64204296923121b0321093649164426063406140)) = box27034_14_gram373_run0 := by decide +kernel

private theorem box27034_14_gram373_run : box27034_14_gram371_right.bind (run row27034Orientation.signs 10 0x64204296923121b0321093649164426063406140) = box27034_14_gram373_run0 :=
  box27034_14_gram373_run0_eq

def box27034_14_gram373 : Tree 12 := .close 10 0x64204296923121b0321093649164426063406140
private theorem box27034_14_gram373_checked : box27034_14_gram373.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram371_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram373_run (by decide +kernel)

def box27034_14_gram371 : Tree 12 := .split 8 0x6310614060b2b26060b242b0b2606120 4 6 (-96485009565134) box27034_14_gram372 box27034_14_gram373
private theorem box27034_14_gram371_checked : box27034_14_gram371.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram369_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram371_run box27034_14_gram371_left_eq box27034_14_gram371_right_eq box27034_14_gram372_checked box27034_14_gram373_checked

def box27034_14_gram369 : Tree 12 := .split 5 0x421021b0b260b130b410 0 6 (186760539307031) box27034_14_gram370 box27034_14_gram371
private theorem box27034_14_gram369_checked : box27034_14_gram369.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram368_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram369_run box27034_14_gram369_left_eq box27034_14_gram369_right_eq box27034_14_gram370_checked box27034_14_gram371_checked

private def box27034_14_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram368_right.bind (run row27034Orientation.signs 5 0x421021b0b260b430b130))).map Grid.toRows)
private def box27034_14_gram374_run0 : Option (Grid 12) := box27034_14_gram374_run0Rows.map Grid.ofRows
private theorem box27034_14_gram374_run0_eq : (box27034_14_gram368_right.bind (run row27034Orientation.signs 5 0x421021b0b260b430b130)) = box27034_14_gram374_run0 := by decide +kernel

private theorem box27034_14_gram374_run : box27034_14_gram368_right.bind (run row27034Orientation.signs 5 0x421021b0b260b430b130) = box27034_14_gram374_run0 :=
  box27034_14_gram374_run0_eq

private def box27034_14_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram374_run0 0 0 0 6 (186760539307031) false).map Grid.toRows)
private def box27034_14_gram374_left : Option (Grid 12) := box27034_14_gram374_leftRows.map Grid.ofRows
private theorem box27034_14_gram374_left_eq : splitChild? row27034Orientation.signs box27034_14_gram374_run0 0 0 0 6 (186760539307031) false = box27034_14_gram374_left := by decide +kernel

private def box27034_14_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram374_run0 0 0 0 6 (186760539307031) true).map Grid.toRows)
private def box27034_14_gram374_right : Option (Grid 12) := box27034_14_gram374_rightRows.map Grid.ofRows
private theorem box27034_14_gram374_right_eq : splitChild? row27034Orientation.signs box27034_14_gram374_run0 0 0 0 6 (186760539307031) true = box27034_14_gram374_right := by decide +kernel

private def box27034_14_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram374_left.bind (run row27034Orientation.signs 18 0x6420429692b3b96342b0b4606340b410b31063103210936421b0b260b160634061406310))).map Grid.toRows)
private def box27034_14_gram375_run0 : Option (Grid 12) := box27034_14_gram375_run0Rows.map Grid.ofRows
private theorem box27034_14_gram375_run0_eq : (box27034_14_gram374_left.bind (run row27034Orientation.signs 18 0x6420429692b3b96342b0b4606340b410b31063103210936421b0b260b160634061406310)) = box27034_14_gram375_run0 := by decide +kernel

private theorem box27034_14_gram375_run : box27034_14_gram374_left.bind (run row27034Orientation.signs 18 0x6420429692b3b96342b0b4606340b410b31063103210936421b0b260b160634061406310) = box27034_14_gram375_run0 :=
  box27034_14_gram375_run0_eq

def box27034_14_gram375 : Tree 12 := .close 18 0x6420429692b3b96342b0b4606340b410b31063103210936421b0b260b160634061406310
private theorem box27034_14_gram375_checked : box27034_14_gram375.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram374_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram375_run (by decide +kernel)

private def box27034_14_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram374_right.bind (run row27034Orientation.signs 10 0x4231b410b310321021b0b1206310b26061406120))).map Grid.toRows)
private def box27034_14_gram376_run0 : Option (Grid 12) := box27034_14_gram376_run0Rows.map Grid.ofRows
private theorem box27034_14_gram376_run0_eq : (box27034_14_gram374_right.bind (run row27034Orientation.signs 10 0x4231b410b310321021b0b1206310b26061406120)) = box27034_14_gram376_run0 := by decide +kernel

private theorem box27034_14_gram376_run : box27034_14_gram374_right.bind (run row27034Orientation.signs 10 0x4231b410b310321021b0b1206310b26061406120) = box27034_14_gram376_run0 :=
  box27034_14_gram376_run0_eq

private def box27034_14_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram376_run0 0 0 4 6 (-96485009565134) false).map Grid.toRows)
private def box27034_14_gram376_left : Option (Grid 12) := box27034_14_gram376_leftRows.map Grid.ofRows
private theorem box27034_14_gram376_left_eq : splitChild? row27034Orientation.signs box27034_14_gram376_run0 0 0 4 6 (-96485009565134) false = box27034_14_gram376_left := by decide +kernel

private def box27034_14_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram376_run0 0 0 4 6 (-96485009565134) true).map Grid.toRows)
private def box27034_14_gram376_right : Option (Grid 12) := box27034_14_gram376_rightRows.map Grid.ofRows
private theorem box27034_14_gram376_right_eq : splitChild? row27034Orientation.signs box27034_14_gram376_run0 0 0 4 6 (-96485009565134) true = box27034_14_gram376_right := by decide +kernel

private def box27034_14_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram376_left.bind (run row27034Orientation.signs 11 0x429692b4b96442312140b420429692b3b96493646340))).map Grid.toRows)
private def box27034_14_gram377_run0 : Option (Grid 12) := box27034_14_gram377_run0Rows.map Grid.ofRows
private theorem box27034_14_gram377_run0_eq : (box27034_14_gram376_left.bind (run row27034Orientation.signs 11 0x429692b4b96442312140b420429692b3b96493646340)) = box27034_14_gram377_run0 := by decide +kernel

private theorem box27034_14_gram377_run : box27034_14_gram376_left.bind (run row27034Orientation.signs 11 0x429692b4b96442312140b420429692b3b96493646340) = box27034_14_gram377_run0 :=
  box27034_14_gram377_run0_eq

def box27034_14_gram377 : Tree 12 := .close 11 0x429692b4b96442312140b420429692b3b96493646340
private theorem box27034_14_gram377_checked : box27034_14_gram377.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram376_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram377_run (by decide +kernel)

private def box27034_14_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram376_right.bind (run row27034Orientation.signs 10 0x429692b342b0b460b410b9649364b16063406140))).map Grid.toRows)
private def box27034_14_gram378_run0 : Option (Grid 12) := box27034_14_gram378_run0Rows.map Grid.ofRows
private theorem box27034_14_gram378_run0_eq : (box27034_14_gram376_right.bind (run row27034Orientation.signs 10 0x429692b342b0b460b410b9649364b16063406140)) = box27034_14_gram378_run0 := by decide +kernel

private theorem box27034_14_gram378_run : box27034_14_gram376_right.bind (run row27034Orientation.signs 10 0x429692b342b0b460b410b9649364b16063406140) = box27034_14_gram378_run0 :=
  box27034_14_gram378_run0_eq

def box27034_14_gram378 : Tree 12 := .close 10 0x429692b342b0b460b410b9649364b16063406140
private theorem box27034_14_gram378_checked : box27034_14_gram378.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram376_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram378_run (by decide +kernel)

def box27034_14_gram376 : Tree 12 := .split 10 0x4231b410b310321021b0b1206310b26061406120 4 6 (-96485009565134) box27034_14_gram377 box27034_14_gram378
private theorem box27034_14_gram376_checked : box27034_14_gram376.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram374_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram376_run box27034_14_gram376_left_eq box27034_14_gram376_right_eq box27034_14_gram377_checked box27034_14_gram378_checked

def box27034_14_gram374 : Tree 12 := .split 5 0x421021b0b260b430b130 0 6 (186760539307031) box27034_14_gram375 box27034_14_gram376
private theorem box27034_14_gram374_checked : box27034_14_gram374.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram368_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram374_run box27034_14_gram374_left_eq box27034_14_gram374_right_eq box27034_14_gram375_checked box27034_14_gram376_checked

def box27034_14_gram368 : Tree 12 := .split 1 0x6140 0 11 (93177851727232) box27034_14_gram369 box27034_14_gram374
private theorem box27034_14_gram368_checked : box27034_14_gram368.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram367_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram368_run box27034_14_gram368_left_eq box27034_14_gram368_right_eq box27034_14_gram369_checked box27034_14_gram374_checked

private theorem box27034_14_gram379_run : box27034_14_gram367_right.bind (run row27034Orientation.signs 0 0x0) = box27034_14_gram367_right :=
  run_from_zero row27034Orientation.signs 0 box27034_14_gram367_right

private def box27034_14_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram367_right 0 0 0 11 (93177851727232) false).map Grid.toRows)
private def box27034_14_gram379_left : Option (Grid 12) := box27034_14_gram379_leftRows.map Grid.ofRows
private theorem box27034_14_gram379_left_eq : splitChild? row27034Orientation.signs box27034_14_gram367_right 0 0 0 11 (93177851727232) false = box27034_14_gram379_left := by decide +kernel

private def box27034_14_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram367_right 0 0 0 11 (93177851727232) true).map Grid.toRows)
private def box27034_14_gram379_right : Option (Grid 12) := box27034_14_gram379_rightRows.map Grid.ofRows
private theorem box27034_14_gram379_right_eq : splitChild? row27034Orientation.signs box27034_14_gram367_right 0 0 0 11 (93177851727232) true = box27034_14_gram379_right := by decide +kernel

private def box27034_14_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram379_left.bind (run row27034Orientation.signs 2 0xb430b310))).map Grid.toRows)
private def box27034_14_gram380_run0 : Option (Grid 12) := box27034_14_gram380_run0Rows.map Grid.ofRows
private theorem box27034_14_gram380_run0_eq : (box27034_14_gram379_left.bind (run row27034Orientation.signs 2 0xb430b310)) = box27034_14_gram380_run0 := by decide +kernel

private theorem box27034_14_gram380_run : box27034_14_gram379_left.bind (run row27034Orientation.signs 2 0xb430b310) = box27034_14_gram380_run0 :=
  box27034_14_gram380_run0_eq

private def box27034_14_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram380_run0 0 0 0 6 (186760539307031) false).map Grid.toRows)
private def box27034_14_gram380_left : Option (Grid 12) := box27034_14_gram380_leftRows.map Grid.ofRows
private theorem box27034_14_gram380_left_eq : splitChild? row27034Orientation.signs box27034_14_gram380_run0 0 0 0 6 (186760539307031) false = box27034_14_gram380_left := by decide +kernel

private def box27034_14_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram380_run0 0 0 0 6 (186760539307031) true).map Grid.toRows)
private def box27034_14_gram380_right : Option (Grid 12) := box27034_14_gram380_rightRows.map Grid.ofRows
private theorem box27034_14_gram380_right_eq : splitChild? row27034Orientation.signs box27034_14_gram380_run0 0 0 0 6 (186760539307031) true = box27034_14_gram380_right := by decide +kernel

private def box27034_14_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram380_left.bind (run row27034Orientation.signs 9 0x4296926464b042b0b460b463b26063406310))).map Grid.toRows)
private def box27034_14_gram381_run0 : Option (Grid 12) := box27034_14_gram381_run0Rows.map Grid.ofRows
private theorem box27034_14_gram381_run0_eq : (box27034_14_gram380_left.bind (run row27034Orientation.signs 9 0x4296926464b042b0b460b463b26063406310)) = box27034_14_gram381_run0 := by decide +kernel

private theorem box27034_14_gram381_run : box27034_14_gram380_left.bind (run row27034Orientation.signs 9 0x4296926464b042b0b460b463b26063406310) = box27034_14_gram381_run0 :=
  box27034_14_gram381_run0_eq

def box27034_14_gram381 : Tree 12 := .close 9 0x4296926464b042b0b460b463b26063406310
private theorem box27034_14_gram381_checked : box27034_14_gram381.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram380_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram381_run (by decide +kernel)

private def box27034_14_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram380_right.bind (run row27034Orientation.signs 8 0x42b0b460b410b16060b2b26061406120))).map Grid.toRows)
private def box27034_14_gram382_run0 : Option (Grid 12) := box27034_14_gram382_run0Rows.map Grid.ofRows
private theorem box27034_14_gram382_run0_eq : (box27034_14_gram380_right.bind (run row27034Orientation.signs 8 0x42b0b460b410b16060b2b26061406120)) = box27034_14_gram382_run0 := by decide +kernel

private theorem box27034_14_gram382_run : box27034_14_gram380_right.bind (run row27034Orientation.signs 8 0x42b0b460b410b16060b2b26061406120) = box27034_14_gram382_run0 :=
  box27034_14_gram382_run0_eq

private def box27034_14_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram382_run0 0 0 4 6 (-51347244694185) false).map Grid.toRows)
private def box27034_14_gram382_left : Option (Grid 12) := box27034_14_gram382_leftRows.map Grid.ofRows
private theorem box27034_14_gram382_left_eq : splitChild? row27034Orientation.signs box27034_14_gram382_run0 0 0 4 6 (-51347244694185) false = box27034_14_gram382_left := by decide +kernel

private def box27034_14_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram382_run0 0 0 4 6 (-51347244694185) true).map Grid.toRows)
private def box27034_14_gram382_right : Option (Grid 12) := box27034_14_gram382_rightRows.map Grid.ofRows
private theorem box27034_14_gram382_right_eq : splitChild? row27034Orientation.signs box27034_14_gram382_run0 0 0 4 6 (-51347244694185) true = box27034_14_gram382_right := by decide +kernel

private def box27034_14_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram382_left.bind (run row27034Orientation.signs 2 0x42969264))).map Grid.toRows)
private def box27034_14_gram383_run0 : Option (Grid 12) := box27034_14_gram383_run0Rows.map Grid.ofRows
private theorem box27034_14_gram383_run0_eq : (box27034_14_gram382_left.bind (run row27034Orientation.signs 2 0x42969264)) = box27034_14_gram383_run0 := by decide +kernel

private theorem box27034_14_gram383_run : box27034_14_gram382_left.bind (run row27034Orientation.signs 2 0x42969264) = box27034_14_gram383_run0 :=
  box27034_14_gram383_run0_eq

def box27034_14_gram383 : Tree 12 := .close 2 0x42969264
private theorem box27034_14_gram383_checked : box27034_14_gram383.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram382_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram383_run (by decide +kernel)

private def box27034_14_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram382_right.bind (run row27034Orientation.signs 4 0x6420429642b0b460))).map Grid.toRows)
private def box27034_14_gram384_run0 : Option (Grid 12) := box27034_14_gram384_run0Rows.map Grid.ofRows
private theorem box27034_14_gram384_run0_eq : (box27034_14_gram382_right.bind (run row27034Orientation.signs 4 0x6420429642b0b460)) = box27034_14_gram384_run0 := by decide +kernel

private theorem box27034_14_gram384_run : box27034_14_gram382_right.bind (run row27034Orientation.signs 4 0x6420429642b0b460) = box27034_14_gram384_run0 :=
  box27034_14_gram384_run0_eq

def box27034_14_gram384 : Tree 12 := .close 4 0x6420429642b0b460
private theorem box27034_14_gram384_checked : box27034_14_gram384.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram382_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram384_run (by decide +kernel)

def box27034_14_gram382 : Tree 12 := .split 8 0x42b0b460b410b16060b2b26061406120 4 6 (-51347244694185) box27034_14_gram383 box27034_14_gram384
private theorem box27034_14_gram382_checked : box27034_14_gram382.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram380_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram382_run box27034_14_gram382_left_eq box27034_14_gram382_right_eq box27034_14_gram383_checked box27034_14_gram384_checked

def box27034_14_gram380 : Tree 12 := .split 2 0xb430b310 0 6 (186760539307031) box27034_14_gram381 box27034_14_gram382
private theorem box27034_14_gram380_checked : box27034_14_gram380.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram379_left = true :=
  Tree.checkToFrom_split_eq box27034_14_gram380_run box27034_14_gram380_left_eq box27034_14_gram380_right_eq box27034_14_gram381_checked box27034_14_gram382_checked

private def box27034_14_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram379_right.bind (run row27034Orientation.signs 5 0x4231421021b0b260b430))).map Grid.toRows)
private def box27034_14_gram385_run0 : Option (Grid 12) := box27034_14_gram385_run0Rows.map Grid.ofRows
private theorem box27034_14_gram385_run0_eq : (box27034_14_gram379_right.bind (run row27034Orientation.signs 5 0x4231421021b0b260b430)) = box27034_14_gram385_run0 := by decide +kernel

private theorem box27034_14_gram385_run : box27034_14_gram379_right.bind (run row27034Orientation.signs 5 0x4231421021b0b260b430) = box27034_14_gram385_run0 :=
  box27034_14_gram385_run0_eq

private def box27034_14_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram385_run0 0 0 0 6 (186760539307031) false).map Grid.toRows)
private def box27034_14_gram385_left : Option (Grid 12) := box27034_14_gram385_leftRows.map Grid.ofRows
private theorem box27034_14_gram385_left_eq : splitChild? row27034Orientation.signs box27034_14_gram385_run0 0 0 0 6 (186760539307031) false = box27034_14_gram385_left := by decide +kernel

private def box27034_14_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram385_run0 0 0 0 6 (186760539307031) true).map Grid.toRows)
private def box27034_14_gram385_right : Option (Grid 12) := box27034_14_gram385_rightRows.map Grid.ofRows
private theorem box27034_14_gram385_right_eq : splitChild? row27034Orientation.signs box27034_14_gram385_run0 0 0 0 6 (186760539307031) true = box27034_14_gram385_right := by decide +kernel

private def box27034_14_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram385_left.bind (run row27034Orientation.signs 5 0x604242b0b460b2604260))).map Grid.toRows)
private def box27034_14_gram386_run0 : Option (Grid 12) := box27034_14_gram386_run0Rows.map Grid.ofRows
private theorem box27034_14_gram386_run0_eq : (box27034_14_gram385_left.bind (run row27034Orientation.signs 5 0x604242b0b460b2604260)) = box27034_14_gram386_run0 := by decide +kernel

private theorem box27034_14_gram386_run : box27034_14_gram385_left.bind (run row27034Orientation.signs 5 0x604242b0b460b2604260) = box27034_14_gram386_run0 :=
  box27034_14_gram386_run0_eq

def box27034_14_gram386 : Tree 12 := .close 5 0x604242b0b460b2604260
private theorem box27034_14_gram386_checked : box27034_14_gram386.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram385_left = true :=
  Tree.checkToFrom_close_eq box27034_14_gram386_run (by decide +kernel)

private def box27034_14_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram385_right.bind (run row27034Orientation.signs 10 0x64204296926464b042b0b460b410b16061406120))).map Grid.toRows)
private def box27034_14_gram387_run0 : Option (Grid 12) := box27034_14_gram387_run0Rows.map Grid.ofRows
private theorem box27034_14_gram387_run0_eq : (box27034_14_gram385_right.bind (run row27034Orientation.signs 10 0x64204296926464b042b0b460b410b16061406120)) = box27034_14_gram387_run0 := by decide +kernel

private theorem box27034_14_gram387_run : box27034_14_gram385_right.bind (run row27034Orientation.signs 10 0x64204296926464b042b0b460b410b16061406120) = box27034_14_gram387_run0 :=
  box27034_14_gram387_run0_eq

def box27034_14_gram387 : Tree 12 := .close 10 0x64204296926464b042b0b460b410b16061406120
private theorem box27034_14_gram387_checked : box27034_14_gram387.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram385_right = true :=
  Tree.checkToFrom_close_eq box27034_14_gram387_run (by decide +kernel)

def box27034_14_gram385 : Tree 12 := .split 5 0x4231421021b0b260b430 0 6 (186760539307031) box27034_14_gram386 box27034_14_gram387
private theorem box27034_14_gram385_checked : box27034_14_gram385.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram379_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram385_run box27034_14_gram385_left_eq box27034_14_gram385_right_eq box27034_14_gram386_checked box27034_14_gram387_checked

def box27034_14_gram379 : Tree 12 := .split 0 0x0 0 11 (93177851727232) box27034_14_gram380 box27034_14_gram385
private theorem box27034_14_gram379_checked : box27034_14_gram379.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram367_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram379_run box27034_14_gram379_left_eq box27034_14_gram379_right_eq box27034_14_gram380_checked box27034_14_gram385_checked

def box27034_14_gram367 : Tree 12 := .split 1 0x6120 4 6 (-73916127129659) box27034_14_gram368 box27034_14_gram379
private theorem box27034_14_gram367_checked : box27034_14_gram367.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram353_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram367_run box27034_14_gram367_left_eq box27034_14_gram367_right_eq box27034_14_gram368_checked box27034_14_gram379_checked

def box27034_14_gram353 : Tree 12 := .split 0 0x0 0 6 (164191656871557) box27034_14_gram354 box27034_14_gram367
private theorem box27034_14_gram353_checked : box27034_14_gram353.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram325_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram353_run box27034_14_gram353_left_eq box27034_14_gram353_right_eq box27034_14_gram354_checked box27034_14_gram367_checked

def box27034_14_gram325 : Tree 12 := .split 0 0x0 0 11 (69947537724178) box27034_14_gram326 box27034_14_gram353
theorem box27034_14_gram325_checked : box27034_14_gram325.checkToFrom row27034Orientation.signs (fun _ => false) box27034_14_gram247_right = true :=
  Tree.checkToFrom_split_eq box27034_14_gram325_run box27034_14_gram325_left_eq box27034_14_gram325_right_eq box27034_14_gram326_checked box27034_14_gram353_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
