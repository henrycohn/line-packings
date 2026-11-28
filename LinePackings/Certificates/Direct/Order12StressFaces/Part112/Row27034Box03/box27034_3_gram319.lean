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
private def box27034_3_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram318_left.bind (run row27034Orientation.signs 1 0x6320))).map Grid.toRows)
private def box27034_3_gram319_run0 : Option (Grid 12) := box27034_3_gram319_run0Rows.map Grid.ofRows
private theorem box27034_3_gram319_run0_eq : (box27034_3_gram318_left.bind (run row27034Orientation.signs 1 0x6320)) = box27034_3_gram319_run0 := by decide +kernel

private theorem box27034_3_gram319_run : box27034_3_gram318_left.bind (run row27034Orientation.signs 1 0x6320) = box27034_3_gram319_run0 :=
  box27034_3_gram319_run0_eq

private def box27034_3_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram319_run0 0 0 4 6 (-111046945961444) false).map Grid.toRows)
private def box27034_3_gram319_left : Option (Grid 12) := box27034_3_gram319_leftRows.map Grid.ofRows
private theorem box27034_3_gram319_left_eq : splitChild? row27034Orientation.signs box27034_3_gram319_run0 0 0 4 6 (-111046945961444) false = box27034_3_gram319_left := by decide +kernel

private def box27034_3_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram319_run0 0 0 4 6 (-111046945961444) true).map Grid.toRows)
private def box27034_3_gram319_right : Option (Grid 12) := box27034_3_gram319_rightRows.map Grid.ofRows
private theorem box27034_3_gram319_right_eq : splitChild? row27034Orientation.signs box27034_3_gram319_run0 0 0 4 6 (-111046945961444) true = box27034_3_gram319_right := by decide +kernel

private theorem box27034_3_gram320_run : box27034_3_gram319_left.bind (run row27034Orientation.signs 0 0x0) = box27034_3_gram319_left :=
  run_from_zero row27034Orientation.signs 0 box27034_3_gram319_left

private def box27034_3_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram319_left 0 0 0 11 (157668142971433) false).map Grid.toRows)
private def box27034_3_gram320_left : Option (Grid 12) := box27034_3_gram320_leftRows.map Grid.ofRows
private theorem box27034_3_gram320_left_eq : splitChild? row27034Orientation.signs box27034_3_gram319_left 0 0 0 11 (157668142971433) false = box27034_3_gram320_left := by decide +kernel

private def box27034_3_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram319_left 0 0 0 11 (157668142971433) true).map Grid.toRows)
private def box27034_3_gram320_right : Option (Grid 12) := box27034_3_gram320_rightRows.map Grid.ofRows
private theorem box27034_3_gram320_right_eq : splitChild? row27034Orientation.signs box27034_3_gram319_left 0 0 0 11 (157668142971433) true = box27034_3_gram320_right := by decide +kernel

private theorem box27034_3_gram321_run : box27034_3_gram320_left.bind (run row27034Orientation.signs 0 0x0) = box27034_3_gram320_left :=
  run_from_zero row27034Orientation.signs 0 box27034_3_gram320_left

private def box27034_3_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram320_left 0 0 0 6 (63937605559042) false).map Grid.toRows)
private def box27034_3_gram321_left : Option (Grid 12) := box27034_3_gram321_leftRows.map Grid.ofRows
private theorem box27034_3_gram321_left_eq : splitChild? row27034Orientation.signs box27034_3_gram320_left 0 0 0 6 (63937605559042) false = box27034_3_gram321_left := by decide +kernel

private def box27034_3_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram320_left 0 0 0 6 (63937605559042) true).map Grid.toRows)
private def box27034_3_gram321_right : Option (Grid 12) := box27034_3_gram321_rightRows.map Grid.ofRows
private theorem box27034_3_gram321_right_eq : splitChild? row27034Orientation.signs box27034_3_gram320_left 0 0 0 6 (63937605559042) true = box27034_3_gram321_right := by decide +kernel

private theorem box27034_3_gram322_run : box27034_3_gram321_left.bind (run row27034Orientation.signs 0 0x0) = box27034_3_gram321_left :=
  run_from_zero row27034Orientation.signs 0 box27034_3_gram321_left

private def box27034_3_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram321_left 0 0 4 6 (-158156286363845) false).map Grid.toRows)
private def box27034_3_gram322_left : Option (Grid 12) := box27034_3_gram322_leftRows.map Grid.ofRows
private theorem box27034_3_gram322_left_eq : splitChild? row27034Orientation.signs box27034_3_gram321_left 0 0 4 6 (-158156286363845) false = box27034_3_gram322_left := by decide +kernel

private def box27034_3_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram321_left 0 0 4 6 (-158156286363845) true).map Grid.toRows)
private def box27034_3_gram322_right : Option (Grid 12) := box27034_3_gram322_rightRows.map Grid.ofRows
private theorem box27034_3_gram322_right_eq : splitChild? row27034Orientation.signs box27034_3_gram321_left 0 0 4 6 (-158156286363845) true = box27034_3_gram322_right := by decide +kernel

private def box27034_3_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram322_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_3_gram323_run0 : Option (Grid 12) := box27034_3_gram323_run0Rows.map Grid.ofRows
private theorem box27034_3_gram323_run0_eq : (box27034_3_gram322_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_3_gram323_run0 := by decide +kernel

private theorem box27034_3_gram323_run : box27034_3_gram322_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_3_gram323_run0 :=
  box27034_3_gram323_run0_eq

private def box27034_3_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram323_run0 0 0 0 11 (133869401074027) false).map Grid.toRows)
private def box27034_3_gram323_left : Option (Grid 12) := box27034_3_gram323_leftRows.map Grid.ofRows
private theorem box27034_3_gram323_left_eq : splitChild? row27034Orientation.signs box27034_3_gram323_run0 0 0 0 11 (133869401074027) false = box27034_3_gram323_left := by decide +kernel

private def box27034_3_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram323_run0 0 0 0 11 (133869401074027) true).map Grid.toRows)
private def box27034_3_gram323_right : Option (Grid 12) := box27034_3_gram323_rightRows.map Grid.ofRows
private theorem box27034_3_gram323_right_eq : splitChild? row27034Orientation.signs box27034_3_gram323_run0 0 0 0 11 (133869401074027) true = box27034_3_gram323_right := by decide +kernel

private def box27034_3_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram323_left.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_3_gram324_run0 : Option (Grid 12) := box27034_3_gram324_run0Rows.map Grid.ofRows
private theorem box27034_3_gram324_run0_eq : (box27034_3_gram323_left.bind (run row27034Orientation.signs 1 0xb310)) = box27034_3_gram324_run0 := by decide +kernel

private theorem box27034_3_gram324_run : box27034_3_gram323_left.bind (run row27034Orientation.signs 1 0xb310) = box27034_3_gram324_run0 :=
  box27034_3_gram324_run0_eq

private def box27034_3_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram324_run0 0 0 0 6 (40382935357842) false).map Grid.toRows)
private def box27034_3_gram324_left : Option (Grid 12) := box27034_3_gram324_leftRows.map Grid.ofRows
private theorem box27034_3_gram324_left_eq : splitChild? row27034Orientation.signs box27034_3_gram324_run0 0 0 0 6 (40382935357842) false = box27034_3_gram324_left := by decide +kernel

private def box27034_3_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram324_run0 0 0 0 6 (40382935357842) true).map Grid.toRows)
private def box27034_3_gram324_right : Option (Grid 12) := box27034_3_gram324_rightRows.map Grid.ofRows
private theorem box27034_3_gram324_right_eq : splitChild? row27034Orientation.signs box27034_3_gram324_run0 0 0 0 6 (40382935357842) true = box27034_3_gram324_right := by decide +kernel

private def box27034_3_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram324_left.bind (run row27034Orientation.signs 6 0x904365b090b650b6936465b0))).map Grid.toRows)
private def box27034_3_gram325_run0 : Option (Grid 12) := box27034_3_gram325_run0Rows.map Grid.ofRows
private theorem box27034_3_gram325_run0_eq : (box27034_3_gram324_left.bind (run row27034Orientation.signs 6 0x904365b090b650b6936465b0)) = box27034_3_gram325_run0 := by decide +kernel

private theorem box27034_3_gram325_run : box27034_3_gram324_left.bind (run row27034Orientation.signs 6 0x904365b090b650b6936465b0) = box27034_3_gram325_run0 :=
  box27034_3_gram325_run0_eq

private def box27034_3_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram325_run0 0 0 4 6 (-181710956565045) false).map Grid.toRows)
private def box27034_3_gram325_left : Option (Grid 12) := box27034_3_gram325_leftRows.map Grid.ofRows
private theorem box27034_3_gram325_left_eq : splitChild? row27034Orientation.signs box27034_3_gram325_run0 0 0 4 6 (-181710956565045) false = box27034_3_gram325_left := by decide +kernel

private def box27034_3_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram325_run0 0 0 4 6 (-181710956565045) true).map Grid.toRows)
private def box27034_3_gram325_right : Option (Grid 12) := box27034_3_gram325_rightRows.map Grid.ofRows
private theorem box27034_3_gram325_right_eq : splitChild? row27034Orientation.signs box27034_3_gram325_run0 0 0 4 6 (-181710956565045) true = box27034_3_gram325_right := by decide +kernel

private def box27034_3_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram325_left.bind (run row27034Orientation.signs 7 0x9031936063409140639493649064))).map Grid.toRows)
private def box27034_3_gram326_run0 : Option (Grid 12) := box27034_3_gram326_run0Rows.map Grid.ofRows
private theorem box27034_3_gram326_run0_eq : (box27034_3_gram325_left.bind (run row27034Orientation.signs 7 0x9031936063409140639493649064)) = box27034_3_gram326_run0 := by decide +kernel

private theorem box27034_3_gram326_run : box27034_3_gram325_left.bind (run row27034Orientation.signs 7 0x9031936063409140639493649064) = box27034_3_gram326_run0 :=
  box27034_3_gram326_run0_eq

def box27034_3_gram326 : Tree 12 := .close 7 0x9031936063409140639493649064
private theorem box27034_3_gram326_checked : box27034_3_gram326.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram325_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram326_run (by decide +kernel)

private def box27034_3_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram325_right.bind (run row27034Orientation.signs 5 0xb543534154b0b4605460))).map Grid.toRows)
private def box27034_3_gram327_run0 : Option (Grid 12) := box27034_3_gram327_run0Rows.map Grid.ofRows
private theorem box27034_3_gram327_run0_eq : (box27034_3_gram325_right.bind (run row27034Orientation.signs 5 0xb543534154b0b4605460)) = box27034_3_gram327_run0 := by decide +kernel

private theorem box27034_3_gram327_run : box27034_3_gram325_right.bind (run row27034Orientation.signs 5 0xb543534154b0b4605460) = box27034_3_gram327_run0 :=
  box27034_3_gram327_run0_eq

def box27034_3_gram327 : Tree 12 := .close 5 0xb543534154b0b4605460
private theorem box27034_3_gram327_checked : box27034_3_gram327.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram325_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram327_run (by decide +kernel)

def box27034_3_gram325 : Tree 12 := .split 6 0x904365b090b650b6936465b0 4 6 (-181710956565045) box27034_3_gram326 box27034_3_gram327
private theorem box27034_3_gram325_checked : box27034_3_gram325.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram324_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram325_run box27034_3_gram325_left_eq box27034_3_gram325_right_eq box27034_3_gram326_checked box27034_3_gram327_checked

private def box27034_3_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram324_right.bind (run row27034Orientation.signs 18 0xb16561b021b0b16561b0b16561b0b16561b0b16561b0b16565b050b665b061b042b6b260))).map Grid.toRows)
private def box27034_3_gram328_run0 : Option (Grid 12) := box27034_3_gram328_run0Rows.map Grid.ofRows
private theorem box27034_3_gram328_run0_eq : (box27034_3_gram324_right.bind (run row27034Orientation.signs 18 0xb16561b021b0b16561b0b16561b0b16561b0b16561b0b16565b050b665b061b042b6b260)) = box27034_3_gram328_run0 := by decide +kernel

private theorem box27034_3_gram328_run : box27034_3_gram324_right.bind (run row27034Orientation.signs 18 0xb16561b021b0b16561b0b16561b0b16561b0b16561b0b16565b050b665b061b042b6b260) = box27034_3_gram328_run0 :=
  box27034_3_gram328_run0_eq

private def box27034_3_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram328_run0 0 0 4 6 (-181710956565045) false).map Grid.toRows)
private def box27034_3_gram328_left : Option (Grid 12) := box27034_3_gram328_leftRows.map Grid.ofRows
private theorem box27034_3_gram328_left_eq : splitChild? row27034Orientation.signs box27034_3_gram328_run0 0 0 4 6 (-181710956565045) false = box27034_3_gram328_left := by decide +kernel

private def box27034_3_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram328_run0 0 0 4 6 (-181710956565045) true).map Grid.toRows)
private def box27034_3_gram328_right : Option (Grid 12) := box27034_3_gram328_rightRows.map Grid.ofRows
private theorem box27034_3_gram328_right_eq : splitChild? row27034Orientation.signs box27034_3_gram328_run0 0 0 4 6 (-181710956565045) true = box27034_3_gram328_right := by decide +kernel

private def box27034_3_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram328_left.bind (run row27034Orientation.signs 11 0x4231426032606340214042b6b4966394423121b03210))).map Grid.toRows)
private def box27034_3_gram329_run0 : Option (Grid 12) := box27034_3_gram329_run0Rows.map Grid.ofRows
private theorem box27034_3_gram329_run0_eq : (box27034_3_gram328_left.bind (run row27034Orientation.signs 11 0x4231426032606340214042b6b4966394423121b03210)) = box27034_3_gram329_run0 := by decide +kernel

private theorem box27034_3_gram329_run : box27034_3_gram328_left.bind (run row27034Orientation.signs 11 0x4231426032606340214042b6b4966394423121b03210) = box27034_3_gram329_run0 :=
  box27034_3_gram329_run0_eq

def box27034_3_gram329 : Tree 12 := .close 11 0x4231426032606340214042b6b4966394423121b03210
private theorem box27034_3_gram329_checked : box27034_3_gram329.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram328_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram329_run (by decide +kernel)

private def box27034_3_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram328_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_3_gram330_run0 : Option (Grid 12) := box27034_3_gram330_run0Rows.map Grid.ofRows
private theorem box27034_3_gram330_run0_eq : (box27034_3_gram328_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_3_gram330_run0 := by decide +kernel

private theorem box27034_3_gram330_run : box27034_3_gram328_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_3_gram330_run0 :=
  box27034_3_gram330_run0_eq

def box27034_3_gram330 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_3_gram330_checked : box27034_3_gram330.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram328_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram330_run (by decide +kernel)

def box27034_3_gram328 : Tree 12 := .split 18 0xb16561b021b0b16561b0b16561b0b16561b0b16561b0b16565b050b665b061b042b6b260 4 6 (-181710956565045) box27034_3_gram329 box27034_3_gram330
private theorem box27034_3_gram328_checked : box27034_3_gram328.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram324_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram328_run box27034_3_gram328_left_eq box27034_3_gram328_right_eq box27034_3_gram329_checked box27034_3_gram330_checked

def box27034_3_gram324 : Tree 12 := .split 1 0xb310 0 6 (40382935357842) box27034_3_gram325 box27034_3_gram328
private theorem box27034_3_gram324_checked : box27034_3_gram324.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram323_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram324_run box27034_3_gram324_left_eq box27034_3_gram324_right_eq box27034_3_gram325_checked box27034_3_gram328_checked

private def box27034_3_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram323_right.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_3_gram331_run0 : Option (Grid 12) := box27034_3_gram331_run0Rows.map Grid.ofRows
private theorem box27034_3_gram331_run0_eq : (box27034_3_gram323_right.bind (run row27034Orientation.signs 1 0xb310)) = box27034_3_gram331_run0 := by decide +kernel

private theorem box27034_3_gram331_run : box27034_3_gram323_right.bind (run row27034Orientation.signs 1 0xb310) = box27034_3_gram331_run0 :=
  box27034_3_gram331_run0_eq

private def box27034_3_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram331_run0 0 0 0 6 (40382935357842) false).map Grid.toRows)
private def box27034_3_gram331_left : Option (Grid 12) := box27034_3_gram331_leftRows.map Grid.ofRows
private theorem box27034_3_gram331_left_eq : splitChild? row27034Orientation.signs box27034_3_gram331_run0 0 0 0 6 (40382935357842) false = box27034_3_gram331_left := by decide +kernel

private def box27034_3_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram331_run0 0 0 0 6 (40382935357842) true).map Grid.toRows)
private def box27034_3_gram331_right : Option (Grid 12) := box27034_3_gram331_rightRows.map Grid.ofRows
private theorem box27034_3_gram331_right_eq : splitChild? row27034Orientation.signs box27034_3_gram331_run0 0 0 0 6 (40382935357842) true = box27034_3_gram331_right := by decide +kernel

private def box27034_3_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram331_left.bind (run row27034Orientation.signs 11 0x50b665b050b69043906265b092b650b6936465b0b260))).map Grid.toRows)
private def box27034_3_gram332_run0 : Option (Grid 12) := box27034_3_gram332_run0Rows.map Grid.ofRows
private theorem box27034_3_gram332_run0_eq : (box27034_3_gram331_left.bind (run row27034Orientation.signs 11 0x50b665b050b69043906265b092b650b6936465b0b260)) = box27034_3_gram332_run0 := by decide +kernel

private theorem box27034_3_gram332_run : box27034_3_gram331_left.bind (run row27034Orientation.signs 11 0x50b665b050b69043906265b092b650b6936465b0b260) = box27034_3_gram332_run0 :=
  box27034_3_gram332_run0_eq

private def box27034_3_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram332_run0 0 0 4 6 (-181710956565045) false).map Grid.toRows)
private def box27034_3_gram332_left : Option (Grid 12) := box27034_3_gram332_leftRows.map Grid.ofRows
private theorem box27034_3_gram332_left_eq : splitChild? row27034Orientation.signs box27034_3_gram332_run0 0 0 4 6 (-181710956565045) false = box27034_3_gram332_left := by decide +kernel

private def box27034_3_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram332_run0 0 0 4 6 (-181710956565045) true).map Grid.toRows)
private def box27034_3_gram332_right : Option (Grid 12) := box27034_3_gram332_rightRows.map Grid.ofRows
private theorem box27034_3_gram332_right_eq : splitChild? row27034Orientation.signs box27034_3_gram332_run0 0 0 4 6 (-181710956565045) true = box27034_3_gram332_right := by decide +kernel

private def box27034_3_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram332_left.bind (run row27034Orientation.signs 7 0x9031936063409140639493649064))).map Grid.toRows)
private def box27034_3_gram333_run0 : Option (Grid 12) := box27034_3_gram333_run0Rows.map Grid.ofRows
private theorem box27034_3_gram333_run0_eq : (box27034_3_gram332_left.bind (run row27034Orientation.signs 7 0x9031936063409140639493649064)) = box27034_3_gram333_run0 := by decide +kernel

private theorem box27034_3_gram333_run : box27034_3_gram332_left.bind (run row27034Orientation.signs 7 0x9031936063409140639493649064) = box27034_3_gram333_run0 :=
  box27034_3_gram333_run0_eq

def box27034_3_gram333 : Tree 12 := .close 7 0x9031936063409140639493649064
private theorem box27034_3_gram333_checked : box27034_3_gram333.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram332_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram333_run (by decide +kernel)

private def box27034_3_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram332_right.bind (run row27034Orientation.signs 6 0x6054504165b054b0b4605460))).map Grid.toRows)
private def box27034_3_gram334_run0 : Option (Grid 12) := box27034_3_gram334_run0Rows.map Grid.ofRows
private theorem box27034_3_gram334_run0_eq : (box27034_3_gram332_right.bind (run row27034Orientation.signs 6 0x6054504165b054b0b4605460)) = box27034_3_gram334_run0 := by decide +kernel

private theorem box27034_3_gram334_run : box27034_3_gram332_right.bind (run row27034Orientation.signs 6 0x6054504165b054b0b4605460) = box27034_3_gram334_run0 :=
  box27034_3_gram334_run0_eq

def box27034_3_gram334 : Tree 12 := .close 6 0x6054504165b054b0b4605460
private theorem box27034_3_gram334_checked : box27034_3_gram334.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram332_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram334_run (by decide +kernel)

def box27034_3_gram332 : Tree 12 := .split 11 0x50b665b050b69043906265b092b650b6936465b0b260 4 6 (-181710956565045) box27034_3_gram333 box27034_3_gram334
private theorem box27034_3_gram332_checked : box27034_3_gram332.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram331_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram332_run box27034_3_gram332_left_eq box27034_3_gram332_right_eq box27034_3_gram333_checked box27034_3_gram334_checked

private def box27034_3_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram331_right.bind (run row27034Orientation.signs 6 0x9043906292b69364b2606340))).map Grid.toRows)
private def box27034_3_gram335_run0 : Option (Grid 12) := box27034_3_gram335_run0Rows.map Grid.ofRows
private theorem box27034_3_gram335_run0_eq : (box27034_3_gram331_right.bind (run row27034Orientation.signs 6 0x9043906292b69364b2606340)) = box27034_3_gram335_run0 := by decide +kernel

private theorem box27034_3_gram335_run : box27034_3_gram331_right.bind (run row27034Orientation.signs 6 0x9043906292b69364b2606340) = box27034_3_gram335_run0 :=
  box27034_3_gram335_run0_eq

private def box27034_3_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram335_run0 0 0 4 6 (-181710956565045) false).map Grid.toRows)
private def box27034_3_gram335_left : Option (Grid 12) := box27034_3_gram335_leftRows.map Grid.ofRows
private theorem box27034_3_gram335_left_eq : splitChild? row27034Orientation.signs box27034_3_gram335_run0 0 0 4 6 (-181710956565045) false = box27034_3_gram335_left := by decide +kernel

private def box27034_3_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram335_run0 0 0 4 6 (-181710956565045) true).map Grid.toRows)
private def box27034_3_gram335_right : Option (Grid 12) := box27034_3_gram335_rightRows.map Grid.ofRows
private theorem box27034_3_gram335_right_eq : splitChild? row27034Orientation.signs box27034_3_gram335_run0 0 0 4 6 (-181710956565045) true = box27034_3_gram335_right := by decide +kernel

private def box27034_3_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram335_left.bind (run row27034Orientation.signs 6 0x903193606340914063949064))).map Grid.toRows)
private def box27034_3_gram336_run0 : Option (Grid 12) := box27034_3_gram336_run0Rows.map Grid.ofRows
private theorem box27034_3_gram336_run0_eq : (box27034_3_gram335_left.bind (run row27034Orientation.signs 6 0x903193606340914063949064)) = box27034_3_gram336_run0 := by decide +kernel

private theorem box27034_3_gram336_run : box27034_3_gram335_left.bind (run row27034Orientation.signs 6 0x903193606340914063949064) = box27034_3_gram336_run0 :=
  box27034_3_gram336_run0_eq

def box27034_3_gram336 : Tree 12 := .close 6 0x903193606340914063949064
private theorem box27034_3_gram336_checked : box27034_3_gram336.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram335_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram336_run (by decide +kernel)

private def box27034_3_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram335_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_3_gram337_run0 : Option (Grid 12) := box27034_3_gram337_run0Rows.map Grid.ofRows
private theorem box27034_3_gram337_run0_eq : (box27034_3_gram335_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_3_gram337_run0 := by decide +kernel

private theorem box27034_3_gram337_run : box27034_3_gram335_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_3_gram337_run0 :=
  box27034_3_gram337_run0_eq

def box27034_3_gram337 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_3_gram337_checked : box27034_3_gram337.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram335_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram337_run (by decide +kernel)

def box27034_3_gram335 : Tree 12 := .split 6 0x9043906292b69364b2606340 4 6 (-181710956565045) box27034_3_gram336 box27034_3_gram337
private theorem box27034_3_gram335_checked : box27034_3_gram335.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram331_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram335_run box27034_3_gram335_left_eq box27034_3_gram335_right_eq box27034_3_gram336_checked box27034_3_gram337_checked

def box27034_3_gram331 : Tree 12 := .split 1 0xb310 0 6 (40382935357842) box27034_3_gram332 box27034_3_gram335
private theorem box27034_3_gram331_checked : box27034_3_gram331.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram323_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram331_run box27034_3_gram331_left_eq box27034_3_gram331_right_eq box27034_3_gram332_checked box27034_3_gram335_checked

def box27034_3_gram323 : Tree 12 := .split 2 0xb4966394 0 11 (133869401074027) box27034_3_gram324 box27034_3_gram331
private theorem box27034_3_gram323_checked : box27034_3_gram323.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram322_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram323_run box27034_3_gram323_left_eq box27034_3_gram323_right_eq box27034_3_gram324_checked box27034_3_gram331_checked

private def box27034_3_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram322_right.bind (run row27034Orientation.signs 1 0x4260))).map Grid.toRows)
private def box27034_3_gram338_run0 : Option (Grid 12) := box27034_3_gram338_run0Rows.map Grid.ofRows
private theorem box27034_3_gram338_run0_eq : (box27034_3_gram322_right.bind (run row27034Orientation.signs 1 0x4260)) = box27034_3_gram338_run0 := by decide +kernel

private theorem box27034_3_gram338_run : box27034_3_gram322_right.bind (run row27034Orientation.signs 1 0x4260) = box27034_3_gram338_run0 :=
  box27034_3_gram338_run0_eq

private def box27034_3_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram338_run0 0 0 0 11 (133869401074027) false).map Grid.toRows)
private def box27034_3_gram338_left : Option (Grid 12) := box27034_3_gram338_leftRows.map Grid.ofRows
private theorem box27034_3_gram338_left_eq : splitChild? row27034Orientation.signs box27034_3_gram338_run0 0 0 0 11 (133869401074027) false = box27034_3_gram338_left := by decide +kernel

private def box27034_3_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram338_run0 0 0 0 11 (133869401074027) true).map Grid.toRows)
private def box27034_3_gram338_right : Option (Grid 12) := box27034_3_gram338_rightRows.map Grid.ofRows
private theorem box27034_3_gram338_right_eq : splitChild? row27034Orientation.signs box27034_3_gram338_run0 0 0 0 11 (133869401074027) true = box27034_3_gram338_right := by decide +kernel

private def box27034_3_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram338_left.bind (run row27034Orientation.signs 6 0x65b050b665b0b260b430b310))).map Grid.toRows)
private def box27034_3_gram339_run0 : Option (Grid 12) := box27034_3_gram339_run0Rows.map Grid.ofRows
private theorem box27034_3_gram339_run0_eq : (box27034_3_gram338_left.bind (run row27034Orientation.signs 6 0x65b050b665b0b260b430b310)) = box27034_3_gram339_run0 := by decide +kernel

private theorem box27034_3_gram339_run : box27034_3_gram338_left.bind (run row27034Orientation.signs 6 0x65b050b665b0b260b430b310) = box27034_3_gram339_run0 :=
  box27034_3_gram339_run0_eq

private def box27034_3_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram339_run0 0 0 4 6 (-134601616162645) false).map Grid.toRows)
private def box27034_3_gram339_left : Option (Grid 12) := box27034_3_gram339_leftRows.map Grid.ofRows
private theorem box27034_3_gram339_left_eq : splitChild? row27034Orientation.signs box27034_3_gram339_run0 0 0 4 6 (-134601616162645) false = box27034_3_gram339_left := by decide +kernel

private def box27034_3_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram339_run0 0 0 4 6 (-134601616162645) true).map Grid.toRows)
private def box27034_3_gram339_right : Option (Grid 12) := box27034_3_gram339_rightRows.map Grid.ofRows
private theorem box27034_3_gram339_right_eq : splitChild? row27034Orientation.signs box27034_3_gram339_run0 0 0 4 6 (-134601616162645) true = box27034_3_gram339_right := by decide +kernel

private def box27034_3_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram339_left.bind (run row27034Orientation.signs 12 0x631063b4b364614361b0b460b140b42042b6b49663946340))).map Grid.toRows)
private def box27034_3_gram340_run0 : Option (Grid 12) := box27034_3_gram340_run0Rows.map Grid.ofRows
private theorem box27034_3_gram340_run0_eq : (box27034_3_gram339_left.bind (run row27034Orientation.signs 12 0x631063b4b364614361b0b460b140b42042b6b49663946340)) = box27034_3_gram340_run0 := by decide +kernel

private theorem box27034_3_gram340_run : box27034_3_gram339_left.bind (run row27034Orientation.signs 12 0x631063b4b364614361b0b460b140b42042b6b49663946340) = box27034_3_gram340_run0 :=
  box27034_3_gram340_run0_eq

def box27034_3_gram340 : Tree 12 := .close 12 0x631063b4b364614361b0b460b140b42042b6b49663946340
private theorem box27034_3_gram340_checked : box27034_3_gram340.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram339_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram340_run (by decide +kernel)

private def box27034_3_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram339_right.bind (run row27034Orientation.signs 5 0x6054504154b0b4605460))).map Grid.toRows)
private def box27034_3_gram341_run0 : Option (Grid 12) := box27034_3_gram341_run0Rows.map Grid.ofRows
private theorem box27034_3_gram341_run0_eq : (box27034_3_gram339_right.bind (run row27034Orientation.signs 5 0x6054504154b0b4605460)) = box27034_3_gram341_run0 := by decide +kernel

private theorem box27034_3_gram341_run : box27034_3_gram339_right.bind (run row27034Orientation.signs 5 0x6054504154b0b4605460) = box27034_3_gram341_run0 :=
  box27034_3_gram341_run0_eq

def box27034_3_gram341 : Tree 12 := .close 5 0x6054504154b0b4605460
private theorem box27034_3_gram341_checked : box27034_3_gram341.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram339_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram341_run (by decide +kernel)

def box27034_3_gram339 : Tree 12 := .split 6 0x65b050b665b0b260b430b310 4 6 (-134601616162645) box27034_3_gram340 box27034_3_gram341
private theorem box27034_3_gram339_checked : box27034_3_gram339.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram338_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram339_run box27034_3_gram339_left_eq box27034_3_gram339_right_eq box27034_3_gram340_checked box27034_3_gram341_checked

private def box27034_3_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram338_right.bind (run row27034Orientation.signs 15 0x432132402140321042b64231b4602140b42042b6423121b0b260b430b130))).map Grid.toRows)
private def box27034_3_gram342_run0 : Option (Grid 12) := box27034_3_gram342_run0Rows.map Grid.ofRows
private theorem box27034_3_gram342_run0_eq : (box27034_3_gram338_right.bind (run row27034Orientation.signs 15 0x432132402140321042b64231b4602140b42042b6423121b0b260b430b130)) = box27034_3_gram342_run0 := by decide +kernel

private theorem box27034_3_gram342_run : box27034_3_gram338_right.bind (run row27034Orientation.signs 15 0x432132402140321042b64231b4602140b42042b6423121b0b260b430b130) = box27034_3_gram342_run0 :=
  box27034_3_gram342_run0_eq

def box27034_3_gram342 : Tree 12 := .close 15 0x432132402140321042b64231b4602140b42042b6423121b0b260b430b130
private theorem box27034_3_gram342_checked : box27034_3_gram342.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram338_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram342_run (by decide +kernel)

def box27034_3_gram338 : Tree 12 := .split 1 0x4260 0 11 (133869401074027) box27034_3_gram339 box27034_3_gram342
private theorem box27034_3_gram338_checked : box27034_3_gram338.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram322_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram338_run box27034_3_gram338_left_eq box27034_3_gram338_right_eq box27034_3_gram339_checked box27034_3_gram342_checked

def box27034_3_gram322 : Tree 12 := .split 0 0x0 4 6 (-158156286363845) box27034_3_gram323 box27034_3_gram338
private theorem box27034_3_gram322_checked : box27034_3_gram322.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram321_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram322_run box27034_3_gram322_left_eq box27034_3_gram322_right_eq box27034_3_gram323_checked box27034_3_gram338_checked

private def box27034_3_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram321_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_3_gram343_run0 : Option (Grid 12) := box27034_3_gram343_run0Rows.map Grid.ofRows
private theorem box27034_3_gram343_run0_eq : (box27034_3_gram321_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_3_gram343_run0 := by decide +kernel

private theorem box27034_3_gram343_run : box27034_3_gram321_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_3_gram343_run0 :=
  box27034_3_gram343_run0_eq

private def box27034_3_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram343_run0 0 0 4 6 (-158156286363845) false).map Grid.toRows)
private def box27034_3_gram343_left : Option (Grid 12) := box27034_3_gram343_leftRows.map Grid.ofRows
private theorem box27034_3_gram343_left_eq : splitChild? row27034Orientation.signs box27034_3_gram343_run0 0 0 4 6 (-158156286363845) false = box27034_3_gram343_left := by decide +kernel

private def box27034_3_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram343_run0 0 0 4 6 (-158156286363845) true).map Grid.toRows)
private def box27034_3_gram343_right : Option (Grid 12) := box27034_3_gram343_rightRows.map Grid.ofRows
private theorem box27034_3_gram343_right_eq : splitChild? row27034Orientation.signs box27034_3_gram343_run0 0 0 4 6 (-158156286363845) true = box27034_3_gram343_right := by decide +kernel

private def box27034_3_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram343_left.bind (run row27034Orientation.signs 3 0xb49642966394))).map Grid.toRows)
private def box27034_3_gram344_run0 : Option (Grid 12) := box27034_3_gram344_run0Rows.map Grid.ofRows
private theorem box27034_3_gram344_run0_eq : (box27034_3_gram343_left.bind (run row27034Orientation.signs 3 0xb49642966394)) = box27034_3_gram344_run0 := by decide +kernel

private theorem box27034_3_gram344_run : box27034_3_gram343_left.bind (run row27034Orientation.signs 3 0xb49642966394) = box27034_3_gram344_run0 :=
  box27034_3_gram344_run0_eq

private def box27034_3_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram344_run0 0 0 0 11 (133869401074027) false).map Grid.toRows)
private def box27034_3_gram344_left : Option (Grid 12) := box27034_3_gram344_leftRows.map Grid.ofRows
private theorem box27034_3_gram344_left_eq : splitChild? row27034Orientation.signs box27034_3_gram344_run0 0 0 0 11 (133869401074027) false = box27034_3_gram344_left := by decide +kernel

private def box27034_3_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram344_run0 0 0 0 11 (133869401074027) true).map Grid.toRows)
private def box27034_3_gram344_right : Option (Grid 12) := box27034_3_gram344_rightRows.map Grid.ofRows
private theorem box27034_3_gram344_right_eq : splitChild? row27034Orientation.signs box27034_3_gram344_run0 0 0 0 11 (133869401074027) true = box27034_3_gram344_right := by decide +kernel

private def box27034_3_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram344_left.bind (run row27034Orientation.signs 2 0xb140b310))).map Grid.toRows)
private def box27034_3_gram345_run0 : Option (Grid 12) := box27034_3_gram345_run0Rows.map Grid.ofRows
private theorem box27034_3_gram345_run0_eq : (box27034_3_gram344_left.bind (run row27034Orientation.signs 2 0xb140b310)) = box27034_3_gram345_run0 := by decide +kernel

private theorem box27034_3_gram345_run : box27034_3_gram344_left.bind (run row27034Orientation.signs 2 0xb140b310) = box27034_3_gram345_run0 :=
  box27034_3_gram345_run0_eq

private def box27034_3_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram345_run0 0 0 0 6 (87492275760242) false).map Grid.toRows)
private def box27034_3_gram345_left : Option (Grid 12) := box27034_3_gram345_leftRows.map Grid.ofRows
private theorem box27034_3_gram345_left_eq : splitChild? row27034Orientation.signs box27034_3_gram345_run0 0 0 0 6 (87492275760242) false = box27034_3_gram345_left := by decide +kernel

private def box27034_3_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram345_run0 0 0 0 6 (87492275760242) true).map Grid.toRows)
private def box27034_3_gram345_right : Option (Grid 12) := box27034_3_gram345_rightRows.map Grid.ofRows
private theorem box27034_3_gram345_right_eq : splitChild? row27034Orientation.signs box27034_3_gram345_run0 0 0 0 6 (87492275760242) true = box27034_3_gram345_right := by decide +kernel

private theorem box27034_3_gram346_run : box27034_3_gram345_left.bind (run row27034Orientation.signs 0 0x0) = box27034_3_gram345_left :=
  run_from_zero row27034Orientation.signs 0 box27034_3_gram345_left

private def box27034_3_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram345_left 0 0 4 6 (-181710956565045) false).map Grid.toRows)
private def box27034_3_gram346_left : Option (Grid 12) := box27034_3_gram346_leftRows.map Grid.ofRows
private theorem box27034_3_gram346_left_eq : splitChild? row27034Orientation.signs box27034_3_gram345_left 0 0 4 6 (-181710956565045) false = box27034_3_gram346_left := by decide +kernel

private def box27034_3_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram345_left 0 0 4 6 (-181710956565045) true).map Grid.toRows)
private def box27034_3_gram346_right : Option (Grid 12) := box27034_3_gram346_rightRows.map Grid.ofRows
private theorem box27034_3_gram346_right_eq : splitChild? row27034Orientation.signs box27034_3_gram345_left 0 0 4 6 (-181710956565045) true = box27034_3_gram346_right := by decide +kernel

private def box27034_3_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram346_left.bind (run row27034Orientation.signs 5 0xb463b4606340b4966394))).map Grid.toRows)
private def box27034_3_gram347_run0 : Option (Grid 12) := box27034_3_gram347_run0Rows.map Grid.ofRows
private theorem box27034_3_gram347_run0_eq : (box27034_3_gram346_left.bind (run row27034Orientation.signs 5 0xb463b4606340b4966394)) = box27034_3_gram347_run0 := by decide +kernel

private theorem box27034_3_gram347_run : box27034_3_gram346_left.bind (run row27034Orientation.signs 5 0xb463b4606340b4966394) = box27034_3_gram347_run0 :=
  box27034_3_gram347_run0_eq

def box27034_3_gram347 : Tree 12 := .close 5 0xb463b4606340b4966394
private theorem box27034_3_gram347_checked : box27034_3_gram347.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram346_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram347_run (by decide +kernel)

private def box27034_3_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram346_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_3_gram348_run0 : Option (Grid 12) := box27034_3_gram348_run0Rows.map Grid.ofRows
private theorem box27034_3_gram348_run0_eq : (box27034_3_gram346_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_3_gram348_run0 := by decide +kernel

private theorem box27034_3_gram348_run : box27034_3_gram346_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_3_gram348_run0 :=
  box27034_3_gram348_run0_eq

def box27034_3_gram348 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_3_gram348_checked : box27034_3_gram348.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram346_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram348_run (by decide +kernel)

def box27034_3_gram346 : Tree 12 := .split 0 0x0 4 6 (-181710956565045) box27034_3_gram347 box27034_3_gram348
private theorem box27034_3_gram346_checked : box27034_3_gram346.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram345_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram346_run box27034_3_gram346_left_eq box27034_3_gram346_right_eq box27034_3_gram347_checked box27034_3_gram348_checked

private def box27034_3_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram345_right.bind (run row27034Orientation.signs 6 0xb3104231b120321021b0b260))).map Grid.toRows)
private def box27034_3_gram349_run0 : Option (Grid 12) := box27034_3_gram349_run0Rows.map Grid.ofRows
private theorem box27034_3_gram349_run0_eq : (box27034_3_gram345_right.bind (run row27034Orientation.signs 6 0xb3104231b120321021b0b260)) = box27034_3_gram349_run0 := by decide +kernel

private theorem box27034_3_gram349_run : box27034_3_gram345_right.bind (run row27034Orientation.signs 6 0xb3104231b120321021b0b260) = box27034_3_gram349_run0 :=
  box27034_3_gram349_run0_eq

private def box27034_3_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram349_run0 0 0 4 6 (-181710956565045) false).map Grid.toRows)
private def box27034_3_gram349_left : Option (Grid 12) := box27034_3_gram349_leftRows.map Grid.ofRows
private theorem box27034_3_gram349_left_eq : splitChild? row27034Orientation.signs box27034_3_gram349_run0 0 0 4 6 (-181710956565045) false = box27034_3_gram349_left := by decide +kernel

private def box27034_3_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram349_run0 0 0 4 6 (-181710956565045) true).map Grid.toRows)
private def box27034_3_gram349_right : Option (Grid 12) := box27034_3_gram349_rightRows.map Grid.ofRows
private theorem box27034_3_gram349_right_eq : splitChild? row27034Orientation.signs box27034_3_gram349_run0 0 0 4 6 (-181710956565045) true = box27034_3_gram349_right := by decide +kernel

private def box27034_3_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram349_left.bind (run row27034Orientation.signs 9 0x62406420429692b3b9636394936442606340))).map Grid.toRows)
private def box27034_3_gram350_run0 : Option (Grid 12) := box27034_3_gram350_run0Rows.map Grid.ofRows
private theorem box27034_3_gram350_run0_eq : (box27034_3_gram349_left.bind (run row27034Orientation.signs 9 0x62406420429692b3b9636394936442606340)) = box27034_3_gram350_run0 := by decide +kernel

private theorem box27034_3_gram350_run : box27034_3_gram349_left.bind (run row27034Orientation.signs 9 0x62406420429692b3b9636394936442606340) = box27034_3_gram350_run0 :=
  box27034_3_gram350_run0_eq

def box27034_3_gram350 : Tree 12 := .close 9 0x62406420429692b3b9636394936442606340
private theorem box27034_3_gram350_checked : box27034_3_gram350.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram349_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram350_run (by decide +kernel)

private def box27034_3_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram349_right.bind (run row27034Orientation.signs 4 0xb460b064b4636340))).map Grid.toRows)
private def box27034_3_gram351_run0 : Option (Grid 12) := box27034_3_gram351_run0Rows.map Grid.ofRows
private theorem box27034_3_gram351_run0_eq : (box27034_3_gram349_right.bind (run row27034Orientation.signs 4 0xb460b064b4636340)) = box27034_3_gram351_run0 := by decide +kernel

private theorem box27034_3_gram351_run : box27034_3_gram349_right.bind (run row27034Orientation.signs 4 0xb460b064b4636340) = box27034_3_gram351_run0 :=
  box27034_3_gram351_run0_eq

def box27034_3_gram351 : Tree 12 := .close 4 0xb460b064b4636340
private theorem box27034_3_gram351_checked : box27034_3_gram351.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram349_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram351_run (by decide +kernel)

def box27034_3_gram349 : Tree 12 := .split 6 0xb3104231b120321021b0b260 4 6 (-181710956565045) box27034_3_gram350 box27034_3_gram351
private theorem box27034_3_gram349_checked : box27034_3_gram349.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram345_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram349_run box27034_3_gram349_left_eq box27034_3_gram349_right_eq box27034_3_gram350_checked box27034_3_gram351_checked

def box27034_3_gram345 : Tree 12 := .split 2 0xb140b310 0 6 (87492275760242) box27034_3_gram346 box27034_3_gram349
private theorem box27034_3_gram345_checked : box27034_3_gram345.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram344_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram345_run box27034_3_gram345_left_eq box27034_3_gram345_right_eq box27034_3_gram346_checked box27034_3_gram349_checked

private theorem box27034_3_gram352_run : box27034_3_gram344_right.bind (run row27034Orientation.signs 0 0x0) = box27034_3_gram344_right :=
  run_from_zero row27034Orientation.signs 0 box27034_3_gram344_right

private def box27034_3_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram344_right 0 0 0 6 (87492275760242) false).map Grid.toRows)
private def box27034_3_gram352_left : Option (Grid 12) := box27034_3_gram352_leftRows.map Grid.ofRows
private theorem box27034_3_gram352_left_eq : splitChild? row27034Orientation.signs box27034_3_gram344_right 0 0 0 6 (87492275760242) false = box27034_3_gram352_left := by decide +kernel

private def box27034_3_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram344_right 0 0 0 6 (87492275760242) true).map Grid.toRows)
private def box27034_3_gram352_right : Option (Grid 12) := box27034_3_gram352_rightRows.map Grid.ofRows
private theorem box27034_3_gram352_right_eq : splitChild? row27034Orientation.signs box27034_3_gram344_right 0 0 0 6 (87492275760242) true = box27034_3_gram352_right := by decide +kernel

private def box27034_3_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram352_left.bind (run row27034Orientation.signs 15 0x21b0b16561b0b16565b061b050b6b16561b0b310b16565b0b120b2606140))).map Grid.toRows)
private def box27034_3_gram353_run0 : Option (Grid 12) := box27034_3_gram353_run0Rows.map Grid.ofRows
private theorem box27034_3_gram353_run0_eq : (box27034_3_gram352_left.bind (run row27034Orientation.signs 15 0x21b0b16561b0b16565b061b050b6b16561b0b310b16565b0b120b2606140)) = box27034_3_gram353_run0 := by decide +kernel

private theorem box27034_3_gram353_run : box27034_3_gram352_left.bind (run row27034Orientation.signs 15 0x21b0b16561b0b16565b061b050b6b16561b0b310b16565b0b120b2606140) = box27034_3_gram353_run0 :=
  box27034_3_gram353_run0_eq

private def box27034_3_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram353_run0 0 0 4 6 (-181710956565045) false).map Grid.toRows)
private def box27034_3_gram353_left : Option (Grid 12) := box27034_3_gram353_leftRows.map Grid.ofRows
private theorem box27034_3_gram353_left_eq : splitChild? row27034Orientation.signs box27034_3_gram353_run0 0 0 4 6 (-181710956565045) false = box27034_3_gram353_left := by decide +kernel

private def box27034_3_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram353_run0 0 0 4 6 (-181710956565045) true).map Grid.toRows)
private def box27034_3_gram353_right : Option (Grid 12) := box27034_3_gram353_rightRows.map Grid.ofRows
private theorem box27034_3_gram353_right_eq : splitChild? row27034Orientation.signs box27034_3_gram353_run0 0 0 4 6 (-181710956565045) true = box27034_3_gram353_right := by decide +kernel

private def box27034_3_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram353_left.bind (run row27034Orientation.signs 7 0x42314260214042b6b49642313210))).map Grid.toRows)
private def box27034_3_gram354_run0 : Option (Grid 12) := box27034_3_gram354_run0Rows.map Grid.ofRows
private theorem box27034_3_gram354_run0_eq : (box27034_3_gram353_left.bind (run row27034Orientation.signs 7 0x42314260214042b6b49642313210)) = box27034_3_gram354_run0 := by decide +kernel

private theorem box27034_3_gram354_run : box27034_3_gram353_left.bind (run row27034Orientation.signs 7 0x42314260214042b6b49642313210) = box27034_3_gram354_run0 :=
  box27034_3_gram354_run0_eq

def box27034_3_gram354 : Tree 12 := .close 7 0x42314260214042b6b49642313210
private theorem box27034_3_gram354_checked : box27034_3_gram354.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram353_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram354_run (by decide +kernel)

private def box27034_3_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram353_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_3_gram355_run0 : Option (Grid 12) := box27034_3_gram355_run0Rows.map Grid.ofRows
private theorem box27034_3_gram355_run0_eq : (box27034_3_gram353_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_3_gram355_run0 := by decide +kernel

private theorem box27034_3_gram355_run : box27034_3_gram353_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_3_gram355_run0 :=
  box27034_3_gram355_run0_eq

def box27034_3_gram355 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_3_gram355_checked : box27034_3_gram355.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram353_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram355_run (by decide +kernel)

def box27034_3_gram353 : Tree 12 := .split 15 0x21b0b16561b0b16565b061b050b6b16561b0b310b16565b0b120b2606140 4 6 (-181710956565045) box27034_3_gram354 box27034_3_gram355
private theorem box27034_3_gram353_checked : box27034_3_gram353.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram352_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram353_run box27034_3_gram353_left_eq box27034_3_gram353_right_eq box27034_3_gram354_checked box27034_3_gram355_checked

private def box27034_3_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram352_right.bind (run row27034Orientation.signs 16 0x423121b03210b16565b321b0b410b310b16565b0b12050b665b0b26063406140))).map Grid.toRows)
private def box27034_3_gram356_run0 : Option (Grid 12) := box27034_3_gram356_run0Rows.map Grid.ofRows
private theorem box27034_3_gram356_run0_eq : (box27034_3_gram352_right.bind (run row27034Orientation.signs 16 0x423121b03210b16565b321b0b410b310b16565b0b12050b665b0b26063406140)) = box27034_3_gram356_run0 := by decide +kernel

private theorem box27034_3_gram356_run : box27034_3_gram352_right.bind (run row27034Orientation.signs 16 0x423121b03210b16565b321b0b410b310b16565b0b12050b665b0b26063406140) = box27034_3_gram356_run0 :=
  box27034_3_gram356_run0_eq

private def box27034_3_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram356_run0 0 0 4 6 (-181710956565045) false).map Grid.toRows)
private def box27034_3_gram356_left : Option (Grid 12) := box27034_3_gram356_leftRows.map Grid.ofRows
private theorem box27034_3_gram356_left_eq : splitChild? row27034Orientation.signs box27034_3_gram356_run0 0 0 4 6 (-181710956565045) false = box27034_3_gram356_left := by decide +kernel

private def box27034_3_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram356_run0 0 0 4 6 (-181710956565045) true).map Grid.toRows)
private def box27034_3_gram356_right : Option (Grid 12) := box27034_3_gram356_rightRows.map Grid.ofRows
private theorem box27034_3_gram356_right_eq : splitChild? row27034Orientation.signs box27034_3_gram356_run0 0 0 4 6 (-181710956565045) true = box27034_3_gram356_right := by decide +kernel

private def box27034_3_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram356_left.bind (run row27034Orientation.signs 10 0x429692b4b96492b3b963b46242b6b49693644260))).map Grid.toRows)
private def box27034_3_gram357_run0 : Option (Grid 12) := box27034_3_gram357_run0Rows.map Grid.ofRows
private theorem box27034_3_gram357_run0_eq : (box27034_3_gram356_left.bind (run row27034Orientation.signs 10 0x429692b4b96492b3b963b46242b6b49693644260)) = box27034_3_gram357_run0 := by decide +kernel

private theorem box27034_3_gram357_run : box27034_3_gram356_left.bind (run row27034Orientation.signs 10 0x429692b4b96492b3b963b46242b6b49693644260) = box27034_3_gram357_run0 :=
  box27034_3_gram357_run0_eq

def box27034_3_gram357 : Tree 12 := .close 10 0x429692b4b96492b3b963b46242b6b49693644260
private theorem box27034_3_gram357_checked : box27034_3_gram357.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram356_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram357_run (by decide +kernel)

private def box27034_3_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram356_right.bind (run row27034Orientation.signs 5 0xb462b24142b0b4604260))).map Grid.toRows)
private def box27034_3_gram358_run0 : Option (Grid 12) := box27034_3_gram358_run0Rows.map Grid.ofRows
private theorem box27034_3_gram358_run0_eq : (box27034_3_gram356_right.bind (run row27034Orientation.signs 5 0xb462b24142b0b4604260)) = box27034_3_gram358_run0 := by decide +kernel

private theorem box27034_3_gram358_run : box27034_3_gram356_right.bind (run row27034Orientation.signs 5 0xb462b24142b0b4604260) = box27034_3_gram358_run0 :=
  box27034_3_gram358_run0_eq

def box27034_3_gram358 : Tree 12 := .close 5 0xb462b24142b0b4604260
private theorem box27034_3_gram358_checked : box27034_3_gram358.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram356_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram358_run (by decide +kernel)

def box27034_3_gram356 : Tree 12 := .split 16 0x423121b03210b16565b321b0b410b310b16565b0b12050b665b0b26063406140 4 6 (-181710956565045) box27034_3_gram357 box27034_3_gram358
private theorem box27034_3_gram356_checked : box27034_3_gram356.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram352_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram356_run box27034_3_gram356_left_eq box27034_3_gram356_right_eq box27034_3_gram357_checked box27034_3_gram358_checked

def box27034_3_gram352 : Tree 12 := .split 0 0x0 0 6 (87492275760242) box27034_3_gram353 box27034_3_gram356
private theorem box27034_3_gram352_checked : box27034_3_gram352.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram344_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram352_run box27034_3_gram352_left_eq box27034_3_gram352_right_eq box27034_3_gram353_checked box27034_3_gram356_checked

def box27034_3_gram344 : Tree 12 := .split 3 0xb49642966394 0 11 (133869401074027) box27034_3_gram345 box27034_3_gram352
private theorem box27034_3_gram344_checked : box27034_3_gram344.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram343_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram344_run box27034_3_gram344_left_eq box27034_3_gram344_right_eq box27034_3_gram345_checked box27034_3_gram352_checked

private theorem box27034_3_gram359_run : box27034_3_gram343_right.bind (run row27034Orientation.signs 0 0x0) = box27034_3_gram343_right :=
  run_from_zero row27034Orientation.signs 0 box27034_3_gram343_right

private def box27034_3_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram343_right 0 0 0 11 (133869401074027) false).map Grid.toRows)
private def box27034_3_gram359_left : Option (Grid 12) := box27034_3_gram359_leftRows.map Grid.ofRows
private theorem box27034_3_gram359_left_eq : splitChild? row27034Orientation.signs box27034_3_gram343_right 0 0 0 11 (133869401074027) false = box27034_3_gram359_left := by decide +kernel

private def box27034_3_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram343_right 0 0 0 11 (133869401074027) true).map Grid.toRows)
private def box27034_3_gram359_right : Option (Grid 12) := box27034_3_gram359_rightRows.map Grid.ofRows
private theorem box27034_3_gram359_right_eq : splitChild? row27034Orientation.signs box27034_3_gram343_right 0 0 0 11 (133869401074027) true = box27034_3_gram359_right := by decide +kernel

private def box27034_3_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram359_left.bind (run row27034Orientation.signs 7 0x4210321021b0b260b430b130b310))).map Grid.toRows)
private def box27034_3_gram360_run0 : Option (Grid 12) := box27034_3_gram360_run0Rows.map Grid.ofRows
private theorem box27034_3_gram360_run0_eq : (box27034_3_gram359_left.bind (run row27034Orientation.signs 7 0x4210321021b0b260b430b130b310)) = box27034_3_gram360_run0 := by decide +kernel

private theorem box27034_3_gram360_run : box27034_3_gram359_left.bind (run row27034Orientation.signs 7 0x4210321021b0b260b430b130b310) = box27034_3_gram360_run0 :=
  box27034_3_gram360_run0_eq

private def box27034_3_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram360_run0 0 0 0 6 (87492275760242) false).map Grid.toRows)
private def box27034_3_gram360_left : Option (Grid 12) := box27034_3_gram360_leftRows.map Grid.ofRows
private theorem box27034_3_gram360_left_eq : splitChild? row27034Orientation.signs box27034_3_gram360_run0 0 0 0 6 (87492275760242) false = box27034_3_gram360_left := by decide +kernel

private def box27034_3_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram360_run0 0 0 0 6 (87492275760242) true).map Grid.toRows)
private def box27034_3_gram360_right : Option (Grid 12) := box27034_3_gram360_rightRows.map Grid.ofRows
private theorem box27034_3_gram360_right_eq : splitChild? row27034Orientation.signs box27034_3_gram360_run0 0 0 0 6 (87492275760242) true = box27034_3_gram360_right := by decide +kernel

private def box27034_3_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram360_left.bind (run row27034Orientation.signs 6 0x42b6423165b061b021b0b260))).map Grid.toRows)
private def box27034_3_gram361_run0 : Option (Grid 12) := box27034_3_gram361_run0Rows.map Grid.ofRows
private theorem box27034_3_gram361_run0_eq : (box27034_3_gram360_left.bind (run row27034Orientation.signs 6 0x42b6423165b061b021b0b260)) = box27034_3_gram361_run0 := by decide +kernel

private theorem box27034_3_gram361_run : box27034_3_gram360_left.bind (run row27034Orientation.signs 6 0x42b6423165b061b021b0b260) = box27034_3_gram361_run0 :=
  box27034_3_gram361_run0_eq

private def box27034_3_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram361_run0 0 0 4 6 (-134601616162645) false).map Grid.toRows)
private def box27034_3_gram361_left : Option (Grid 12) := box27034_3_gram361_leftRows.map Grid.ofRows
private theorem box27034_3_gram361_left_eq : splitChild? row27034Orientation.signs box27034_3_gram361_run0 0 0 4 6 (-134601616162645) false = box27034_3_gram361_left := by decide +kernel

private def box27034_3_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram361_run0 0 0 4 6 (-134601616162645) true).map Grid.toRows)
private def box27034_3_gram361_right : Option (Grid 12) := box27034_3_gram361_rightRows.map Grid.ofRows
private theorem box27034_3_gram361_right_eq : splitChild? row27034Orientation.signs box27034_3_gram361_run0 0 0 4 6 (-134601616162645) true = box27034_3_gram361_right := by decide +kernel

private def box27034_3_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram361_left.bind (run row27034Orientation.signs 3 0x429692644260))).map Grid.toRows)
private def box27034_3_gram362_run0 : Option (Grid 12) := box27034_3_gram362_run0Rows.map Grid.ofRows
private theorem box27034_3_gram362_run0_eq : (box27034_3_gram361_left.bind (run row27034Orientation.signs 3 0x429692644260)) = box27034_3_gram362_run0 := by decide +kernel

private theorem box27034_3_gram362_run : box27034_3_gram361_left.bind (run row27034Orientation.signs 3 0x429692644260) = box27034_3_gram362_run0 :=
  box27034_3_gram362_run0_eq

def box27034_3_gram362 : Tree 12 := .close 3 0x429692644260
private theorem box27034_3_gram362_checked : box27034_3_gram362.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram361_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram362_run (by decide +kernel)

private def box27034_3_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram361_right.bind (run row27034Orientation.signs 5 0x654354b0b46063406310))).map Grid.toRows)
private def box27034_3_gram363_run0 : Option (Grid 12) := box27034_3_gram363_run0Rows.map Grid.ofRows
private theorem box27034_3_gram363_run0_eq : (box27034_3_gram361_right.bind (run row27034Orientation.signs 5 0x654354b0b46063406310)) = box27034_3_gram363_run0 := by decide +kernel

private theorem box27034_3_gram363_run : box27034_3_gram361_right.bind (run row27034Orientation.signs 5 0x654354b0b46063406310) = box27034_3_gram363_run0 :=
  box27034_3_gram363_run0_eq

def box27034_3_gram363 : Tree 12 := .close 5 0x654354b0b46063406310
private theorem box27034_3_gram363_checked : box27034_3_gram363.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram361_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram363_run (by decide +kernel)

def box27034_3_gram361 : Tree 12 := .split 6 0x42b6423165b061b021b0b260 4 6 (-134601616162645) box27034_3_gram362 box27034_3_gram363
private theorem box27034_3_gram361_checked : box27034_3_gram361.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram360_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram361_run box27034_3_gram361_left_eq box27034_3_gram361_right_eq box27034_3_gram362_checked box27034_3_gram363_checked

private def box27034_3_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram360_right.bind (run row27034Orientation.signs 19 0xb294b964b264926492b3b96364b042b0b460b3409364b46363406310321061b021b0b2606120))).map Grid.toRows)
private def box27034_3_gram364_run0 : Option (Grid 12) := box27034_3_gram364_run0Rows.map Grid.ofRows
private theorem box27034_3_gram364_run0_eq : (box27034_3_gram360_right.bind (run row27034Orientation.signs 19 0xb294b964b264926492b3b96364b042b0b460b3409364b46363406310321061b021b0b2606120)) = box27034_3_gram364_run0 := by decide +kernel

private theorem box27034_3_gram364_run : box27034_3_gram360_right.bind (run row27034Orientation.signs 19 0xb294b964b264926492b3b96364b042b0b460b3409364b46363406310321061b021b0b2606120) = box27034_3_gram364_run0 :=
  box27034_3_gram364_run0_eq

def box27034_3_gram364 : Tree 12 := .close 19 0xb294b964b264926492b3b96364b042b0b460b3409364b46363406310321061b021b0b2606120
private theorem box27034_3_gram364_checked : box27034_3_gram364.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram360_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram364_run (by decide +kernel)

def box27034_3_gram360 : Tree 12 := .split 7 0x4210321021b0b260b430b130b310 0 6 (87492275760242) box27034_3_gram361 box27034_3_gram364
private theorem box27034_3_gram360_checked : box27034_3_gram360.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram359_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram360_run box27034_3_gram360_left_eq box27034_3_gram360_right_eq box27034_3_gram361_checked box27034_3_gram364_checked

private def box27034_3_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram359_right.bind (run row27034Orientation.signs 8 0x42314210321042b621b0b260b430b130))).map Grid.toRows)
private def box27034_3_gram365_run0 : Option (Grid 12) := box27034_3_gram365_run0Rows.map Grid.ofRows
private theorem box27034_3_gram365_run0_eq : (box27034_3_gram359_right.bind (run row27034Orientation.signs 8 0x42314210321042b621b0b260b430b130)) = box27034_3_gram365_run0 := by decide +kernel

private theorem box27034_3_gram365_run : box27034_3_gram359_right.bind (run row27034Orientation.signs 8 0x42314210321042b621b0b260b430b130) = box27034_3_gram365_run0 :=
  box27034_3_gram365_run0_eq

private def box27034_3_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram365_run0 0 0 0 6 (87492275760242) false).map Grid.toRows)
private def box27034_3_gram365_left : Option (Grid 12) := box27034_3_gram365_leftRows.map Grid.ofRows
private theorem box27034_3_gram365_left_eq : splitChild? row27034Orientation.signs box27034_3_gram365_run0 0 0 0 6 (87492275760242) false = box27034_3_gram365_left := by decide +kernel

private def box27034_3_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram365_run0 0 0 0 6 (87492275760242) true).map Grid.toRows)
private def box27034_3_gram365_right : Option (Grid 12) := box27034_3_gram365_rightRows.map Grid.ofRows
private theorem box27034_3_gram365_right_eq : splitChild? row27034Orientation.signs box27034_3_gram365_run0 0 0 0 6 (87492275760242) true = box27034_3_gram365_right := by decide +kernel

private def box27034_3_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram365_left.bind (run row27034Orientation.signs 5 0xb054b462b460b2604260))).map Grid.toRows)
private def box27034_3_gram366_run0 : Option (Grid 12) := box27034_3_gram366_run0Rows.map Grid.ofRows
private theorem box27034_3_gram366_run0_eq : (box27034_3_gram365_left.bind (run row27034Orientation.signs 5 0xb054b462b460b2604260)) = box27034_3_gram366_run0 := by decide +kernel

private theorem box27034_3_gram366_run : box27034_3_gram365_left.bind (run row27034Orientation.signs 5 0xb054b462b460b2604260) = box27034_3_gram366_run0 :=
  box27034_3_gram366_run0_eq

def box27034_3_gram366 : Tree 12 := .close 5 0xb054b462b460b2604260
private theorem box27034_3_gram366_checked : box27034_3_gram366.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram365_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram366_run (by decide +kernel)

private def box27034_3_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram365_right.bind (run row27034Orientation.signs 2 0x60424260))).map Grid.toRows)
private def box27034_3_gram367_run0 : Option (Grid 12) := box27034_3_gram367_run0Rows.map Grid.ofRows
private theorem box27034_3_gram367_run0_eq : (box27034_3_gram365_right.bind (run row27034Orientation.signs 2 0x60424260)) = box27034_3_gram367_run0 := by decide +kernel

private theorem box27034_3_gram367_run : box27034_3_gram365_right.bind (run row27034Orientation.signs 2 0x60424260) = box27034_3_gram367_run0 :=
  box27034_3_gram367_run0_eq

def box27034_3_gram367 : Tree 12 := .close 2 0x60424260
private theorem box27034_3_gram367_checked : box27034_3_gram367.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram365_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram367_run (by decide +kernel)

def box27034_3_gram365 : Tree 12 := .split 8 0x42314210321042b621b0b260b430b130 0 6 (87492275760242) box27034_3_gram366 box27034_3_gram367
private theorem box27034_3_gram365_checked : box27034_3_gram365.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram359_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram365_run box27034_3_gram365_left_eq box27034_3_gram365_right_eq box27034_3_gram366_checked box27034_3_gram367_checked

def box27034_3_gram359 : Tree 12 := .split 0 0x0 0 11 (133869401074027) box27034_3_gram360 box27034_3_gram365
private theorem box27034_3_gram359_checked : box27034_3_gram359.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram343_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram359_run box27034_3_gram359_left_eq box27034_3_gram359_right_eq box27034_3_gram360_checked box27034_3_gram365_checked

def box27034_3_gram343 : Tree 12 := .split 1 0x6120 4 6 (-158156286363845) box27034_3_gram344 box27034_3_gram359
private theorem box27034_3_gram343_checked : box27034_3_gram343.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram321_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram343_run box27034_3_gram343_left_eq box27034_3_gram343_right_eq box27034_3_gram344_checked box27034_3_gram359_checked

def box27034_3_gram321 : Tree 12 := .split 0 0x0 0 6 (63937605559042) box27034_3_gram322 box27034_3_gram343
private theorem box27034_3_gram321_checked : box27034_3_gram321.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram320_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram321_run box27034_3_gram321_left_eq box27034_3_gram321_right_eq box27034_3_gram322_checked box27034_3_gram343_checked

private def box27034_3_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram320_right.bind (run row27034Orientation.signs 5 0x80b350b3b430b120b310))).map Grid.toRows)
private def box27034_3_gram368_run0 : Option (Grid 12) := box27034_3_gram368_run0Rows.map Grid.ofRows
private theorem box27034_3_gram368_run0_eq : (box27034_3_gram320_right.bind (run row27034Orientation.signs 5 0x80b350b3b430b120b310)) = box27034_3_gram368_run0 := by decide +kernel

private theorem box27034_3_gram368_run : box27034_3_gram320_right.bind (run row27034Orientation.signs 5 0x80b350b3b430b120b310) = box27034_3_gram368_run0 :=
  box27034_3_gram368_run0_eq

private def box27034_3_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram368_run0 0 0 0 6 (63937605559042) false).map Grid.toRows)
private def box27034_3_gram368_left : Option (Grid 12) := box27034_3_gram368_leftRows.map Grid.ofRows
private theorem box27034_3_gram368_left_eq : splitChild? row27034Orientation.signs box27034_3_gram368_run0 0 0 0 6 (63937605559042) false = box27034_3_gram368_left := by decide +kernel

private def box27034_3_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram368_run0 0 0 0 6 (63937605559042) true).map Grid.toRows)
private def box27034_3_gram368_right : Option (Grid 12) := box27034_3_gram368_rightRows.map Grid.ofRows
private theorem box27034_3_gram368_right_eq : splitChild? row27034Orientation.signs box27034_3_gram368_run0 0 0 0 6 (63937605559042) true = box27034_3_gram368_right := by decide +kernel

private def box27034_3_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram368_left.bind (run row27034Orientation.signs 3 0x86b063b06140))).map Grid.toRows)
private def box27034_3_gram369_run0 : Option (Grid 12) := box27034_3_gram369_run0Rows.map Grid.ofRows
private theorem box27034_3_gram369_run0_eq : (box27034_3_gram368_left.bind (run row27034Orientation.signs 3 0x86b063b06140)) = box27034_3_gram369_run0 := by decide +kernel

private theorem box27034_3_gram369_run : box27034_3_gram368_left.bind (run row27034Orientation.signs 3 0x86b063b06140) = box27034_3_gram369_run0 :=
  box27034_3_gram369_run0_eq

private def box27034_3_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram369_run0 0 0 4 6 (-158156286363845) false).map Grid.toRows)
private def box27034_3_gram369_left : Option (Grid 12) := box27034_3_gram369_leftRows.map Grid.ofRows
private theorem box27034_3_gram369_left_eq : splitChild? row27034Orientation.signs box27034_3_gram369_run0 0 0 4 6 (-158156286363845) false = box27034_3_gram369_left := by decide +kernel

private def box27034_3_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram369_run0 0 0 4 6 (-158156286363845) true).map Grid.toRows)
private def box27034_3_gram369_right : Option (Grid 12) := box27034_3_gram369_rightRows.map Grid.ofRows
private theorem box27034_3_gram369_right_eq : splitChild? row27034Orientation.signs box27034_3_gram369_run0 0 0 4 6 (-158156286363845) true = box27034_3_gram369_right := by decide +kernel

private def box27034_3_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram369_left.bind (run row27034Orientation.signs 2 0x63946140))).map Grid.toRows)
private def box27034_3_gram370_run0 : Option (Grid 12) := box27034_3_gram370_run0Rows.map Grid.ofRows
private theorem box27034_3_gram370_run0_eq : (box27034_3_gram369_left.bind (run row27034Orientation.signs 2 0x63946140)) = box27034_3_gram370_run0 := by decide +kernel

private theorem box27034_3_gram370_run : box27034_3_gram369_left.bind (run row27034Orientation.signs 2 0x63946140) = box27034_3_gram370_run0 :=
  box27034_3_gram370_run0_eq

private def box27034_3_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram370_run0 0 0 0 11 (181466884868839) false).map Grid.toRows)
private def box27034_3_gram370_left : Option (Grid 12) := box27034_3_gram370_leftRows.map Grid.ofRows
private theorem box27034_3_gram370_left_eq : splitChild? row27034Orientation.signs box27034_3_gram370_run0 0 0 0 11 (181466884868839) false = box27034_3_gram370_left := by decide +kernel

private def box27034_3_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram370_run0 0 0 0 11 (181466884868839) true).map Grid.toRows)
private def box27034_3_gram370_right : Option (Grid 12) := box27034_3_gram370_rightRows.map Grid.ofRows
private theorem box27034_3_gram370_right_eq : splitChild? row27034Orientation.signs box27034_3_gram370_run0 0 0 0 11 (181466884868839) true = box27034_3_gram370_right := by decide +kernel

private def box27034_3_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram370_left.bind (run row27034Orientation.signs 11 0x423161808430321042b680b321b0b260b430b130b310))).map Grid.toRows)
private def box27034_3_gram371_run0 : Option (Grid 12) := box27034_3_gram371_run0Rows.map Grid.ofRows
private theorem box27034_3_gram371_run0_eq : (box27034_3_gram370_left.bind (run row27034Orientation.signs 11 0x423161808430321042b680b321b0b260b430b130b310)) = box27034_3_gram371_run0 := by decide +kernel

private theorem box27034_3_gram371_run : box27034_3_gram370_left.bind (run row27034Orientation.signs 11 0x423161808430321042b680b321b0b260b430b130b310) = box27034_3_gram371_run0 :=
  box27034_3_gram371_run0_eq

private def box27034_3_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram371_run0 0 0 0 6 (40382935357842) false).map Grid.toRows)
private def box27034_3_gram371_left : Option (Grid 12) := box27034_3_gram371_leftRows.map Grid.ofRows
private theorem box27034_3_gram371_left_eq : splitChild? row27034Orientation.signs box27034_3_gram371_run0 0 0 0 6 (40382935357842) false = box27034_3_gram371_left := by decide +kernel

private def box27034_3_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram371_run0 0 0 0 6 (40382935357842) true).map Grid.toRows)
private def box27034_3_gram371_right : Option (Grid 12) := box27034_3_gram371_rightRows.map Grid.ofRows
private theorem box27034_3_gram371_right_eq : splitChild? row27034Orientation.signs box27034_3_gram371_run0 0 0 0 6 (40382935357842) true = box27034_3_gram371_right := by decide +kernel

private def box27034_3_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram371_left.bind (run row27034Orientation.signs 13 0x64808460864084b680b6b46086408430b42080b6b06286b0b260))).map Grid.toRows)
private def box27034_3_gram372_run0 : Option (Grid 12) := box27034_3_gram372_run0Rows.map Grid.ofRows
private theorem box27034_3_gram372_run0_eq : (box27034_3_gram371_left.bind (run row27034Orientation.signs 13 0x64808460864084b680b6b46086408430b42080b6b06286b0b260)) = box27034_3_gram372_run0 := by decide +kernel

private theorem box27034_3_gram372_run : box27034_3_gram371_left.bind (run row27034Orientation.signs 13 0x64808460864084b680b6b46086408430b42080b6b06286b0b260) = box27034_3_gram372_run0 :=
  box27034_3_gram372_run0_eq

def box27034_3_gram372 : Tree 12 := .close 13 0x64808460864084b680b6b46086408430b42080b6b06286b0b260
private theorem box27034_3_gram372_checked : box27034_3_gram372.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram371_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram372_run (by decide +kernel)

private def box27034_3_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram371_right.bind (run row27034Orientation.signs 32 0x3194918298b693b692b682b663b4b964b943b460b42042b6b42042b6b42042b6b42042b64231b420321042b6423121b0b4203210b165423165b021b06180321080b650b6b16565b021b061808640843080b650b6b165936465b0b2608640))).map Grid.toRows)
private def box27034_3_gram373_run0 : Option (Grid 12) := box27034_3_gram373_run0Rows.map Grid.ofRows
private theorem box27034_3_gram373_run0_eq : (box27034_3_gram371_right.bind (run row27034Orientation.signs 32 0x3194918298b693b692b682b663b4b964b943b460b42042b6b42042b6b42042b6b42042b64231b420321042b6423121b0b4203210b165423165b021b06180321080b650b6b16565b021b061808640843080b650b6b165936465b0b2608640)) = box27034_3_gram373_run0 := by decide +kernel

private def box27034_3_gram373_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram373_run0.bind (run row27034Orientation.signs 15 0x3194918298b693b692b682b663b4b964b943b460b42042b6b42042b6b420))).map Grid.toRows)
private def box27034_3_gram373_run32 : Option (Grid 12) := box27034_3_gram373_run32Rows.map Grid.ofRows
private theorem box27034_3_gram373_run32_eq : (box27034_3_gram373_run0.bind (run row27034Orientation.signs 15 0x3194918298b693b692b682b663b4b964b943b460b42042b6b42042b6b420)) = box27034_3_gram373_run32 := by decide +kernel

private theorem box27034_3_gram373_run : box27034_3_gram371_right.bind (run row27034Orientation.signs 47 0x3194918298b693b692b682b663b4b964b943b460b42042b6b42042b6b42042b6b42042b64231b420321042b6423121b0b4203210b165423165b021b06180321080b650b6b16565b021b061808640843080b650b6b165936465b0b2608640) = box27034_3_gram373_run32 :=
  run_from_eq row27034Orientation.signs 32 15 0x3194918298b693b692b682b663b4b964b943b460b42042b6b42042b6b42042b6b42042b64231b420321042b6423121b0b4203210b165423165b021b06180321080b650b6b16565b021b061808640843080b650b6b165936465b0b2608640 box27034_3_gram373_run0_eq (box27034_3_gram373_run32_eq)

def box27034_3_gram373 : Tree 12 := .close 47 0x3194918298b693b692b682b663b4b964b943b460b42042b6b42042b6b42042b6b42042b64231b420321042b6423121b0b4203210b165423165b021b06180321080b650b6b16565b021b061808640843080b650b6b165936465b0b2608640
private theorem box27034_3_gram373_checked : box27034_3_gram373.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram371_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram373_run (by decide +kernel)

def box27034_3_gram371 : Tree 12 := .split 11 0x423161808430321042b680b321b0b260b430b130b310 0 6 (40382935357842) box27034_3_gram372 box27034_3_gram373
private theorem box27034_3_gram371_checked : box27034_3_gram371.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram370_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram371_run box27034_3_gram371_left_eq box27034_3_gram371_right_eq box27034_3_gram372_checked box27034_3_gram373_checked

private def box27034_3_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram370_right.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_3_gram374_run0 : Option (Grid 12) := box27034_3_gram374_run0Rows.map Grid.ofRows
private theorem box27034_3_gram374_run0_eq : (box27034_3_gram370_right.bind (run row27034Orientation.signs 1 0xb130)) = box27034_3_gram374_run0 := by decide +kernel

private theorem box27034_3_gram374_run : box27034_3_gram370_right.bind (run row27034Orientation.signs 1 0xb130) = box27034_3_gram374_run0 :=
  box27034_3_gram374_run0_eq

def box27034_3_gram374 : Tree 12 := .close 1 0xb130
private theorem box27034_3_gram374_checked : box27034_3_gram374.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram370_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram374_run (by decide +kernel)

def box27034_3_gram370 : Tree 12 := .split 2 0x63946140 0 11 (181466884868839) box27034_3_gram371 box27034_3_gram374
private theorem box27034_3_gram370_checked : box27034_3_gram370.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram369_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram370_run box27034_3_gram370_left_eq box27034_3_gram370_right_eq box27034_3_gram371_checked box27034_3_gram374_checked

private def box27034_3_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram369_right.bind (run row27034Orientation.signs 8 0x63b4b463634063106143631061436340))).map Grid.toRows)
private def box27034_3_gram375_run0 : Option (Grid 12) := box27034_3_gram375_run0Rows.map Grid.ofRows
private theorem box27034_3_gram375_run0_eq : (box27034_3_gram369_right.bind (run row27034Orientation.signs 8 0x63b4b463634063106143631061436340)) = box27034_3_gram375_run0 := by decide +kernel

private theorem box27034_3_gram375_run : box27034_3_gram369_right.bind (run row27034Orientation.signs 8 0x63b4b463634063106143631061436340) = box27034_3_gram375_run0 :=
  box27034_3_gram375_run0_eq

def box27034_3_gram375 : Tree 12 := .close 8 0x63b4b463634063106143631061436340
private theorem box27034_3_gram375_checked : box27034_3_gram375.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram369_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram375_run (by decide +kernel)

def box27034_3_gram369 : Tree 12 := .split 3 0x86b063b06140 4 6 (-158156286363845) box27034_3_gram370 box27034_3_gram375
private theorem box27034_3_gram369_checked : box27034_3_gram369.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram368_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram369_run box27034_3_gram369_left_eq box27034_3_gram369_right_eq box27034_3_gram370_checked box27034_3_gram375_checked

private theorem box27034_3_gram376_run : box27034_3_gram368_right.bind (run row27034Orientation.signs 0 0x0) = box27034_3_gram368_right :=
  run_from_zero row27034Orientation.signs 0 box27034_3_gram368_right

private def box27034_3_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram368_right 0 0 4 6 (-158156286363845) false).map Grid.toRows)
private def box27034_3_gram376_left : Option (Grid 12) := box27034_3_gram376_leftRows.map Grid.ofRows
private theorem box27034_3_gram376_left_eq : splitChild? row27034Orientation.signs box27034_3_gram368_right 0 0 4 6 (-158156286363845) false = box27034_3_gram376_left := by decide +kernel

private def box27034_3_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram368_right 0 0 4 6 (-158156286363845) true).map Grid.toRows)
private def box27034_3_gram376_right : Option (Grid 12) := box27034_3_gram376_rightRows.map Grid.ofRows
private theorem box27034_3_gram376_right_eq : splitChild? row27034Orientation.signs box27034_3_gram368_right 0 0 4 6 (-158156286363845) true = box27034_3_gram376_right := by decide +kernel

private theorem box27034_3_gram377_run : box27034_3_gram376_left.bind (run row27034Orientation.signs 0 0x0) = box27034_3_gram376_left :=
  run_from_zero row27034Orientation.signs 0 box27034_3_gram376_left

private def box27034_3_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram376_left 0 0 0 11 (181466884868839) false).map Grid.toRows)
private def box27034_3_gram377_left : Option (Grid 12) := box27034_3_gram377_leftRows.map Grid.ofRows
private theorem box27034_3_gram377_left_eq : splitChild? row27034Orientation.signs box27034_3_gram376_left 0 0 0 11 (181466884868839) false = box27034_3_gram377_left := by decide +kernel

private def box27034_3_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram376_left 0 0 0 11 (181466884868839) true).map Grid.toRows)
private def box27034_3_gram377_right : Option (Grid 12) := box27034_3_gram377_rightRows.map Grid.ofRows
private theorem box27034_3_gram377_right_eq : splitChild? row27034Orientation.signs box27034_3_gram376_left 0 0 0 11 (181466884868839) true = box27034_3_gram377_right := by decide +kernel

private def box27034_3_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram377_left.bind (run row27034Orientation.signs 2 0xb430b130))).map Grid.toRows)
private def box27034_3_gram378_run0 : Option (Grid 12) := box27034_3_gram378_run0Rows.map Grid.ofRows
private theorem box27034_3_gram378_run0_eq : (box27034_3_gram377_left.bind (run row27034Orientation.signs 2 0xb430b130)) = box27034_3_gram378_run0 := by decide +kernel

private theorem box27034_3_gram378_run : box27034_3_gram377_left.bind (run row27034Orientation.signs 2 0xb430b130) = box27034_3_gram378_run0 :=
  box27034_3_gram378_run0_eq

private def box27034_3_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram378_run0 0 0 0 6 (87492275760242) false).map Grid.toRows)
private def box27034_3_gram378_left : Option (Grid 12) := box27034_3_gram378_leftRows.map Grid.ofRows
private theorem box27034_3_gram378_left_eq : splitChild? row27034Orientation.signs box27034_3_gram378_run0 0 0 0 6 (87492275760242) false = box27034_3_gram378_left := by decide +kernel

private def box27034_3_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram378_run0 0 0 0 6 (87492275760242) true).map Grid.toRows)
private def box27034_3_gram378_right : Option (Grid 12) := box27034_3_gram378_rightRows.map Grid.ofRows
private theorem box27034_3_gram378_right_eq : splitChild? row27034Orientation.signs box27034_3_gram378_run0 0 0 0 6 (87492275760242) true = box27034_3_gram378_right := by decide +kernel

private def box27034_3_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram378_left.bind (run row27034Orientation.signs 21 0x64324260634032406420632032103241423121403210423121403210423121b0b120321042b621b0b260))).map Grid.toRows)
private def box27034_3_gram379_run0 : Option (Grid 12) := box27034_3_gram379_run0Rows.map Grid.ofRows
private theorem box27034_3_gram379_run0_eq : (box27034_3_gram378_left.bind (run row27034Orientation.signs 21 0x64324260634032406420632032103241423121403210423121403210423121b0b120321042b621b0b260)) = box27034_3_gram379_run0 := by decide +kernel

private theorem box27034_3_gram379_run : box27034_3_gram378_left.bind (run row27034Orientation.signs 21 0x64324260634032406420632032103241423121403210423121403210423121b0b120321042b621b0b260) = box27034_3_gram379_run0 :=
  box27034_3_gram379_run0_eq

def box27034_3_gram379 : Tree 12 := .close 21 0x64324260634032406420632032103241423121403210423121403210423121b0b120321042b621b0b260
private theorem box27034_3_gram379_checked : box27034_3_gram379.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram378_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram379_run (by decide +kernel)

private def box27034_3_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram378_right.bind (run row27034Orientation.signs 6 0x4231321021b0b12042b6b260))).map Grid.toRows)
private def box27034_3_gram380_run0 : Option (Grid 12) := box27034_3_gram380_run0Rows.map Grid.ofRows
private theorem box27034_3_gram380_run0_eq : (box27034_3_gram378_right.bind (run row27034Orientation.signs 6 0x4231321021b0b12042b6b260)) = box27034_3_gram380_run0 := by decide +kernel

private theorem box27034_3_gram380_run : box27034_3_gram378_right.bind (run row27034Orientation.signs 6 0x4231321021b0b12042b6b260) = box27034_3_gram380_run0 :=
  box27034_3_gram380_run0_eq

private def box27034_3_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram380_run0 0 0 4 6 (-181710956565045) false).map Grid.toRows)
private def box27034_3_gram380_left : Option (Grid 12) := box27034_3_gram380_leftRows.map Grid.ofRows
private theorem box27034_3_gram380_left_eq : splitChild? row27034Orientation.signs box27034_3_gram380_run0 0 0 4 6 (-181710956565045) false = box27034_3_gram380_left := by decide +kernel

private def box27034_3_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram380_run0 0 0 4 6 (-181710956565045) true).map Grid.toRows)
private def box27034_3_gram380_right : Option (Grid 12) := box27034_3_gram380_rightRows.map Grid.ofRows
private theorem box27034_3_gram380_right_eq : splitChild? row27034Orientation.signs box27034_3_gram380_run0 0 0 4 6 (-181710956565045) true = box27034_3_gram380_right := by decide +kernel

private def box27034_3_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram380_left.bind (run row27034Orientation.signs 4 0x624042b6b4964260))).map Grid.toRows)
private def box27034_3_gram381_run0 : Option (Grid 12) := box27034_3_gram381_run0Rows.map Grid.ofRows
private theorem box27034_3_gram381_run0_eq : (box27034_3_gram380_left.bind (run row27034Orientation.signs 4 0x624042b6b4964260)) = box27034_3_gram381_run0 := by decide +kernel

private theorem box27034_3_gram381_run : box27034_3_gram380_left.bind (run row27034Orientation.signs 4 0x624042b6b4964260) = box27034_3_gram381_run0 :=
  box27034_3_gram381_run0_eq

def box27034_3_gram381 : Tree 12 := .close 4 0x624042b6b4964260
private theorem box27034_3_gram381_checked : box27034_3_gram381.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram380_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram381_run (by decide +kernel)

private def box27034_3_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram380_right.bind (run row27034Orientation.signs 2 0x60424260))).map Grid.toRows)
private def box27034_3_gram382_run0 : Option (Grid 12) := box27034_3_gram382_run0Rows.map Grid.ofRows
private theorem box27034_3_gram382_run0_eq : (box27034_3_gram380_right.bind (run row27034Orientation.signs 2 0x60424260)) = box27034_3_gram382_run0 := by decide +kernel

private theorem box27034_3_gram382_run : box27034_3_gram380_right.bind (run row27034Orientation.signs 2 0x60424260) = box27034_3_gram382_run0 :=
  box27034_3_gram382_run0_eq

def box27034_3_gram382 : Tree 12 := .close 2 0x60424260
private theorem box27034_3_gram382_checked : box27034_3_gram382.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram380_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram382_run (by decide +kernel)

def box27034_3_gram380 : Tree 12 := .split 6 0x4231321021b0b12042b6b260 4 6 (-181710956565045) box27034_3_gram381 box27034_3_gram382
private theorem box27034_3_gram380_checked : box27034_3_gram380.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram378_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram380_run box27034_3_gram380_left_eq box27034_3_gram380_right_eq box27034_3_gram381_checked box27034_3_gram382_checked

def box27034_3_gram378 : Tree 12 := .split 2 0xb430b130 0 6 (87492275760242) box27034_3_gram379 box27034_3_gram380
private theorem box27034_3_gram378_checked : box27034_3_gram378.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram377_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram378_run box27034_3_gram378_left_eq box27034_3_gram378_right_eq box27034_3_gram379_checked box27034_3_gram380_checked

private def box27034_3_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram377_right.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_3_gram383_run0 : Option (Grid 12) := box27034_3_gram383_run0Rows.map Grid.ofRows
private theorem box27034_3_gram383_run0_eq : (box27034_3_gram377_right.bind (run row27034Orientation.signs 1 0xb130)) = box27034_3_gram383_run0 := by decide +kernel

private theorem box27034_3_gram383_run : box27034_3_gram377_right.bind (run row27034Orientation.signs 1 0xb130) = box27034_3_gram383_run0 :=
  box27034_3_gram383_run0_eq

def box27034_3_gram383 : Tree 12 := .close 1 0xb130
private theorem box27034_3_gram383_checked : box27034_3_gram383.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram377_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram383_run (by decide +kernel)

def box27034_3_gram377 : Tree 12 := .split 0 0x0 0 11 (181466884868839) box27034_3_gram378 box27034_3_gram383
private theorem box27034_3_gram377_checked : box27034_3_gram377.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram376_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram377_run box27034_3_gram377_left_eq box27034_3_gram377_right_eq box27034_3_gram378_checked box27034_3_gram383_checked

private theorem box27034_3_gram384_run : box27034_3_gram376_right.bind (run row27034Orientation.signs 0 0x0) = box27034_3_gram376_right :=
  run_from_zero row27034Orientation.signs 0 box27034_3_gram376_right

private def box27034_3_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram376_right 0 0 0 11 (181466884868839) false).map Grid.toRows)
private def box27034_3_gram384_left : Option (Grid 12) := box27034_3_gram384_leftRows.map Grid.ofRows
private theorem box27034_3_gram384_left_eq : splitChild? row27034Orientation.signs box27034_3_gram376_right 0 0 0 11 (181466884868839) false = box27034_3_gram384_left := by decide +kernel

private def box27034_3_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram376_right 0 0 0 11 (181466884868839) true).map Grid.toRows)
private def box27034_3_gram384_right : Option (Grid 12) := box27034_3_gram384_rightRows.map Grid.ofRows
private theorem box27034_3_gram384_right_eq : splitChild? row27034Orientation.signs box27034_3_gram376_right 0 0 0 11 (181466884868839) true = box27034_3_gram384_right := by decide +kernel

private def box27034_3_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram384_left.bind (run row27034Orientation.signs 16 0x432142602140642042b66042423121b0b2104210321042b621b0b140b460b260))).map Grid.toRows)
private def box27034_3_gram385_run0 : Option (Grid 12) := box27034_3_gram385_run0Rows.map Grid.ofRows
private theorem box27034_3_gram385_run0_eq : (box27034_3_gram384_left.bind (run row27034Orientation.signs 16 0x432142602140642042b66042423121b0b2104210321042b621b0b140b460b260)) = box27034_3_gram385_run0 := by decide +kernel

private theorem box27034_3_gram385_run : box27034_3_gram384_left.bind (run row27034Orientation.signs 16 0x432142602140642042b66042423121b0b2104210321042b621b0b140b460b260) = box27034_3_gram385_run0 :=
  box27034_3_gram385_run0_eq

def box27034_3_gram385 : Tree 12 := .close 16 0x432142602140642042b66042423121b0b2104210321042b621b0b140b460b260
private theorem box27034_3_gram385_checked : box27034_3_gram385.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram384_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram385_run (by decide +kernel)

private def box27034_3_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram384_right.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_3_gram386_run0 : Option (Grid 12) := box27034_3_gram386_run0Rows.map Grid.ofRows
private theorem box27034_3_gram386_run0_eq : (box27034_3_gram384_right.bind (run row27034Orientation.signs 1 0xb130)) = box27034_3_gram386_run0 := by decide +kernel

private theorem box27034_3_gram386_run : box27034_3_gram384_right.bind (run row27034Orientation.signs 1 0xb130) = box27034_3_gram386_run0 :=
  box27034_3_gram386_run0_eq

def box27034_3_gram386 : Tree 12 := .close 1 0xb130
private theorem box27034_3_gram386_checked : box27034_3_gram386.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram384_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram386_run (by decide +kernel)

def box27034_3_gram384 : Tree 12 := .split 0 0x0 0 11 (181466884868839) box27034_3_gram385 box27034_3_gram386
private theorem box27034_3_gram384_checked : box27034_3_gram384.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram376_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram384_run box27034_3_gram384_left_eq box27034_3_gram384_right_eq box27034_3_gram385_checked box27034_3_gram386_checked

def box27034_3_gram376 : Tree 12 := .split 0 0x0 4 6 (-158156286363845) box27034_3_gram377 box27034_3_gram384
private theorem box27034_3_gram376_checked : box27034_3_gram376.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram368_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram376_run box27034_3_gram376_left_eq box27034_3_gram376_right_eq box27034_3_gram377_checked box27034_3_gram384_checked

def box27034_3_gram368 : Tree 12 := .split 5 0x80b350b3b430b120b310 0 6 (63937605559042) box27034_3_gram369 box27034_3_gram376
private theorem box27034_3_gram368_checked : box27034_3_gram368.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram320_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram368_run box27034_3_gram368_left_eq box27034_3_gram368_right_eq box27034_3_gram369_checked box27034_3_gram376_checked

def box27034_3_gram320 : Tree 12 := .split 0 0x0 0 11 (157668142971433) box27034_3_gram321 box27034_3_gram368
private theorem box27034_3_gram320_checked : box27034_3_gram320.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram319_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram320_run box27034_3_gram320_left_eq box27034_3_gram320_right_eq box27034_3_gram321_checked box27034_3_gram368_checked

private theorem box27034_3_gram387_run : box27034_3_gram319_right.bind (run row27034Orientation.signs 0 0x0) = box27034_3_gram319_right :=
  run_from_zero row27034Orientation.signs 0 box27034_3_gram319_right

private def box27034_3_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram319_right 0 0 0 11 (157668142971433) false).map Grid.toRows)
private def box27034_3_gram387_left : Option (Grid 12) := box27034_3_gram387_leftRows.map Grid.ofRows
private theorem box27034_3_gram387_left_eq : splitChild? row27034Orientation.signs box27034_3_gram319_right 0 0 0 11 (157668142971433) false = box27034_3_gram387_left := by decide +kernel

private def box27034_3_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram319_right 0 0 0 11 (157668142971433) true).map Grid.toRows)
private def box27034_3_gram387_right : Option (Grid 12) := box27034_3_gram387_rightRows.map Grid.ofRows
private theorem box27034_3_gram387_right_eq : splitChild? row27034Orientation.signs box27034_3_gram319_right 0 0 0 11 (157668142971433) true = box27034_3_gram387_right := by decide +kernel

private def box27034_3_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram387_left.bind (run row27034Orientation.signs 3 0x61b0b430b310))).map Grid.toRows)
private def box27034_3_gram388_run0 : Option (Grid 12) := box27034_3_gram388_run0Rows.map Grid.ofRows
private theorem box27034_3_gram388_run0_eq : (box27034_3_gram387_left.bind (run row27034Orientation.signs 3 0x61b0b430b310)) = box27034_3_gram388_run0 := by decide +kernel

private theorem box27034_3_gram388_run : box27034_3_gram387_left.bind (run row27034Orientation.signs 3 0x61b0b430b310) = box27034_3_gram388_run0 :=
  box27034_3_gram388_run0_eq

private def box27034_3_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram388_run0 0 0 4 6 (-63937605559043) false).map Grid.toRows)
private def box27034_3_gram388_left : Option (Grid 12) := box27034_3_gram388_leftRows.map Grid.ofRows
private theorem box27034_3_gram388_left_eq : splitChild? row27034Orientation.signs box27034_3_gram388_run0 0 0 4 6 (-63937605559043) false = box27034_3_gram388_left := by decide +kernel

private def box27034_3_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram388_run0 0 0 4 6 (-63937605559043) true).map Grid.toRows)
private def box27034_3_gram388_right : Option (Grid 12) := box27034_3_gram388_rightRows.map Grid.ofRows
private theorem box27034_3_gram388_right_eq : splitChild? row27034Orientation.signs box27034_3_gram388_run0 0 0 4 6 (-63937605559043) true = box27034_3_gram388_right := by decide +kernel

private theorem box27034_3_gram389_run : box27034_3_gram388_left.bind (run row27034Orientation.signs 0 0x0) = box27034_3_gram388_left :=
  run_from_zero row27034Orientation.signs 0 box27034_3_gram388_left

private def box27034_3_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram388_left 0 0 0 6 (63937605559042) false).map Grid.toRows)
private def box27034_3_gram389_left : Option (Grid 12) := box27034_3_gram389_leftRows.map Grid.ofRows
private theorem box27034_3_gram389_left_eq : splitChild? row27034Orientation.signs box27034_3_gram388_left 0 0 0 6 (63937605559042) false = box27034_3_gram389_left := by decide +kernel

private def box27034_3_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram388_left 0 0 0 6 (63937605559042) true).map Grid.toRows)
private def box27034_3_gram389_right : Option (Grid 12) := box27034_3_gram389_rightRows.map Grid.ofRows
private theorem box27034_3_gram389_right_eq : splitChild? row27034Orientation.signs box27034_3_gram388_left 0 0 0 6 (63937605559042) true = box27034_3_gram389_right := by decide +kernel

private def box27034_3_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram389_left.bind (run row27034Orientation.signs 7 0x40b6b46363406310614363406320))).map Grid.toRows)
private def box27034_3_gram390_run0 : Option (Grid 12) := box27034_3_gram390_run0Rows.map Grid.ofRows
private theorem box27034_3_gram390_run0_eq : (box27034_3_gram389_left.bind (run row27034Orientation.signs 7 0x40b6b46363406310614363406320)) = box27034_3_gram390_run0 := by decide +kernel

private theorem box27034_3_gram390_run : box27034_3_gram389_left.bind (run row27034Orientation.signs 7 0x40b6b46363406310614363406320) = box27034_3_gram390_run0 :=
  box27034_3_gram390_run0_eq

def box27034_3_gram390 : Tree 12 := .close 7 0x40b6b46363406310614363406320
private theorem box27034_3_gram390_checked : box27034_3_gram390.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram389_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram390_run (by decide +kernel)

private def box27034_3_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram389_right.bind (run row27034Orientation.signs 12 0x40624231216061404210321061b021b0b14042b6b460b260))).map Grid.toRows)
private def box27034_3_gram391_run0 : Option (Grid 12) := box27034_3_gram391_run0Rows.map Grid.ofRows
private theorem box27034_3_gram391_run0_eq : (box27034_3_gram389_right.bind (run row27034Orientation.signs 12 0x40624231216061404210321061b021b0b14042b6b460b260)) = box27034_3_gram391_run0 := by decide +kernel

private theorem box27034_3_gram391_run : box27034_3_gram389_right.bind (run row27034Orientation.signs 12 0x40624231216061404210321061b021b0b14042b6b460b260) = box27034_3_gram391_run0 :=
  box27034_3_gram391_run0_eq

def box27034_3_gram391 : Tree 12 := .close 12 0x40624231216061404210321061b021b0b14042b6b460b260
private theorem box27034_3_gram391_checked : box27034_3_gram391.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram389_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram391_run (by decide +kernel)

def box27034_3_gram389 : Tree 12 := .split 0 0x0 0 6 (63937605559042) box27034_3_gram390 box27034_3_gram391
private theorem box27034_3_gram389_checked : box27034_3_gram389.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram388_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram389_run box27034_3_gram389_left_eq box27034_3_gram389_right_eq box27034_3_gram390_checked box27034_3_gram391_checked

private def box27034_3_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram388_right.bind (run row27034Orientation.signs 8 0xb463634161b0b14063106143b4606340))).map Grid.toRows)
private def box27034_3_gram392_run0 : Option (Grid 12) := box27034_3_gram392_run0Rows.map Grid.ofRows
private theorem box27034_3_gram392_run0_eq : (box27034_3_gram388_right.bind (run row27034Orientation.signs 8 0xb463634161b0b14063106143b4606340)) = box27034_3_gram392_run0 := by decide +kernel

private theorem box27034_3_gram392_run : box27034_3_gram388_right.bind (run row27034Orientation.signs 8 0xb463634161b0b14063106143b4606340) = box27034_3_gram392_run0 :=
  box27034_3_gram392_run0_eq

def box27034_3_gram392 : Tree 12 := .close 8 0xb463634161b0b14063106143b4606340
private theorem box27034_3_gram392_checked : box27034_3_gram392.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram388_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram392_run (by decide +kernel)

def box27034_3_gram388 : Tree 12 := .split 3 0x61b0b430b310 4 6 (-63937605559043) box27034_3_gram389 box27034_3_gram392
private theorem box27034_3_gram388_checked : box27034_3_gram388.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram387_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram388_run box27034_3_gram388_left_eq box27034_3_gram388_right_eq box27034_3_gram389_checked box27034_3_gram392_checked

private def box27034_3_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram387_right.bind (run row27034Orientation.signs 6 0x80b3b31063b0b260b430b120))).map Grid.toRows)
private def box27034_3_gram393_run0 : Option (Grid 12) := box27034_3_gram393_run0Rows.map Grid.ofRows
private theorem box27034_3_gram393_run0_eq : (box27034_3_gram387_right.bind (run row27034Orientation.signs 6 0x80b3b31063b0b260b430b120)) = box27034_3_gram393_run0 := by decide +kernel

private theorem box27034_3_gram393_run : box27034_3_gram387_right.bind (run row27034Orientation.signs 6 0x80b3b31063b0b260b430b120) = box27034_3_gram393_run0 :=
  box27034_3_gram393_run0_eq

private def box27034_3_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram393_run0 0 0 4 6 (-63937605559043) false).map Grid.toRows)
private def box27034_3_gram393_left : Option (Grid 12) := box27034_3_gram393_leftRows.map Grid.ofRows
private theorem box27034_3_gram393_left_eq : splitChild? row27034Orientation.signs box27034_3_gram393_run0 0 0 4 6 (-63937605559043) false = box27034_3_gram393_left := by decide +kernel

private def box27034_3_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram393_run0 0 0 4 6 (-63937605559043) true).map Grid.toRows)
private def box27034_3_gram393_right : Option (Grid 12) := box27034_3_gram393_rightRows.map Grid.ofRows
private theorem box27034_3_gram393_right_eq : splitChild? row27034Orientation.signs box27034_3_gram393_run0 0 0 4 6 (-63937605559043) true = box27034_3_gram393_right := by decide +kernel

private def box27034_3_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram393_left.bind (run row27034Orientation.signs 9 0x63b86143864084b6864084b663b486406140))).map Grid.toRows)
private def box27034_3_gram394_run0 : Option (Grid 12) := box27034_3_gram394_run0Rows.map Grid.ofRows
private theorem box27034_3_gram394_run0_eq : (box27034_3_gram393_left.bind (run row27034Orientation.signs 9 0x63b86143864084b6864084b663b486406140)) = box27034_3_gram394_run0 := by decide +kernel

private theorem box27034_3_gram394_run : box27034_3_gram393_left.bind (run row27034Orientation.signs 9 0x63b86143864084b6864084b663b486406140) = box27034_3_gram394_run0 :=
  box27034_3_gram394_run0_eq

private def box27034_3_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram394_run0 0 0 0 6 (63937605559042) false).map Grid.toRows)
private def box27034_3_gram394_left : Option (Grid 12) := box27034_3_gram394_leftRows.map Grid.ofRows
private theorem box27034_3_gram394_left_eq : splitChild? row27034Orientation.signs box27034_3_gram394_run0 0 0 0 6 (63937605559042) false = box27034_3_gram394_left := by decide +kernel

private def box27034_3_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram394_run0 0 0 0 6 (63937605559042) true).map Grid.toRows)
private def box27034_3_gram394_right : Option (Grid 12) := box27034_3_gram394_rightRows.map Grid.ofRows
private theorem box27034_3_gram394_right_eq : splitChild? row27034Orientation.signs box27034_3_gram394_run0 0 0 0 6 (63937605559042) true = box27034_3_gram394_right := by decide +kernel

private def box27034_3_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram394_left.bind (run row27034Orientation.signs 3 0xb46363406310))).map Grid.toRows)
private def box27034_3_gram395_run0 : Option (Grid 12) := box27034_3_gram395_run0Rows.map Grid.ofRows
private theorem box27034_3_gram395_run0_eq : (box27034_3_gram394_left.bind (run row27034Orientation.signs 3 0xb46363406310)) = box27034_3_gram395_run0 := by decide +kernel

private theorem box27034_3_gram395_run : box27034_3_gram394_left.bind (run row27034Orientation.signs 3 0xb46363406310) = box27034_3_gram395_run0 :=
  box27034_3_gram395_run0_eq

def box27034_3_gram395 : Tree 12 := .close 3 0xb46363406310
private theorem box27034_3_gram395_checked : box27034_3_gram395.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram394_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram395_run (by decide +kernel)

private def box27034_3_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram394_right.bind (run row27034Orientation.signs 12 0x1063614361b0b1606340631063b4b463b1436143b4606340))).map Grid.toRows)
private def box27034_3_gram396_run0 : Option (Grid 12) := box27034_3_gram396_run0Rows.map Grid.ofRows
private theorem box27034_3_gram396_run0_eq : (box27034_3_gram394_right.bind (run row27034Orientation.signs 12 0x1063614361b0b1606340631063b4b463b1436143b4606340)) = box27034_3_gram396_run0 := by decide +kernel

private theorem box27034_3_gram396_run : box27034_3_gram394_right.bind (run row27034Orientation.signs 12 0x1063614361b0b1606340631063b4b463b1436143b4606340) = box27034_3_gram396_run0 :=
  box27034_3_gram396_run0_eq

def box27034_3_gram396 : Tree 12 := .close 12 0x1063614361b0b1606340631063b4b463b1436143b4606340
private theorem box27034_3_gram396_checked : box27034_3_gram396.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram394_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram396_run (by decide +kernel)

def box27034_3_gram394 : Tree 12 := .split 9 0x63b86143864084b6864084b663b486406140 0 6 (63937605559042) box27034_3_gram395 box27034_3_gram396
private theorem box27034_3_gram394_checked : box27034_3_gram394.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram393_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram394_run box27034_3_gram394_left_eq box27034_3_gram394_right_eq box27034_3_gram395_checked box27034_3_gram396_checked

private def box27034_3_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram393_right.bind (run row27034Orientation.signs 8 0x43212140213042b632b663b4b4636340))).map Grid.toRows)
private def box27034_3_gram397_run0 : Option (Grid 12) := box27034_3_gram397_run0Rows.map Grid.ofRows
private theorem box27034_3_gram397_run0_eq : (box27034_3_gram393_right.bind (run row27034Orientation.signs 8 0x43212140213042b632b663b4b4636340)) = box27034_3_gram397_run0 := by decide +kernel

private theorem box27034_3_gram397_run : box27034_3_gram393_right.bind (run row27034Orientation.signs 8 0x43212140213042b632b663b4b4636340) = box27034_3_gram397_run0 :=
  box27034_3_gram397_run0_eq

def box27034_3_gram397 : Tree 12 := .close 8 0x43212140213042b632b663b4b4636340
private theorem box27034_3_gram397_checked : box27034_3_gram397.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram393_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram397_run (by decide +kernel)

def box27034_3_gram393 : Tree 12 := .split 6 0x80b3b31063b0b260b430b120 4 6 (-63937605559043) box27034_3_gram394 box27034_3_gram397
private theorem box27034_3_gram393_checked : box27034_3_gram393.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram387_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram393_run box27034_3_gram393_left_eq box27034_3_gram393_right_eq box27034_3_gram394_checked box27034_3_gram397_checked

def box27034_3_gram387 : Tree 12 := .split 0 0x0 0 11 (157668142971433) box27034_3_gram388 box27034_3_gram393
private theorem box27034_3_gram387_checked : box27034_3_gram387.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram319_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram387_run box27034_3_gram387_left_eq box27034_3_gram387_right_eq box27034_3_gram388_checked box27034_3_gram393_checked

def box27034_3_gram319 : Tree 12 := .split 1 0x6320 4 6 (-111046945961444) box27034_3_gram320 box27034_3_gram387
theorem box27034_3_gram319_checked : box27034_3_gram319.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram318_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram319_run box27034_3_gram319_left_eq box27034_3_gram319_right_eq box27034_3_gram320_checked box27034_3_gram387_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
