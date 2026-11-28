module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

/-! # Gram checks for row 27686 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_1_gram322_run : box27686_1_gram321_left.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram321_left :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram321_left

private def box27686_1_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram321_left 0 0 1 10 (61648127543458) false).map Grid.toRows)
private def box27686_1_gram322_left : Option (Grid 12) := box27686_1_gram322_leftRows.map Grid.ofRows
private theorem box27686_1_gram322_left_eq : splitChild? row27686Orientation.signs box27686_1_gram321_left 0 0 1 10 (61648127543458) false = box27686_1_gram322_left := by decide +kernel

private def box27686_1_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram321_left 0 0 1 10 (61648127543458) true).map Grid.toRows)
private def box27686_1_gram322_right : Option (Grid 12) := box27686_1_gram322_rightRows.map Grid.ofRows
private theorem box27686_1_gram322_right_eq : splitChild? row27686Orientation.signs box27686_1_gram321_left 0 0 1 10 (61648127543458) true = box27686_1_gram322_right := by decide +kernel

private theorem box27686_1_gram323_run : box27686_1_gram322_left.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram322_left :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram322_left

private def box27686_1_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram322_left 0 0 3 7 (34148023756720) false).map Grid.toRows)
private def box27686_1_gram323_left : Option (Grid 12) := box27686_1_gram323_leftRows.map Grid.ofRows
private theorem box27686_1_gram323_left_eq : splitChild? row27686Orientation.signs box27686_1_gram322_left 0 0 3 7 (34148023756720) false = box27686_1_gram323_left := by decide +kernel

private def box27686_1_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram322_left 0 0 3 7 (34148023756720) true).map Grid.toRows)
private def box27686_1_gram323_right : Option (Grid 12) := box27686_1_gram323_rightRows.map Grid.ofRows
private theorem box27686_1_gram323_right_eq : splitChild? row27686Orientation.signs box27686_1_gram322_left 0 0 3 7 (34148023756720) true = box27686_1_gram323_right := by decide +kernel

private theorem box27686_1_gram324_run : box27686_1_gram323_left.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram323_left :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram323_left

private def box27686_1_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram323_left 0 0 1 7 (-85399659460456) false).map Grid.toRows)
private def box27686_1_gram324_left : Option (Grid 12) := box27686_1_gram324_leftRows.map Grid.ofRows
private theorem box27686_1_gram324_left_eq : splitChild? row27686Orientation.signs box27686_1_gram323_left 0 0 1 7 (-85399659460456) false = box27686_1_gram324_left := by decide +kernel

private def box27686_1_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram323_left 0 0 1 7 (-85399659460456) true).map Grid.toRows)
private def box27686_1_gram324_right : Option (Grid 12) := box27686_1_gram324_rightRows.map Grid.ofRows
private theorem box27686_1_gram324_right_eq : splitChild? row27686Orientation.signs box27686_1_gram323_left 0 0 1 7 (-85399659460456) true = box27686_1_gram324_right := by decide +kernel

private def box27686_1_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram324_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_1_gram325_run0 : Option (Grid 12) := box27686_1_gram325_run0Rows.map Grid.ofRows
private theorem box27686_1_gram325_run0_eq : (box27686_1_gram324_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_1_gram325_run0 := by decide +kernel

private theorem box27686_1_gram325_run : box27686_1_gram324_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_1_gram325_run0 :=
  box27686_1_gram325_run0_eq

private def box27686_1_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram325_run0 0 0 1 10 (37896595626460) false).map Grid.toRows)
private def box27686_1_gram325_left : Option (Grid 12) := box27686_1_gram325_leftRows.map Grid.ofRows
private theorem box27686_1_gram325_left_eq : splitChild? row27686Orientation.signs box27686_1_gram325_run0 0 0 1 10 (37896595626460) false = box27686_1_gram325_left := by decide +kernel

private def box27686_1_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram325_run0 0 0 1 10 (37896595626460) true).map Grid.toRows)
private def box27686_1_gram325_right : Option (Grid 12) := box27686_1_gram325_rightRows.map Grid.ofRows
private theorem box27686_1_gram325_right_eq : splitChild? row27686Orientation.signs box27686_1_gram325_run0 0 0 1 10 (37896595626460) true = box27686_1_gram325_right := by decide +kernel

private def box27686_1_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram325_left.bind (run row27686Orientation.signs 7 0x84909840983084a7807387a1a471))).map Grid.toRows)
private def box27686_1_gram326_run0 : Option (Grid 12) := box27686_1_gram326_run0Rows.map Grid.ofRows
private theorem box27686_1_gram326_run0_eq : (box27686_1_gram325_left.bind (run row27686Orientation.signs 7 0x84909840983084a7807387a1a471)) = box27686_1_gram326_run0 := by decide +kernel

private theorem box27686_1_gram326_run : box27686_1_gram325_left.bind (run row27686Orientation.signs 7 0x84909840983084a7807387a1a471) = box27686_1_gram326_run0 :=
  box27686_1_gram326_run0_eq

def box27686_1_gram326 : Tree 12 := .close 7 0x84909840983084a7807387a1a471
private theorem box27686_1_gram326_checked : box27686_1_gram326.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram325_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram326_run (by decide +kernel)

private def box27686_1_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram325_right.bind (run row27686Orientation.signs 8 0x874184909840983084a7807387a1a471))).map Grid.toRows)
private def box27686_1_gram327_run0 : Option (Grid 12) := box27686_1_gram327_run0Rows.map Grid.ofRows
private theorem box27686_1_gram327_run0_eq : (box27686_1_gram325_right.bind (run row27686Orientation.signs 8 0x874184909840983084a7807387a1a471)) = box27686_1_gram327_run0 := by decide +kernel

private theorem box27686_1_gram327_run : box27686_1_gram325_right.bind (run row27686Orientation.signs 8 0x874184909840983084a7807387a1a471) = box27686_1_gram327_run0 :=
  box27686_1_gram327_run0_eq

def box27686_1_gram327 : Tree 12 := .close 8 0x874184909840983084a7807387a1a471
private theorem box27686_1_gram327_checked : box27686_1_gram327.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram325_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram327_run (by decide +kernel)

def box27686_1_gram325 : Tree 12 := .split 2 0x84717031 1 10 (37896595626460) box27686_1_gram326 box27686_1_gram327
private theorem box27686_1_gram325_checked : box27686_1_gram325.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram324_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram325_run box27686_1_gram325_left_eq box27686_1_gram325_right_eq box27686_1_gram326_checked box27686_1_gram327_checked

private def box27686_1_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram324_right.bind (run row27686Orientation.signs 10 0x87418490984084a78173807387a1a47184717031))).map Grid.toRows)
private def box27686_1_gram328_run0 : Option (Grid 12) := box27686_1_gram328_run0Rows.map Grid.ofRows
private theorem box27686_1_gram328_run0_eq : (box27686_1_gram324_right.bind (run row27686Orientation.signs 10 0x87418490984084a78173807387a1a47184717031)) = box27686_1_gram328_run0 := by decide +kernel

private theorem box27686_1_gram328_run : box27686_1_gram324_right.bind (run row27686Orientation.signs 10 0x87418490984084a78173807387a1a47184717031) = box27686_1_gram328_run0 :=
  box27686_1_gram328_run0_eq

def box27686_1_gram328 : Tree 12 := .close 10 0x87418490984084a78173807387a1a47184717031
private theorem box27686_1_gram328_checked : box27686_1_gram328.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram324_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram328_run (by decide +kernel)

def box27686_1_gram324 : Tree 12 := .split 0 0x0 1 7 (-85399659460456) box27686_1_gram325 box27686_1_gram328
private theorem box27686_1_gram324_checked : box27686_1_gram324.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram323_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram324_run box27686_1_gram324_left_eq box27686_1_gram324_right_eq box27686_1_gram325_checked box27686_1_gram328_checked

private theorem box27686_1_gram329_run : box27686_1_gram323_right.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram323_right :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram323_right

private def box27686_1_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram323_right 0 0 1 7 (-85399659460456) false).map Grid.toRows)
private def box27686_1_gram329_left : Option (Grid 12) := box27686_1_gram329_leftRows.map Grid.ofRows
private theorem box27686_1_gram329_left_eq : splitChild? row27686Orientation.signs box27686_1_gram323_right 0 0 1 7 (-85399659460456) false = box27686_1_gram329_left := by decide +kernel

private def box27686_1_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram323_right 0 0 1 7 (-85399659460456) true).map Grid.toRows)
private def box27686_1_gram329_right : Option (Grid 12) := box27686_1_gram329_rightRows.map Grid.ofRows
private theorem box27686_1_gram329_right_eq : splitChild? row27686Orientation.signs box27686_1_gram323_right 0 0 1 7 (-85399659460456) true = box27686_1_gram329_right := by decide +kernel

private def box27686_1_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram329_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_1_gram330_run0 : Option (Grid 12) := box27686_1_gram330_run0Rows.map Grid.ofRows
private theorem box27686_1_gram330_run0_eq : (box27686_1_gram329_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_1_gram330_run0 := by decide +kernel

private theorem box27686_1_gram330_run : box27686_1_gram329_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_1_gram330_run0 :=
  box27686_1_gram330_run0_eq

private def box27686_1_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram330_run0 0 0 1 10 (37896595626460) false).map Grid.toRows)
private def box27686_1_gram330_left : Option (Grid 12) := box27686_1_gram330_leftRows.map Grid.ofRows
private theorem box27686_1_gram330_left_eq : splitChild? row27686Orientation.signs box27686_1_gram330_run0 0 0 1 10 (37896595626460) false = box27686_1_gram330_left := by decide +kernel

private def box27686_1_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram330_run0 0 0 1 10 (37896595626460) true).map Grid.toRows)
private def box27686_1_gram330_right : Option (Grid 12) := box27686_1_gram330_rightRows.map Grid.ofRows
private theorem box27686_1_gram330_right_eq : splitChild? row27686Orientation.signs box27686_1_gram330_run0 0 0 1 10 (37896595626460) true = box27686_1_gram330_right := by decide +kernel

private def box27686_1_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram330_left.bind (run row27686Orientation.signs 7 0x84909840983084a7807387a1a471))).map Grid.toRows)
private def box27686_1_gram331_run0 : Option (Grid 12) := box27686_1_gram331_run0Rows.map Grid.ofRows
private theorem box27686_1_gram331_run0_eq : (box27686_1_gram330_left.bind (run row27686Orientation.signs 7 0x84909840983084a7807387a1a471)) = box27686_1_gram331_run0 := by decide +kernel

private theorem box27686_1_gram331_run : box27686_1_gram330_left.bind (run row27686Orientation.signs 7 0x84909840983084a7807387a1a471) = box27686_1_gram331_run0 :=
  box27686_1_gram331_run0_eq

def box27686_1_gram331 : Tree 12 := .close 7 0x84909840983084a7807387a1a471
private theorem box27686_1_gram331_checked : box27686_1_gram331.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram330_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram331_run (by decide +kernel)

private def box27686_1_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram330_right.bind (run row27686Orientation.signs 7 0x84909840983084a7807387a1a471))).map Grid.toRows)
private def box27686_1_gram332_run0 : Option (Grid 12) := box27686_1_gram332_run0Rows.map Grid.ofRows
private theorem box27686_1_gram332_run0_eq : (box27686_1_gram330_right.bind (run row27686Orientation.signs 7 0x84909840983084a7807387a1a471)) = box27686_1_gram332_run0 := by decide +kernel

private theorem box27686_1_gram332_run : box27686_1_gram330_right.bind (run row27686Orientation.signs 7 0x84909840983084a7807387a1a471) = box27686_1_gram332_run0 :=
  box27686_1_gram332_run0_eq

def box27686_1_gram332 : Tree 12 := .close 7 0x84909840983084a7807387a1a471
private theorem box27686_1_gram332_checked : box27686_1_gram332.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram330_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram332_run (by decide +kernel)

def box27686_1_gram330 : Tree 12 := .split 1 0x7031 1 10 (37896595626460) box27686_1_gram331 box27686_1_gram332
private theorem box27686_1_gram330_checked : box27686_1_gram330.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram329_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram330_run box27686_1_gram330_left_eq box27686_1_gram330_right_eq box27686_1_gram331_checked box27686_1_gram332_checked

private def box27686_1_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram329_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a1a47184717031))).map Grid.toRows)
private def box27686_1_gram333_run0 : Option (Grid 12) := box27686_1_gram333_run0Rows.map Grid.ofRows
private theorem box27686_1_gram333_run0_eq : (box27686_1_gram329_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a1a47184717031)) = box27686_1_gram333_run0 := by decide +kernel

private theorem box27686_1_gram333_run : box27686_1_gram329_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a1a47184717031) = box27686_1_gram333_run0 :=
  box27686_1_gram333_run0_eq

def box27686_1_gram333 : Tree 12 := .close 9 0x87418490984084a7807387a1a47184717031
private theorem box27686_1_gram333_checked : box27686_1_gram333.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram329_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram333_run (by decide +kernel)

def box27686_1_gram329 : Tree 12 := .split 0 0x0 1 7 (-85399659460456) box27686_1_gram330 box27686_1_gram333
private theorem box27686_1_gram329_checked : box27686_1_gram329.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram323_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram329_run box27686_1_gram329_left_eq box27686_1_gram329_right_eq box27686_1_gram330_checked box27686_1_gram333_checked

def box27686_1_gram323 : Tree 12 := .split 0 0x0 3 7 (34148023756720) box27686_1_gram324 box27686_1_gram329
private theorem box27686_1_gram323_checked : box27686_1_gram323.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram322_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram323_run box27686_1_gram323_left_eq box27686_1_gram323_right_eq box27686_1_gram324_checked box27686_1_gram329_checked

private def box27686_1_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram322_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_1_gram334_run0 : Option (Grid 12) := box27686_1_gram334_run0Rows.map Grid.ofRows
private theorem box27686_1_gram334_run0_eq : (box27686_1_gram322_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_1_gram334_run0 := by decide +kernel

private theorem box27686_1_gram334_run : box27686_1_gram322_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_1_gram334_run0 :=
  box27686_1_gram334_run0_eq

private def box27686_1_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram334_run0 0 0 3 7 (34148023756720) false).map Grid.toRows)
private def box27686_1_gram334_left : Option (Grid 12) := box27686_1_gram334_leftRows.map Grid.ofRows
private theorem box27686_1_gram334_left_eq : splitChild? row27686Orientation.signs box27686_1_gram334_run0 0 0 3 7 (34148023756720) false = box27686_1_gram334_left := by decide +kernel

private def box27686_1_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram334_run0 0 0 3 7 (34148023756720) true).map Grid.toRows)
private def box27686_1_gram334_right : Option (Grid 12) := box27686_1_gram334_rightRows.map Grid.ofRows
private theorem box27686_1_gram334_right_eq : splitChild? row27686Orientation.signs box27686_1_gram334_run0 0 0 3 7 (34148023756720) true = box27686_1_gram334_right := by decide +kernel

private theorem box27686_1_gram335_run : box27686_1_gram334_left.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram334_left :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram334_left

private def box27686_1_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram334_left 0 0 1 7 (-85399659460456) false).map Grid.toRows)
private def box27686_1_gram335_left : Option (Grid 12) := box27686_1_gram335_leftRows.map Grid.ofRows
private theorem box27686_1_gram335_left_eq : splitChild? row27686Orientation.signs box27686_1_gram334_left 0 0 1 7 (-85399659460456) false = box27686_1_gram335_left := by decide +kernel

private def box27686_1_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram334_left 0 0 1 7 (-85399659460456) true).map Grid.toRows)
private def box27686_1_gram335_right : Option (Grid 12) := box27686_1_gram335_rightRows.map Grid.ofRows
private theorem box27686_1_gram335_right_eq : splitChild? row27686Orientation.signs box27686_1_gram334_left 0 0 1 7 (-85399659460456) true = box27686_1_gram335_right := by decide +kernel

private def box27686_1_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram335_left.bind (run row27686Orientation.signs 6 0x8493437143515471a3717031))).map Grid.toRows)
private def box27686_1_gram336_run0 : Option (Grid 12) := box27686_1_gram336_run0Rows.map Grid.ofRows
private theorem box27686_1_gram336_run0_eq : (box27686_1_gram335_left.bind (run row27686Orientation.signs 6 0x8493437143515471a3717031)) = box27686_1_gram336_run0 := by decide +kernel

private theorem box27686_1_gram336_run : box27686_1_gram335_left.bind (run row27686Orientation.signs 6 0x8493437143515471a3717031) = box27686_1_gram336_run0 :=
  box27686_1_gram336_run0_eq

private def box27686_1_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram336_run0 0 0 1 10 (85399659460456) false).map Grid.toRows)
private def box27686_1_gram336_left : Option (Grid 12) := box27686_1_gram336_leftRows.map Grid.ofRows
private theorem box27686_1_gram336_left_eq : splitChild? row27686Orientation.signs box27686_1_gram336_run0 0 0 1 10 (85399659460456) false = box27686_1_gram336_left := by decide +kernel

private def box27686_1_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram336_run0 0 0 1 10 (85399659460456) true).map Grid.toRows)
private def box27686_1_gram336_right : Option (Grid 12) := box27686_1_gram336_rightRows.map Grid.ofRows
private theorem box27686_1_gram336_right_eq : splitChild? row27686Orientation.signs box27686_1_gram336_run0 0 0 1 10 (85399659460456) true = box27686_1_gram336_right := by decide +kernel

private def box27686_1_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram336_left.bind (run row27686Orientation.signs 8 0x8741849098408473807387a187a3a371))).map Grid.toRows)
private def box27686_1_gram337_run0 : Option (Grid 12) := box27686_1_gram337_run0Rows.map Grid.ofRows
private theorem box27686_1_gram337_run0_eq : (box27686_1_gram336_left.bind (run row27686Orientation.signs 8 0x8741849098408473807387a187a3a371)) = box27686_1_gram337_run0 := by decide +kernel

private theorem box27686_1_gram337_run : box27686_1_gram336_left.bind (run row27686Orientation.signs 8 0x8741849098408473807387a187a3a371) = box27686_1_gram337_run0 :=
  box27686_1_gram337_run0_eq

def box27686_1_gram337 : Tree 12 := .close 8 0x8741849098408473807387a187a3a371
private theorem box27686_1_gram337_checked : box27686_1_gram337.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram336_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram337_run (by decide +kernel)

private def box27686_1_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram336_right.bind (run row27686Orientation.signs 12 0x81748490984084a58573807387a187a375a154a1a471a341))).map Grid.toRows)
private def box27686_1_gram338_run0 : Option (Grid 12) := box27686_1_gram338_run0Rows.map Grid.ofRows
private theorem box27686_1_gram338_run0_eq : (box27686_1_gram336_right.bind (run row27686Orientation.signs 12 0x81748490984084a58573807387a187a375a154a1a471a341)) = box27686_1_gram338_run0 := by decide +kernel

private theorem box27686_1_gram338_run : box27686_1_gram336_right.bind (run row27686Orientation.signs 12 0x81748490984084a58573807387a187a375a154a1a471a341) = box27686_1_gram338_run0 :=
  box27686_1_gram338_run0_eq

def box27686_1_gram338 : Tree 12 := .close 12 0x81748490984084a58573807387a187a375a154a1a471a341
private theorem box27686_1_gram338_checked : box27686_1_gram338.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram336_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram338_run (by decide +kernel)

def box27686_1_gram336 : Tree 12 := .split 6 0x8493437143515471a3717031 1 10 (85399659460456) box27686_1_gram337 box27686_1_gram338
private theorem box27686_1_gram336_checked : box27686_1_gram336.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram335_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram336_run box27686_1_gram336_left_eq box27686_1_gram336_right_eq box27686_1_gram337_checked box27686_1_gram338_checked

private def box27686_1_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram335_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_1_gram339_run0 : Option (Grid 12) := box27686_1_gram339_run0Rows.map Grid.ofRows
private theorem box27686_1_gram339_run0_eq : (box27686_1_gram335_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_1_gram339_run0 := by decide +kernel

private theorem box27686_1_gram339_run : box27686_1_gram335_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_1_gram339_run0 :=
  box27686_1_gram339_run0_eq

private def box27686_1_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram339_run0 0 0 1 10 (85399659460456) false).map Grid.toRows)
private def box27686_1_gram339_left : Option (Grid 12) := box27686_1_gram339_leftRows.map Grid.ofRows
private theorem box27686_1_gram339_left_eq : splitChild? row27686Orientation.signs box27686_1_gram339_run0 0 0 1 10 (85399659460456) false = box27686_1_gram339_left := by decide +kernel

private def box27686_1_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram339_run0 0 0 1 10 (85399659460456) true).map Grid.toRows)
private def box27686_1_gram339_right : Option (Grid 12) := box27686_1_gram339_rightRows.map Grid.ofRows
private theorem box27686_1_gram339_right_eq : splitChild? row27686Orientation.signs box27686_1_gram339_run0 0 0 1 10 (85399659460456) true = box27686_1_gram339_right := by decide +kernel

private def box27686_1_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram339_left.bind (run row27686Orientation.signs 12 0x9174978387a1974191809840983084a78173807387a1a471))).map Grid.toRows)
private def box27686_1_gram340_run0 : Option (Grid 12) := box27686_1_gram340_run0Rows.map Grid.ofRows
private theorem box27686_1_gram340_run0_eq : (box27686_1_gram339_left.bind (run row27686Orientation.signs 12 0x9174978387a1974191809840983084a78173807387a1a471)) = box27686_1_gram340_run0 := by decide +kernel

private theorem box27686_1_gram340_run : box27686_1_gram339_left.bind (run row27686Orientation.signs 12 0x9174978387a1974191809840983084a78173807387a1a471) = box27686_1_gram340_run0 :=
  box27686_1_gram340_run0_eq

def box27686_1_gram340 : Tree 12 := .close 12 0x9174978387a1974191809840983084a78173807387a1a471
private theorem box27686_1_gram340_checked : box27686_1_gram340.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram339_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram340_run (by decide +kernel)

private def box27686_1_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram339_right.bind (run row27686Orientation.signs 32 0xa981a97198719731819098107194917497839173807387a190318190918098108094917484939783807387a184719840981084a58493857381738073914387a1547153714371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_1_gram341_run0 : Option (Grid 12) := box27686_1_gram341_run0Rows.map Grid.ofRows
private theorem box27686_1_gram341_run0_eq : (box27686_1_gram339_right.bind (run row27686Orientation.signs 32 0xa981a97198719731819098107194917497839173807387a190318190918098108094917484939783807387a184719840981084a58493857381738073914387a1547153714371437587a375a154a1a471a371)) = box27686_1_gram341_run0 := by decide +kernel

private def box27686_1_gram341_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram341_run0.bind (run row27686Orientation.signs 9 0xa981a9719871973181909810719491749783))).map Grid.toRows)
private def box27686_1_gram341_run32 : Option (Grid 12) := box27686_1_gram341_run32Rows.map Grid.ofRows
private theorem box27686_1_gram341_run32_eq : (box27686_1_gram341_run0.bind (run row27686Orientation.signs 9 0xa981a9719871973181909810719491749783)) = box27686_1_gram341_run32 := by decide +kernel

private theorem box27686_1_gram341_run : box27686_1_gram339_right.bind (run row27686Orientation.signs 41 0xa981a97198719731819098107194917497839173807387a190318190918098108094917484939783807387a184719840981084a58493857381738073914387a1547153714371437587a375a154a1a471a371) = box27686_1_gram341_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xa981a97198719731819098107194917497839173807387a190318190918098108094917484939783807387a184719840981084a58493857381738073914387a1547153714371437587a375a154a1a471a371 box27686_1_gram341_run0_eq (box27686_1_gram341_run32_eq)

def box27686_1_gram341 : Tree 12 := .close 41 0xa981a97198719731819098107194917497839173807387a190318190918098108094917484939783807387a184719840981084a58493857381738073914387a1547153714371437587a375a154a1a471a371
private theorem box27686_1_gram341_checked : box27686_1_gram341.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram339_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram341_run (by decide +kernel)

def box27686_1_gram339 : Tree 12 := .split 2 0x84717031 1 10 (85399659460456) box27686_1_gram340 box27686_1_gram341
private theorem box27686_1_gram339_checked : box27686_1_gram339.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram335_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram339_run box27686_1_gram339_left_eq box27686_1_gram339_right_eq box27686_1_gram340_checked box27686_1_gram341_checked

def box27686_1_gram335 : Tree 12 := .split 0 0x0 1 7 (-85399659460456) box27686_1_gram336 box27686_1_gram339
private theorem box27686_1_gram335_checked : box27686_1_gram335.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram334_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram335_run box27686_1_gram335_left_eq box27686_1_gram335_right_eq box27686_1_gram336_checked box27686_1_gram339_checked

private theorem box27686_1_gram342_run : box27686_1_gram334_right.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram334_right :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram334_right

private def box27686_1_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram334_right 0 0 1 7 (-85399659460456) false).map Grid.toRows)
private def box27686_1_gram342_left : Option (Grid 12) := box27686_1_gram342_leftRows.map Grid.ofRows
private theorem box27686_1_gram342_left_eq : splitChild? row27686Orientation.signs box27686_1_gram334_right 0 0 1 7 (-85399659460456) false = box27686_1_gram342_left := by decide +kernel

private def box27686_1_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram334_right 0 0 1 7 (-85399659460456) true).map Grid.toRows)
private def box27686_1_gram342_right : Option (Grid 12) := box27686_1_gram342_rightRows.map Grid.ofRows
private theorem box27686_1_gram342_right_eq : splitChild? row27686Orientation.signs box27686_1_gram334_right 0 0 1 7 (-85399659460456) true = box27686_1_gram342_right := by decide +kernel

private def box27686_1_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram342_left.bind (run row27686Orientation.signs 6 0x849343714351a47154717031))).map Grid.toRows)
private def box27686_1_gram343_run0 : Option (Grid 12) := box27686_1_gram343_run0Rows.map Grid.ofRows
private theorem box27686_1_gram343_run0_eq : (box27686_1_gram342_left.bind (run row27686Orientation.signs 6 0x849343714351a47154717031)) = box27686_1_gram343_run0 := by decide +kernel

private theorem box27686_1_gram343_run : box27686_1_gram342_left.bind (run row27686Orientation.signs 6 0x849343714351a47154717031) = box27686_1_gram343_run0 :=
  box27686_1_gram343_run0_eq

private def box27686_1_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram343_run0 0 0 1 10 (85399659460456) false).map Grid.toRows)
private def box27686_1_gram343_left : Option (Grid 12) := box27686_1_gram343_leftRows.map Grid.ofRows
private theorem box27686_1_gram343_left_eq : splitChild? row27686Orientation.signs box27686_1_gram343_run0 0 0 1 10 (85399659460456) false = box27686_1_gram343_left := by decide +kernel

private def box27686_1_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram343_run0 0 0 1 10 (85399659460456) true).map Grid.toRows)
private def box27686_1_gram343_right : Option (Grid 12) := box27686_1_gram343_rightRows.map Grid.ofRows
private theorem box27686_1_gram343_right_eq : splitChild? row27686Orientation.signs box27686_1_gram343_run0 0 0 1 10 (85399659460456) true = box27686_1_gram343_right := by decide +kernel

private def box27686_1_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram343_left.bind (run row27686Orientation.signs 10 0x874184a084909840a073807387a184a787a3a341))).map Grid.toRows)
private def box27686_1_gram344_run0 : Option (Grid 12) := box27686_1_gram344_run0Rows.map Grid.ofRows
private theorem box27686_1_gram344_run0_eq : (box27686_1_gram343_left.bind (run row27686Orientation.signs 10 0x874184a084909840a073807387a184a787a3a341)) = box27686_1_gram344_run0 := by decide +kernel

private theorem box27686_1_gram344_run : box27686_1_gram343_left.bind (run row27686Orientation.signs 10 0x874184a084909840a073807387a184a787a3a341) = box27686_1_gram344_run0 :=
  box27686_1_gram344_run0_eq

def box27686_1_gram344 : Tree 12 := .close 10 0x874184a084909840a073807387a184a787a3a341
private theorem box27686_1_gram344_checked : box27686_1_gram344.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram343_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram344_run (by decide +kernel)

private def box27686_1_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram343_right.bind (run row27686Orientation.signs 10 0x874184a084909830a073807387a184a787a3a341))).map Grid.toRows)
private def box27686_1_gram345_run0 : Option (Grid 12) := box27686_1_gram345_run0Rows.map Grid.ofRows
private theorem box27686_1_gram345_run0_eq : (box27686_1_gram343_right.bind (run row27686Orientation.signs 10 0x874184a084909830a073807387a184a787a3a341)) = box27686_1_gram345_run0 := by decide +kernel

private theorem box27686_1_gram345_run : box27686_1_gram343_right.bind (run row27686Orientation.signs 10 0x874184a084909830a073807387a184a787a3a341) = box27686_1_gram345_run0 :=
  box27686_1_gram345_run0_eq

def box27686_1_gram345 : Tree 12 := .close 10 0x874184a084909830a073807387a184a787a3a341
private theorem box27686_1_gram345_checked : box27686_1_gram345.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram343_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram345_run (by decide +kernel)

def box27686_1_gram343 : Tree 12 := .split 6 0x849343714351a47154717031 1 10 (85399659460456) box27686_1_gram344 box27686_1_gram345
private theorem box27686_1_gram343_checked : box27686_1_gram343.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram342_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram343_run box27686_1_gram343_left_eq box27686_1_gram343_right_eq box27686_1_gram344_checked box27686_1_gram345_checked

private def box27686_1_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram342_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_1_gram346_run0 : Option (Grid 12) := box27686_1_gram346_run0Rows.map Grid.ofRows
private theorem box27686_1_gram346_run0_eq : (box27686_1_gram342_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_1_gram346_run0 := by decide +kernel

private theorem box27686_1_gram346_run : box27686_1_gram342_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_1_gram346_run0 :=
  box27686_1_gram346_run0_eq

private def box27686_1_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram346_run0 0 0 1 10 (85399659460456) false).map Grid.toRows)
private def box27686_1_gram346_left : Option (Grid 12) := box27686_1_gram346_leftRows.map Grid.ofRows
private theorem box27686_1_gram346_left_eq : splitChild? row27686Orientation.signs box27686_1_gram346_run0 0 0 1 10 (85399659460456) false = box27686_1_gram346_left := by decide +kernel

private def box27686_1_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram346_run0 0 0 1 10 (85399659460456) true).map Grid.toRows)
private def box27686_1_gram346_right : Option (Grid 12) := box27686_1_gram346_rightRows.map Grid.ofRows
private theorem box27686_1_gram346_right_eq : splitChild? row27686Orientation.signs box27686_1_gram346_run0 0 0 1 10 (85399659460456) true = box27686_1_gram346_right := by decide +kernel

private def box27686_1_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram346_left.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471))).map Grid.toRows)
private def box27686_1_gram347_run0 : Option (Grid 12) := box27686_1_gram347_run0Rows.map Grid.ofRows
private theorem box27686_1_gram347_run0_eq : (box27686_1_gram346_left.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471)) = box27686_1_gram347_run0 := by decide +kernel

private theorem box27686_1_gram347_run : box27686_1_gram346_left.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471) = box27686_1_gram347_run0 :=
  box27686_1_gram347_run0_eq

def box27686_1_gram347 : Tree 12 := .close 7 0x81748490984084a7807387a1a471
private theorem box27686_1_gram347_checked : box27686_1_gram347.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram346_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram347_run (by decide +kernel)

private def box27686_1_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram346_right.bind (run row27686Orientation.signs 22 0x87a187418490819098109174978384714031984084a58573807387a154714371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_1_gram348_run0 : Option (Grid 12) := box27686_1_gram348_run0Rows.map Grid.ofRows
private theorem box27686_1_gram348_run0_eq : (box27686_1_gram346_right.bind (run row27686Orientation.signs 22 0x87a187418490819098109174978384714031984084a58573807387a154714371437587a375a154a1a471a371)) = box27686_1_gram348_run0 := by decide +kernel

private theorem box27686_1_gram348_run : box27686_1_gram346_right.bind (run row27686Orientation.signs 22 0x87a187418490819098109174978384714031984084a58573807387a154714371437587a375a154a1a471a371) = box27686_1_gram348_run0 :=
  box27686_1_gram348_run0_eq

def box27686_1_gram348 : Tree 12 := .close 22 0x87a187418490819098109174978384714031984084a58573807387a154714371437587a375a154a1a471a371
private theorem box27686_1_gram348_checked : box27686_1_gram348.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram346_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram348_run (by decide +kernel)

def box27686_1_gram346 : Tree 12 := .split 2 0x84717031 1 10 (85399659460456) box27686_1_gram347 box27686_1_gram348
private theorem box27686_1_gram346_checked : box27686_1_gram346.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram342_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram346_run box27686_1_gram346_left_eq box27686_1_gram346_right_eq box27686_1_gram347_checked box27686_1_gram348_checked

def box27686_1_gram342 : Tree 12 := .split 0 0x0 1 7 (-85399659460456) box27686_1_gram343 box27686_1_gram346
private theorem box27686_1_gram342_checked : box27686_1_gram342.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram334_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram342_run box27686_1_gram342_left_eq box27686_1_gram342_right_eq box27686_1_gram343_checked box27686_1_gram346_checked

def box27686_1_gram334 : Tree 12 := .split 1 0x75a1 3 7 (34148023756720) box27686_1_gram335 box27686_1_gram342
private theorem box27686_1_gram334_checked : box27686_1_gram334.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram322_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram334_run box27686_1_gram334_left_eq box27686_1_gram334_right_eq box27686_1_gram335_checked box27686_1_gram342_checked

def box27686_1_gram322 : Tree 12 := .split 0 0x0 1 10 (61648127543458) box27686_1_gram323 box27686_1_gram334
theorem box27686_1_gram322_checked : box27686_1_gram322.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram321_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram322_run box27686_1_gram322_left_eq box27686_1_gram322_right_eq box27686_1_gram323_checked box27686_1_gram334_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
