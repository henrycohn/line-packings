module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box00.Bounds

/-! # Gram checks for row 27031 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27031_0_gram320_run : box27031_0_gram0_right.bind (run row27031Orientation.signs 0 0x0) = box27031_0_gram0_right :=
  run_from_zero row27031Orientation.signs 0 box27031_0_gram0_right

private def box27031_0_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram0_right 0 0 0 10 (83143414821300) false).map Grid.toRows)
private def box27031_0_gram320_left : Option (Grid 12) := box27031_0_gram320_leftRows.map Grid.ofRows
private theorem box27031_0_gram320_left_eq : splitChild? row27031Orientation.signs box27031_0_gram0_right 0 0 0 10 (83143414821300) false = box27031_0_gram320_left := by decide +kernel

private def box27031_0_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram0_right 0 0 0 10 (83143414821300) true).map Grid.toRows)
private def box27031_0_gram320_right : Option (Grid 12) := box27031_0_gram320_rightRows.map Grid.ofRows
private theorem box27031_0_gram320_right_eq : splitChild? row27031Orientation.signs box27031_0_gram0_right 0 0 0 10 (83143414821300) true = box27031_0_gram320_right := by decide +kernel

private theorem box27031_0_gram321_run : box27031_0_gram320_left.bind (run row27031Orientation.signs 0 0x0) = box27031_0_gram320_left :=
  run_from_zero row27031Orientation.signs 0 box27031_0_gram320_left

private def box27031_0_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram320_left 0 0 4 7 (-108883598559678) false).map Grid.toRows)
private def box27031_0_gram321_left : Option (Grid 12) := box27031_0_gram321_leftRows.map Grid.ofRows
private theorem box27031_0_gram321_left_eq : splitChild? row27031Orientation.signs box27031_0_gram320_left 0 0 4 7 (-108883598559678) false = box27031_0_gram321_left := by decide +kernel

private def box27031_0_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram320_left 0 0 4 7 (-108883598559678) true).map Grid.toRows)
private def box27031_0_gram321_right : Option (Grid 12) := box27031_0_gram321_rightRows.map Grid.ofRows
private theorem box27031_0_gram321_right_eq : splitChild? row27031Orientation.signs box27031_0_gram320_left 0 0 4 7 (-108883598559678) true = box27031_0_gram321_right := by decide +kernel

private def box27031_0_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram321_left.bind (run row27031Orientation.signs 1 0xa497))).map Grid.toRows)
private def box27031_0_gram322_run0 : Option (Grid 12) := box27031_0_gram322_run0Rows.map Grid.ofRows
private theorem box27031_0_gram322_run0_eq : (box27031_0_gram321_left.bind (run row27031Orientation.signs 1 0xa497)) = box27031_0_gram322_run0 := by decide +kernel

private theorem box27031_0_gram322_run : box27031_0_gram321_left.bind (run row27031Orientation.signs 1 0xa497) = box27031_0_gram322_run0 :=
  box27031_0_gram322_run0_eq

private def box27031_0_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram322_run0 0 0 0 7 (82861191784946) false).map Grid.toRows)
private def box27031_0_gram322_left : Option (Grid 12) := box27031_0_gram322_leftRows.map Grid.ofRows
private theorem box27031_0_gram322_left_eq : splitChild? row27031Orientation.signs box27031_0_gram322_run0 0 0 0 7 (82861191784946) false = box27031_0_gram322_left := by decide +kernel

private def box27031_0_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram322_run0 0 0 0 7 (82861191784946) true).map Grid.toRows)
private def box27031_0_gram322_right : Option (Grid 12) := box27031_0_gram322_rightRows.map Grid.ofRows
private theorem box27031_0_gram322_right_eq : splitChild? row27031Orientation.signs box27031_0_gram322_run0 0 0 0 7 (82861191784946) true = box27031_0_gram322_right := by decide +kernel

private def box27031_0_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram322_left.bind (run row27031Orientation.signs 2 0x90727340))).map Grid.toRows)
private def box27031_0_gram323_run0 : Option (Grid 12) := box27031_0_gram323_run0Rows.map Grid.ofRows
private theorem box27031_0_gram323_run0_eq : (box27031_0_gram322_left.bind (run row27031Orientation.signs 2 0x90727340)) = box27031_0_gram323_run0 := by decide +kernel

private theorem box27031_0_gram323_run : box27031_0_gram322_left.bind (run row27031Orientation.signs 2 0x90727340) = box27031_0_gram323_run0 :=
  box27031_0_gram323_run0_eq

private def box27031_0_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram323_run0 0 0 0 10 (35259959176842) false).map Grid.toRows)
private def box27031_0_gram323_left : Option (Grid 12) := box27031_0_gram323_leftRows.map Grid.ofRows
private theorem box27031_0_gram323_left_eq : splitChild? row27031Orientation.signs box27031_0_gram323_run0 0 0 0 10 (35259959176842) false = box27031_0_gram323_left := by decide +kernel

private def box27031_0_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram323_run0 0 0 0 10 (35259959176842) true).map Grid.toRows)
private def box27031_0_gram323_right : Option (Grid 12) := box27031_0_gram323_rightRows.map Grid.ofRows
private theorem box27031_0_gram323_right_eq : splitChild? row27031Orientation.signs box27031_0_gram323_run0 0 0 0 10 (35259959176842) true = box27031_0_gram323_right := by decide +kernel

private def box27031_0_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram323_left.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_0_gram324_run0 : Option (Grid 12) := box27031_0_gram324_run0Rows.map Grid.ofRows
private theorem box27031_0_gram324_run0_eq : (box27031_0_gram323_left.bind (run row27031Orientation.signs 1 0xa430)) = box27031_0_gram324_run0 := by decide +kernel

private theorem box27031_0_gram324_run : box27031_0_gram323_left.bind (run row27031Orientation.signs 1 0xa430) = box27031_0_gram324_run0 :=
  box27031_0_gram324_run0_eq

private def box27031_0_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram324_run0 0 0 4 7 (-156520458802562) false).map Grid.toRows)
private def box27031_0_gram324_left : Option (Grid 12) := box27031_0_gram324_leftRows.map Grid.ofRows
private theorem box27031_0_gram324_left_eq : splitChild? row27031Orientation.signs box27031_0_gram324_run0 0 0 4 7 (-156520458802562) false = box27031_0_gram324_left := by decide +kernel

private def box27031_0_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram324_run0 0 0 4 7 (-156520458802562) true).map Grid.toRows)
private def box27031_0_gram324_right : Option (Grid 12) := box27031_0_gram324_rightRows.map Grid.ofRows
private theorem box27031_0_gram324_right_eq : splitChild? row27031Orientation.signs box27031_0_gram324_run0 0 0 4 7 (-156520458802562) true = box27031_0_gram324_right := by decide +kernel

private def box27031_0_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram324_left.bind (run row27031Orientation.signs 2 0xa497a470))).map Grid.toRows)
private def box27031_0_gram325_run0 : Option (Grid 12) := box27031_0_gram325_run0Rows.map Grid.ofRows
private theorem box27031_0_gram325_run0_eq : (box27031_0_gram324_left.bind (run row27031Orientation.signs 2 0xa497a470)) = box27031_0_gram325_run0 := by decide +kernel

private theorem box27031_0_gram325_run : box27031_0_gram324_left.bind (run row27031Orientation.signs 2 0xa497a470) = box27031_0_gram325_run0 :=
  box27031_0_gram325_run0_eq

private def box27031_0_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram325_run0 0 0 0 7 (48235534929428) false).map Grid.toRows)
private def box27031_0_gram325_left : Option (Grid 12) := box27031_0_gram325_leftRows.map Grid.ofRows
private theorem box27031_0_gram325_left_eq : splitChild? row27031Orientation.signs box27031_0_gram325_run0 0 0 0 7 (48235534929428) false = box27031_0_gram325_left := by decide +kernel

private def box27031_0_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram325_run0 0 0 0 7 (48235534929428) true).map Grid.toRows)
private def box27031_0_gram325_right : Option (Grid 12) := box27031_0_gram325_rightRows.map Grid.ofRows
private theorem box27031_0_gram325_right_eq : splitChild? row27031Orientation.signs box27031_0_gram325_run0 0 0 0 7 (48235534929428) true = box27031_0_gram325_right := by decide +kernel

private def box27031_0_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram325_left.bind (run row27031Orientation.signs 7 0xa97474a0a94090a7a49774a0a470))).map Grid.toRows)
private def box27031_0_gram326_run0 : Option (Grid 12) := box27031_0_gram326_run0Rows.map Grid.ofRows
private theorem box27031_0_gram326_run0_eq : (box27031_0_gram325_left.bind (run row27031Orientation.signs 7 0xa97474a0a94090a7a49774a0a470)) = box27031_0_gram326_run0 := by decide +kernel

private theorem box27031_0_gram326_run : box27031_0_gram325_left.bind (run row27031Orientation.signs 7 0xa97474a0a94090a7a49774a0a470) = box27031_0_gram326_run0 :=
  box27031_0_gram326_run0_eq

def box27031_0_gram326 : Tree 12 := .close 7 0xa97474a0a94090a7a49774a0a470
private theorem box27031_0_gram326_checked : box27031_0_gram326.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram325_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram326_run (by decide +kernel)

private theorem box27031_0_gram327_run : box27031_0_gram325_right.bind (run row27031Orientation.signs 0 0x0) = box27031_0_gram325_right :=
  run_from_zero row27031Orientation.signs 0 box27031_0_gram325_right

private def box27031_0_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram325_right 0 0 0 10 (11318231354613) false).map Grid.toRows)
private def box27031_0_gram327_left : Option (Grid 12) := box27031_0_gram327_leftRows.map Grid.ofRows
private theorem box27031_0_gram327_left_eq : splitChild? row27031Orientation.signs box27031_0_gram325_right 0 0 0 10 (11318231354613) false = box27031_0_gram327_left := by decide +kernel

private def box27031_0_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram325_right 0 0 0 10 (11318231354613) true).map Grid.toRows)
private def box27031_0_gram327_right : Option (Grid 12) := box27031_0_gram327_rightRows.map Grid.ofRows
private theorem box27031_0_gram327_right_eq : splitChild? row27031Orientation.signs box27031_0_gram325_right 0 0 0 10 (11318231354613) true = box27031_0_gram327_right := by decide +kernel

private def box27031_0_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram327_left.bind (run row27031Orientation.signs 3 0xa497a940a470))).map Grid.toRows)
private def box27031_0_gram328_run0 : Option (Grid 12) := box27031_0_gram328_run0Rows.map Grid.ofRows
private theorem box27031_0_gram328_run0_eq : (box27031_0_gram327_left.bind (run row27031Orientation.signs 3 0xa497a940a470)) = box27031_0_gram328_run0 := by decide +kernel

private theorem box27031_0_gram328_run : box27031_0_gram327_left.bind (run row27031Orientation.signs 3 0xa497a940a470) = box27031_0_gram328_run0 :=
  box27031_0_gram328_run0_eq

def box27031_0_gram328 : Tree 12 := .close 3 0xa497a940a470
private theorem box27031_0_gram328_checked : box27031_0_gram328.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram327_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram328_run (by decide +kernel)

private def box27031_0_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram327_right.bind (run row27031Orientation.signs 6 0x904191747140713073a0a340))).map Grid.toRows)
private def box27031_0_gram329_run0 : Option (Grid 12) := box27031_0_gram329_run0Rows.map Grid.ofRows
private theorem box27031_0_gram329_run0_eq : (box27031_0_gram327_right.bind (run row27031Orientation.signs 6 0x904191747140713073a0a340)) = box27031_0_gram329_run0 := by decide +kernel

private theorem box27031_0_gram329_run : box27031_0_gram327_right.bind (run row27031Orientation.signs 6 0x904191747140713073a0a340) = box27031_0_gram329_run0 :=
  box27031_0_gram329_run0_eq

private def box27031_0_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram329_run0 0 0 4 7 (-180338888924004) false).map Grid.toRows)
private def box27031_0_gram329_left : Option (Grid 12) := box27031_0_gram329_leftRows.map Grid.ofRows
private theorem box27031_0_gram329_left_eq : splitChild? row27031Orientation.signs box27031_0_gram329_run0 0 0 4 7 (-180338888924004) false = box27031_0_gram329_left := by decide +kernel

private def box27031_0_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram329_run0 0 0 4 7 (-180338888924004) true).map Grid.toRows)
private def box27031_0_gram329_right : Option (Grid 12) := box27031_0_gram329_rightRows.map Grid.ofRows
private theorem box27031_0_gram329_right_eq : splitChild? row27031Orientation.signs box27031_0_gram329_run0 0 0 4 7 (-180338888924004) true = box27031_0_gram329_right := by decide +kernel

private def box27031_0_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram329_left.bind (run row27031Orientation.signs 3 0x974090a4a974))).map Grid.toRows)
private def box27031_0_gram330_run0 : Option (Grid 12) := box27031_0_gram330_run0Rows.map Grid.ofRows
private theorem box27031_0_gram330_run0_eq : (box27031_0_gram329_left.bind (run row27031Orientation.signs 3 0x974090a4a974)) = box27031_0_gram330_run0 := by decide +kernel

private theorem box27031_0_gram330_run : box27031_0_gram329_left.bind (run row27031Orientation.signs 3 0x974090a4a974) = box27031_0_gram330_run0 :=
  box27031_0_gram330_run0_eq

def box27031_0_gram330 : Tree 12 := .close 3 0x974090a4a974
private theorem box27031_0_gram330_checked : box27031_0_gram330.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram329_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram330_run (by decide +kernel)

private def box27031_0_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram329_right.bind (run row27031Orientation.signs 3 0xa094a974a470))).map Grid.toRows)
private def box27031_0_gram331_run0 : Option (Grid 12) := box27031_0_gram331_run0Rows.map Grid.ofRows
private theorem box27031_0_gram331_run0_eq : (box27031_0_gram329_right.bind (run row27031Orientation.signs 3 0xa094a974a470)) = box27031_0_gram331_run0 := by decide +kernel

private theorem box27031_0_gram331_run : box27031_0_gram329_right.bind (run row27031Orientation.signs 3 0xa094a974a470) = box27031_0_gram331_run0 :=
  box27031_0_gram331_run0_eq

def box27031_0_gram331 : Tree 12 := .close 3 0xa094a974a470
private theorem box27031_0_gram331_checked : box27031_0_gram331.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram329_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram331_run (by decide +kernel)

def box27031_0_gram329 : Tree 12 := .split 6 0x904191747140713073a0a340 4 7 (-180338888924004) box27031_0_gram330 box27031_0_gram331
private theorem box27031_0_gram329_checked : box27031_0_gram329.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram327_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram329_run box27031_0_gram329_left_eq box27031_0_gram329_right_eq box27031_0_gram330_checked box27031_0_gram331_checked

def box27031_0_gram327 : Tree 12 := .split 0 0x0 0 10 (11318231354613) box27031_0_gram328 box27031_0_gram329
private theorem box27031_0_gram327_checked : box27031_0_gram327.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram325_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram327_run box27031_0_gram327_left_eq box27031_0_gram327_right_eq box27031_0_gram328_checked box27031_0_gram329_checked

def box27031_0_gram325 : Tree 12 := .split 2 0xa497a470 0 7 (48235534929428) box27031_0_gram326 box27031_0_gram327
private theorem box27031_0_gram325_checked : box27031_0_gram325.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram324_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram325_run box27031_0_gram325_left_eq box27031_0_gram325_right_eq box27031_0_gram326_checked box27031_0_gram327_checked

private def box27031_0_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram324_right.bind (run row27031Orientation.signs 5 0xa974a940a497a940a470))).map Grid.toRows)
private def box27031_0_gram332_run0 : Option (Grid 12) := box27031_0_gram332_run0Rows.map Grid.ofRows
private theorem box27031_0_gram332_run0_eq : (box27031_0_gram324_right.bind (run row27031Orientation.signs 5 0xa974a940a497a940a470)) = box27031_0_gram332_run0 := by decide +kernel

private theorem box27031_0_gram332_run : box27031_0_gram324_right.bind (run row27031Orientation.signs 5 0xa974a940a497a940a470) = box27031_0_gram332_run0 :=
  box27031_0_gram332_run0_eq

def box27031_0_gram332 : Tree 12 := .close 5 0xa974a940a497a940a470
private theorem box27031_0_gram332_checked : box27031_0_gram332.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram324_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram332_run (by decide +kernel)

def box27031_0_gram324 : Tree 12 := .split 1 0xa430 4 7 (-156520458802562) box27031_0_gram325 box27031_0_gram332
private theorem box27031_0_gram324_checked : box27031_0_gram324.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram323_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram324_run box27031_0_gram324_left_eq box27031_0_gram324_right_eq box27031_0_gram325_checked box27031_0_gram332_checked

private def box27031_0_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram323_right.bind (run row27031Orientation.signs 3 0x713073a0a430))).map Grid.toRows)
private def box27031_0_gram333_run0 : Option (Grid 12) := box27031_0_gram333_run0Rows.map Grid.ofRows
private theorem box27031_0_gram333_run0_eq : (box27031_0_gram323_right.bind (run row27031Orientation.signs 3 0x713073a0a430)) = box27031_0_gram333_run0 := by decide +kernel

private theorem box27031_0_gram333_run : box27031_0_gram323_right.bind (run row27031Orientation.signs 3 0x713073a0a430) = box27031_0_gram333_run0 :=
  box27031_0_gram333_run0_eq

private def box27031_0_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram333_run0 0 0 4 7 (-156520458802562) false).map Grid.toRows)
private def box27031_0_gram333_left : Option (Grid 12) := box27031_0_gram333_leftRows.map Grid.ofRows
private theorem box27031_0_gram333_left_eq : splitChild? row27031Orientation.signs box27031_0_gram333_run0 0 0 4 7 (-156520458802562) false = box27031_0_gram333_left := by decide +kernel

private def box27031_0_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram333_run0 0 0 4 7 (-156520458802562) true).map Grid.toRows)
private def box27031_0_gram333_right : Option (Grid 12) := box27031_0_gram333_rightRows.map Grid.ofRows
private theorem box27031_0_gram333_right_eq : splitChild? row27031Orientation.signs box27031_0_gram333_run0 0 0 4 7 (-156520458802562) true = box27031_0_gram333_right := by decide +kernel

private def box27031_0_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram333_left.bind (run row27031Orientation.signs 27 0xa05454a0a490a970a94090a4a974a0549051a45095a450a4a974a05454a0a450541050a4541050a454a1a140a1309174a340a4977194))).map Grid.toRows)
private def box27031_0_gram334_run0 : Option (Grid 12) := box27031_0_gram334_run0Rows.map Grid.ofRows
private theorem box27031_0_gram334_run0_eq : (box27031_0_gram333_left.bind (run row27031Orientation.signs 27 0xa05454a0a490a970a94090a4a974a0549051a45095a450a4a974a05454a0a450541050a4541050a454a1a140a1309174a340a4977194)) = box27031_0_gram334_run0 := by decide +kernel

private theorem box27031_0_gram334_run : box27031_0_gram333_left.bind (run row27031Orientation.signs 27 0xa05454a0a490a970a94090a4a974a0549051a45095a450a4a974a05454a0a450541050a4541050a454a1a140a1309174a340a4977194) = box27031_0_gram334_run0 :=
  box27031_0_gram334_run0_eq

def box27031_0_gram334 : Tree 12 := .close 27 0xa05454a0a490a970a94090a4a974a0549051a45095a450a4a974a05454a0a450541050a4541050a454a1a140a1309174a340a4977194
private theorem box27031_0_gram334_checked : box27031_0_gram334.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram333_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram334_run (by decide +kernel)

private def box27031_0_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram333_right.bind (run row27031Orientation.signs 3 0x90419174a470))).map Grid.toRows)
private def box27031_0_gram335_run0 : Option (Grid 12) := box27031_0_gram335_run0Rows.map Grid.ofRows
private theorem box27031_0_gram335_run0_eq : (box27031_0_gram333_right.bind (run row27031Orientation.signs 3 0x90419174a470)) = box27031_0_gram335_run0 := by decide +kernel

private theorem box27031_0_gram335_run : box27031_0_gram333_right.bind (run row27031Orientation.signs 3 0x90419174a470) = box27031_0_gram335_run0 :=
  box27031_0_gram335_run0_eq

private def box27031_0_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram335_run0 0 0 0 7 (48235534929428) false).map Grid.toRows)
private def box27031_0_gram335_left : Option (Grid 12) := box27031_0_gram335_leftRows.map Grid.ofRows
private theorem box27031_0_gram335_left_eq : splitChild? row27031Orientation.signs box27031_0_gram335_run0 0 0 0 7 (48235534929428) false = box27031_0_gram335_left := by decide +kernel

private def box27031_0_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram335_run0 0 0 0 7 (48235534929428) true).map Grid.toRows)
private def box27031_0_gram335_right : Option (Grid 12) := box27031_0_gram335_rightRows.map Grid.ofRows
private theorem box27031_0_gram335_right_eq : splitChild? row27031Orientation.signs box27031_0_gram335_run0 0 0 0 7 (48235534929428) true = box27031_0_gram335_right := by decide +kernel

private def box27031_0_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram335_left.bind (run row27031Orientation.signs 16 0xa051504154a0a140a49750a4a940541050a4507390725471a470734071407130))).map Grid.toRows)
private def box27031_0_gram336_run0 : Option (Grid 12) := box27031_0_gram336_run0Rows.map Grid.ofRows
private theorem box27031_0_gram336_run0_eq : (box27031_0_gram335_left.bind (run row27031Orientation.signs 16 0xa051504154a0a140a49750a4a940541050a4507390725471a470734071407130)) = box27031_0_gram336_run0 := by decide +kernel

private theorem box27031_0_gram336_run : box27031_0_gram335_left.bind (run row27031Orientation.signs 16 0xa051504154a0a140a49750a4a940541050a4507390725471a470734071407130) = box27031_0_gram336_run0 :=
  box27031_0_gram336_run0_eq

def box27031_0_gram336 : Tree 12 := .close 16 0xa051504154a0a140a49750a4a940541050a4507390725471a470734071407130
private theorem box27031_0_gram336_checked : box27031_0_gram336.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram335_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram336_run (by decide +kernel)

private theorem box27031_0_gram337_run : box27031_0_gram335_right.bind (run row27031Orientation.signs 0 0x0) = box27031_0_gram335_right :=
  run_from_zero row27031Orientation.signs 0 box27031_0_gram335_right

private def box27031_0_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram335_right 0 0 0 10 (59201686999071) false).map Grid.toRows)
private def box27031_0_gram337_left : Option (Grid 12) := box27031_0_gram337_leftRows.map Grid.ofRows
private theorem box27031_0_gram337_left_eq : splitChild? row27031Orientation.signs box27031_0_gram335_right 0 0 0 10 (59201686999071) false = box27031_0_gram337_left := by decide +kernel

private def box27031_0_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram335_right 0 0 0 10 (59201686999071) true).map Grid.toRows)
private def box27031_0_gram337_right : Option (Grid 12) := box27031_0_gram337_rightRows.map Grid.ofRows
private theorem box27031_0_gram337_right_eq : splitChild? row27031Orientation.signs box27031_0_gram335_right 0 0 0 10 (59201686999071) true = box27031_0_gram337_right := by decide +kernel

private def box27031_0_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram337_left.bind (run row27031Orientation.signs 14 0xa051504154a050a4a451a140541050a4a4515041a14054a1a470a140))).map Grid.toRows)
private def box27031_0_gram338_run0 : Option (Grid 12) := box27031_0_gram338_run0Rows.map Grid.ofRows
private theorem box27031_0_gram338_run0_eq : (box27031_0_gram337_left.bind (run row27031Orientation.signs 14 0xa051504154a050a4a451a140541050a4a4515041a14054a1a470a140)) = box27031_0_gram338_run0 := by decide +kernel

private theorem box27031_0_gram338_run : box27031_0_gram337_left.bind (run row27031Orientation.signs 14 0xa051504154a050a4a451a140541050a4a4515041a14054a1a470a140) = box27031_0_gram338_run0 :=
  box27031_0_gram338_run0_eq

def box27031_0_gram338 : Tree 12 := .close 14 0xa051504154a050a4a451a140541050a4a4515041a14054a1a470a140
private theorem box27031_0_gram338_checked : box27031_0_gram338.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram337_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram338_run (by decide +kernel)

private def box27031_0_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram337_right.bind (run row27031Orientation.signs 6 0x40a5504354a1a45154a0a140))).map Grid.toRows)
private def box27031_0_gram339_run0 : Option (Grid 12) := box27031_0_gram339_run0Rows.map Grid.ofRows
private theorem box27031_0_gram339_run0_eq : (box27031_0_gram337_right.bind (run row27031Orientation.signs 6 0x40a5504354a1a45154a0a140)) = box27031_0_gram339_run0 := by decide +kernel

private theorem box27031_0_gram339_run : box27031_0_gram337_right.bind (run row27031Orientation.signs 6 0x40a5504354a1a45154a0a140) = box27031_0_gram339_run0 :=
  box27031_0_gram339_run0_eq

def box27031_0_gram339 : Tree 12 := .close 6 0x40a5504354a1a45154a0a140
private theorem box27031_0_gram339_checked : box27031_0_gram339.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram337_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram339_run (by decide +kernel)

def box27031_0_gram337 : Tree 12 := .split 0 0x0 0 10 (59201686999071) box27031_0_gram338 box27031_0_gram339
private theorem box27031_0_gram337_checked : box27031_0_gram337.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram335_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram337_run box27031_0_gram337_left_eq box27031_0_gram337_right_eq box27031_0_gram338_checked box27031_0_gram339_checked

def box27031_0_gram335 : Tree 12 := .split 3 0x90419174a470 0 7 (48235534929428) box27031_0_gram336 box27031_0_gram337
private theorem box27031_0_gram335_checked : box27031_0_gram335.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram333_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram335_run box27031_0_gram335_left_eq box27031_0_gram335_right_eq box27031_0_gram336_checked box27031_0_gram337_checked

def box27031_0_gram333 : Tree 12 := .split 3 0x713073a0a430 4 7 (-156520458802562) box27031_0_gram334 box27031_0_gram335
private theorem box27031_0_gram333_checked : box27031_0_gram333.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram323_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram333_run box27031_0_gram333_left_eq box27031_0_gram333_right_eq box27031_0_gram334_checked box27031_0_gram335_checked

def box27031_0_gram323 : Tree 12 := .split 2 0x90727340 0 10 (35259959176842) box27031_0_gram324 box27031_0_gram333
private theorem box27031_0_gram323_checked : box27031_0_gram323.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram322_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram323_run box27031_0_gram323_left_eq box27031_0_gram323_right_eq box27031_0_gram324_checked box27031_0_gram333_checked

private theorem box27031_0_gram340_run : box27031_0_gram322_right.bind (run row27031Orientation.signs 0 0x0) = box27031_0_gram322_right :=
  run_from_zero row27031Orientation.signs 0 box27031_0_gram322_right

private def box27031_0_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram322_right 0 0 0 10 (35259959176842) false).map Grid.toRows)
private def box27031_0_gram340_left : Option (Grid 12) := box27031_0_gram340_leftRows.map Grid.ofRows
private theorem box27031_0_gram340_left_eq : splitChild? row27031Orientation.signs box27031_0_gram322_right 0 0 0 10 (35259959176842) false = box27031_0_gram340_left := by decide +kernel

private def box27031_0_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram322_right 0 0 0 10 (35259959176842) true).map Grid.toRows)
private def box27031_0_gram340_right : Option (Grid 12) := box27031_0_gram340_rightRows.map Grid.ofRows
private theorem box27031_0_gram340_right_eq : splitChild? row27031Orientation.signs box27031_0_gram322_right 0 0 0 10 (35259959176842) true = box27031_0_gram340_right := by decide +kernel

private def box27031_0_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram340_left.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_0_gram341_run0 : Option (Grid 12) := box27031_0_gram341_run0Rows.map Grid.ofRows
private theorem box27031_0_gram341_run0_eq : (box27031_0_gram340_left.bind (run row27031Orientation.signs 1 0xa430)) = box27031_0_gram341_run0 := by decide +kernel

private theorem box27031_0_gram341_run : box27031_0_gram340_left.bind (run row27031Orientation.signs 1 0xa430) = box27031_0_gram341_run0 :=
  box27031_0_gram341_run0_eq

private def box27031_0_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram341_run0 0 0 4 7 (-156520458802562) false).map Grid.toRows)
private def box27031_0_gram341_left : Option (Grid 12) := box27031_0_gram341_leftRows.map Grid.ofRows
private theorem box27031_0_gram341_left_eq : splitChild? row27031Orientation.signs box27031_0_gram341_run0 0 0 4 7 (-156520458802562) false = box27031_0_gram341_left := by decide +kernel

private def box27031_0_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram341_run0 0 0 4 7 (-156520458802562) true).map Grid.toRows)
private def box27031_0_gram341_right : Option (Grid 12) := box27031_0_gram341_rightRows.map Grid.ofRows
private theorem box27031_0_gram341_right_eq : splitChild? row27031Orientation.signs box27031_0_gram341_run0 0 0 4 7 (-156520458802562) true = box27031_0_gram341_right := by decide +kernel

private def box27031_0_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram341_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_0_gram342_run0 : Option (Grid 12) := box27031_0_gram342_run0Rows.map Grid.ofRows
private theorem box27031_0_gram342_run0_eq : (box27031_0_gram341_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_0_gram342_run0 := by decide +kernel

private theorem box27031_0_gram342_run : box27031_0_gram341_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_0_gram342_run0 :=
  box27031_0_gram342_run0_eq

private def box27031_0_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram342_run0 0 0 0 7 (116736965685092) false).map Grid.toRows)
private def box27031_0_gram342_left : Option (Grid 12) := box27031_0_gram342_leftRows.map Grid.ofRows
private theorem box27031_0_gram342_left_eq : splitChild? row27031Orientation.signs box27031_0_gram342_run0 0 0 0 7 (116736965685092) false = box27031_0_gram342_left := by decide +kernel

private def box27031_0_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram342_run0 0 0 0 7 (116736965685092) true).map Grid.toRows)
private def box27031_0_gram342_right : Option (Grid 12) := box27031_0_gram342_rightRows.map Grid.ofRows
private theorem box27031_0_gram342_right_eq : splitChild? row27031Orientation.signs box27031_0_gram342_run0 0 0 0 7 (116736965685092) true = box27031_0_gram342_right := by decide +kernel

private def box27031_0_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram342_left.bind (run row27031Orientation.signs 3 0x917490724270))).map Grid.toRows)
private def box27031_0_gram343_run0 : Option (Grid 12) := box27031_0_gram343_run0Rows.map Grid.ofRows
private theorem box27031_0_gram343_run0_eq : (box27031_0_gram342_left.bind (run row27031Orientation.signs 3 0x917490724270)) = box27031_0_gram343_run0 := by decide +kernel

private theorem box27031_0_gram343_run : box27031_0_gram342_left.bind (run row27031Orientation.signs 3 0x917490724270) = box27031_0_gram343_run0 :=
  box27031_0_gram343_run0_eq

private def box27031_0_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram343_run0 0 0 0 10 (11318231354613) false).map Grid.toRows)
private def box27031_0_gram343_left : Option (Grid 12) := box27031_0_gram343_leftRows.map Grid.ofRows
private theorem box27031_0_gram343_left_eq : splitChild? row27031Orientation.signs box27031_0_gram343_run0 0 0 0 10 (11318231354613) false = box27031_0_gram343_left := by decide +kernel

private def box27031_0_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram343_run0 0 0 0 10 (11318231354613) true).map Grid.toRows)
private def box27031_0_gram343_right : Option (Grid 12) := box27031_0_gram343_rightRows.map Grid.ofRows
private theorem box27031_0_gram343_right_eq : splitChild? row27031Orientation.signs box27031_0_gram343_run0 0 0 0 10 (11318231354613) true = box27031_0_gram343_right := by decide +kernel

private def box27031_0_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram343_left.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_0_gram344_run0 : Option (Grid 12) := box27031_0_gram344_run0Rows.map Grid.ofRows
private theorem box27031_0_gram344_run0_eq : (box27031_0_gram343_left.bind (run row27031Orientation.signs 1 0xa270)) = box27031_0_gram344_run0 := by decide +kernel

private theorem box27031_0_gram344_run : box27031_0_gram343_left.bind (run row27031Orientation.signs 1 0xa270) = box27031_0_gram344_run0 :=
  box27031_0_gram344_run0_eq

private def box27031_0_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram344_run0 0 0 4 7 (-180338888924004) false).map Grid.toRows)
private def box27031_0_gram344_left : Option (Grid 12) := box27031_0_gram344_leftRows.map Grid.ofRows
private theorem box27031_0_gram344_left_eq : splitChild? row27031Orientation.signs box27031_0_gram344_run0 0 0 4 7 (-180338888924004) false = box27031_0_gram344_left := by decide +kernel

private def box27031_0_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram344_run0 0 0 4 7 (-180338888924004) true).map Grid.toRows)
private def box27031_0_gram344_right : Option (Grid 12) := box27031_0_gram344_rightRows.map Grid.ofRows
private theorem box27031_0_gram344_right_eq : splitChild? row27031Orientation.signs box27031_0_gram344_run0 0 0 4 7 (-180338888924004) true = box27031_0_gram344_right := by decide +kernel

private def box27031_0_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram344_left.bind (run row27031Orientation.signs 8 0xa094a974907292a790a7a497a974a470))).map Grid.toRows)
private def box27031_0_gram345_run0 : Option (Grid 12) := box27031_0_gram345_run0Rows.map Grid.ofRows
private theorem box27031_0_gram345_run0_eq : (box27031_0_gram344_left.bind (run row27031Orientation.signs 8 0xa094a974907292a790a7a497a974a470)) = box27031_0_gram345_run0 := by decide +kernel

private theorem box27031_0_gram345_run : box27031_0_gram344_left.bind (run row27031Orientation.signs 8 0xa094a974907292a790a7a497a974a470) = box27031_0_gram345_run0 :=
  box27031_0_gram345_run0_eq

def box27031_0_gram345 : Tree 12 := .close 8 0xa094a974907292a790a7a497a974a470
private theorem box27031_0_gram345_checked : box27031_0_gram345.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram344_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram345_run (by decide +kernel)

private def box27031_0_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram344_right.bind (run row27031Orientation.signs 7 0xa92092a790a4a9749071a4707140))).map Grid.toRows)
private def box27031_0_gram346_run0 : Option (Grid 12) := box27031_0_gram346_run0Rows.map Grid.ofRows
private theorem box27031_0_gram346_run0_eq : (box27031_0_gram344_right.bind (run row27031Orientation.signs 7 0xa92092a790a4a9749071a4707140)) = box27031_0_gram346_run0 := by decide +kernel

private theorem box27031_0_gram346_run : box27031_0_gram344_right.bind (run row27031Orientation.signs 7 0xa92092a790a4a9749071a4707140) = box27031_0_gram346_run0 :=
  box27031_0_gram346_run0_eq

def box27031_0_gram346 : Tree 12 := .close 7 0xa92092a790a4a9749071a4707140
private theorem box27031_0_gram346_checked : box27031_0_gram346.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram344_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram346_run (by decide +kernel)

def box27031_0_gram344 : Tree 12 := .split 1 0xa270 4 7 (-180338888924004) box27031_0_gram345 box27031_0_gram346
private theorem box27031_0_gram344_checked : box27031_0_gram344.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram343_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram344_run box27031_0_gram344_left_eq box27031_0_gram344_right_eq box27031_0_gram345_checked box27031_0_gram346_checked

private def box27031_0_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram343_right.bind (run row27031Orientation.signs 6 0x90419174713073a0a270a430))).map Grid.toRows)
private def box27031_0_gram347_run0 : Option (Grid 12) := box27031_0_gram347_run0Rows.map Grid.ofRows
private theorem box27031_0_gram347_run0_eq : (box27031_0_gram343_right.bind (run row27031Orientation.signs 6 0x90419174713073a0a270a430)) = box27031_0_gram347_run0 := by decide +kernel

private theorem box27031_0_gram347_run : box27031_0_gram343_right.bind (run row27031Orientation.signs 6 0x90419174713073a0a270a430) = box27031_0_gram347_run0 :=
  box27031_0_gram347_run0_eq

private def box27031_0_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram347_run0 0 0 4 7 (-180338888924004) false).map Grid.toRows)
private def box27031_0_gram347_left : Option (Grid 12) := box27031_0_gram347_leftRows.map Grid.ofRows
private theorem box27031_0_gram347_left_eq : splitChild? row27031Orientation.signs box27031_0_gram347_run0 0 0 4 7 (-180338888924004) false = box27031_0_gram347_left := by decide +kernel

private def box27031_0_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram347_run0 0 0 4 7 (-180338888924004) true).map Grid.toRows)
private def box27031_0_gram347_right : Option (Grid 12) := box27031_0_gram347_rightRows.map Grid.ofRows
private theorem box27031_0_gram347_right_eq : splitChild? row27031Orientation.signs box27031_0_gram347_run0 0 0 4 7 (-180338888924004) true = box27031_0_gram347_right := by decide +kernel

private def box27031_0_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram347_left.bind (run row27031Orientation.signs 10 0x92a0a290a9709240a92092a790a4a97442a0a470))).map Grid.toRows)
private def box27031_0_gram348_run0 : Option (Grid 12) := box27031_0_gram348_run0Rows.map Grid.ofRows
private theorem box27031_0_gram348_run0_eq : (box27031_0_gram347_left.bind (run row27031Orientation.signs 10 0x92a0a290a9709240a92092a790a4a97442a0a470)) = box27031_0_gram348_run0 := by decide +kernel

private theorem box27031_0_gram348_run : box27031_0_gram347_left.bind (run row27031Orientation.signs 10 0x92a0a290a9709240a92092a790a4a97442a0a470) = box27031_0_gram348_run0 :=
  box27031_0_gram348_run0_eq

def box27031_0_gram348 : Tree 12 := .close 10 0x92a0a290a9709240a92092a790a4a97442a0a470
private theorem box27031_0_gram348_checked : box27031_0_gram348.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram347_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram348_run (by decide +kernel)

private def box27031_0_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram347_right.bind (run row27031Orientation.signs 6 0x907292a0a97090a4a974a470))).map Grid.toRows)
private def box27031_0_gram349_run0 : Option (Grid 12) := box27031_0_gram349_run0Rows.map Grid.ofRows
private theorem box27031_0_gram349_run0_eq : (box27031_0_gram347_right.bind (run row27031Orientation.signs 6 0x907292a0a97090a4a974a470)) = box27031_0_gram349_run0 := by decide +kernel

private theorem box27031_0_gram349_run : box27031_0_gram347_right.bind (run row27031Orientation.signs 6 0x907292a0a97090a4a974a470) = box27031_0_gram349_run0 :=
  box27031_0_gram349_run0_eq

def box27031_0_gram349 : Tree 12 := .close 6 0x907292a0a97090a4a974a470
private theorem box27031_0_gram349_checked : box27031_0_gram349.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram347_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram349_run (by decide +kernel)

def box27031_0_gram347 : Tree 12 := .split 6 0x90419174713073a0a270a430 4 7 (-180338888924004) box27031_0_gram348 box27031_0_gram349
private theorem box27031_0_gram347_checked : box27031_0_gram347.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram343_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram347_run box27031_0_gram347_left_eq box27031_0_gram347_right_eq box27031_0_gram348_checked box27031_0_gram349_checked

def box27031_0_gram343 : Tree 12 := .split 3 0x917490724270 0 10 (11318231354613) box27031_0_gram344 box27031_0_gram347
private theorem box27031_0_gram343_checked : box27031_0_gram343.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram342_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram343_run box27031_0_gram343_left_eq box27031_0_gram343_right_eq box27031_0_gram344_checked box27031_0_gram347_checked

private def box27031_0_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram342_right.bind (run row27031Orientation.signs 3 0x907290a770a2))).map Grid.toRows)
private def box27031_0_gram350_run0 : Option (Grid 12) := box27031_0_gram350_run0Rows.map Grid.ofRows
private theorem box27031_0_gram350_run0_eq : (box27031_0_gram342_right.bind (run row27031Orientation.signs 3 0x907290a770a2)) = box27031_0_gram350_run0 := by decide +kernel

private theorem box27031_0_gram350_run : box27031_0_gram342_right.bind (run row27031Orientation.signs 3 0x907290a770a2) = box27031_0_gram350_run0 :=
  box27031_0_gram350_run0_eq

private def box27031_0_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram350_run0 0 0 0 10 (11318231354613) false).map Grid.toRows)
private def box27031_0_gram350_left : Option (Grid 12) := box27031_0_gram350_leftRows.map Grid.ofRows
private theorem box27031_0_gram350_left_eq : splitChild? row27031Orientation.signs box27031_0_gram350_run0 0 0 0 10 (11318231354613) false = box27031_0_gram350_left := by decide +kernel

private def box27031_0_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram350_run0 0 0 0 10 (11318231354613) true).map Grid.toRows)
private def box27031_0_gram350_right : Option (Grid 12) := box27031_0_gram350_rightRows.map Grid.ofRows
private theorem box27031_0_gram350_right_eq : splitChild? row27031Orientation.signs box27031_0_gram350_run0 0 0 0 10 (11318231354613) true = box27031_0_gram350_right := by decide +kernel

private def box27031_0_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram350_left.bind (run row27031Orientation.signs 4 0xa27090a7a974a470))).map Grid.toRows)
private def box27031_0_gram351_run0 : Option (Grid 12) := box27031_0_gram351_run0Rows.map Grid.ofRows
private theorem box27031_0_gram351_run0_eq : (box27031_0_gram350_left.bind (run row27031Orientation.signs 4 0xa27090a7a974a470)) = box27031_0_gram351_run0 := by decide +kernel

private theorem box27031_0_gram351_run : box27031_0_gram350_left.bind (run row27031Orientation.signs 4 0xa27090a7a974a470) = box27031_0_gram351_run0 :=
  box27031_0_gram351_run0_eq

private def box27031_0_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram351_run0 0 0 4 7 (-180338888924004) false).map Grid.toRows)
private def box27031_0_gram351_left : Option (Grid 12) := box27031_0_gram351_leftRows.map Grid.ofRows
private theorem box27031_0_gram351_left_eq : splitChild? row27031Orientation.signs box27031_0_gram351_run0 0 0 4 7 (-180338888924004) false = box27031_0_gram351_left := by decide +kernel

private def box27031_0_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram351_run0 0 0 4 7 (-180338888924004) true).map Grid.toRows)
private def box27031_0_gram351_right : Option (Grid 12) := box27031_0_gram351_rightRows.map Grid.ofRows
private theorem box27031_0_gram351_right_eq : splitChild? row27031Orientation.signs box27031_0_gram351_run0 0 0 4 7 (-180338888924004) true = box27031_0_gram351_right := by decide +kernel

private def box27031_0_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram351_left.bind (run row27031Orientation.signs 6 0x907292a092a790a4a974a470))).map Grid.toRows)
private def box27031_0_gram352_run0 : Option (Grid 12) := box27031_0_gram352_run0Rows.map Grid.ofRows
private theorem box27031_0_gram352_run0_eq : (box27031_0_gram351_left.bind (run row27031Orientation.signs 6 0x907292a092a790a4a974a470)) = box27031_0_gram352_run0 := by decide +kernel

private theorem box27031_0_gram352_run : box27031_0_gram351_left.bind (run row27031Orientation.signs 6 0x907292a092a790a4a974a470) = box27031_0_gram352_run0 :=
  box27031_0_gram352_run0_eq

def box27031_0_gram352 : Tree 12 := .close 6 0x907292a092a790a4a974a470
private theorem box27031_0_gram352_checked : box27031_0_gram352.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram351_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram352_run (by decide +kernel)

private def box27031_0_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram351_right.bind (run row27031Orientation.signs 5 0x907292a092a790a4a974))).map Grid.toRows)
private def box27031_0_gram353_run0 : Option (Grid 12) := box27031_0_gram353_run0Rows.map Grid.ofRows
private theorem box27031_0_gram353_run0_eq : (box27031_0_gram351_right.bind (run row27031Orientation.signs 5 0x907292a092a790a4a974)) = box27031_0_gram353_run0 := by decide +kernel

private theorem box27031_0_gram353_run : box27031_0_gram351_right.bind (run row27031Orientation.signs 5 0x907292a092a790a4a974) = box27031_0_gram353_run0 :=
  box27031_0_gram353_run0_eq

def box27031_0_gram353 : Tree 12 := .close 5 0x907292a092a790a4a974
private theorem box27031_0_gram353_checked : box27031_0_gram353.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram351_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram353_run (by decide +kernel)

def box27031_0_gram351 : Tree 12 := .split 4 0xa27090a7a974a470 4 7 (-180338888924004) box27031_0_gram352 box27031_0_gram353
private theorem box27031_0_gram351_checked : box27031_0_gram351.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram350_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram351_run box27031_0_gram351_left_eq box27031_0_gram351_right_eq box27031_0_gram352_checked box27031_0_gram353_checked

private def box27031_0_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram350_right.bind (run row27031Orientation.signs 11 0x907292a0a970a27092a790a4a97470a2a470a270a430))).map Grid.toRows)
private def box27031_0_gram354_run0 : Option (Grid 12) := box27031_0_gram354_run0Rows.map Grid.ofRows
private theorem box27031_0_gram354_run0_eq : (box27031_0_gram350_right.bind (run row27031Orientation.signs 11 0x907292a0a970a27092a790a4a97470a2a470a270a430)) = box27031_0_gram354_run0 := by decide +kernel

private theorem box27031_0_gram354_run : box27031_0_gram350_right.bind (run row27031Orientation.signs 11 0x907292a0a970a27092a790a4a97470a2a470a270a430) = box27031_0_gram354_run0 :=
  box27031_0_gram354_run0_eq

def box27031_0_gram354 : Tree 12 := .close 11 0x907292a0a970a27092a790a4a97470a2a470a270a430
private theorem box27031_0_gram354_checked : box27031_0_gram354.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram350_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram354_run (by decide +kernel)

def box27031_0_gram350 : Tree 12 := .split 3 0x907290a770a2 0 10 (11318231354613) box27031_0_gram351 box27031_0_gram354
private theorem box27031_0_gram350_checked : box27031_0_gram350.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram342_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram350_run box27031_0_gram350_left_eq box27031_0_gram350_right_eq box27031_0_gram351_checked box27031_0_gram354_checked

def box27031_0_gram342 : Tree 12 := .split 2 0xa4977194 0 7 (116736965685092) box27031_0_gram343 box27031_0_gram350
private theorem box27031_0_gram342_checked : box27031_0_gram342.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram341_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram342_run box27031_0_gram342_left_eq box27031_0_gram342_right_eq box27031_0_gram343_checked box27031_0_gram350_checked

private theorem box27031_0_gram355_run : box27031_0_gram341_right.bind (run row27031Orientation.signs 0 0x0) = box27031_0_gram341_right :=
  run_from_zero row27031Orientation.signs 0 box27031_0_gram341_right

private def box27031_0_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram341_right 0 0 0 7 (116736965685092) false).map Grid.toRows)
private def box27031_0_gram355_left : Option (Grid 12) := box27031_0_gram355_leftRows.map Grid.ofRows
private theorem box27031_0_gram355_left_eq : splitChild? row27031Orientation.signs box27031_0_gram341_right 0 0 0 7 (116736965685092) false = box27031_0_gram355_left := by decide +kernel

private def box27031_0_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram341_right 0 0 0 7 (116736965685092) true).map Grid.toRows)
private def box27031_0_gram355_right : Option (Grid 12) := box27031_0_gram355_rightRows.map Grid.ofRows
private theorem box27031_0_gram355_right_eq : splitChild? row27031Orientation.signs box27031_0_gram341_right 0 0 0 7 (116736965685092) true = box27031_0_gram355_right := by decide +kernel

private def box27031_0_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram355_left.bind (run row27031Orientation.signs 10 0x9041214091747140713073a042a0a470a2707340))).map Grid.toRows)
private def box27031_0_gram356_run0 : Option (Grid 12) := box27031_0_gram356_run0Rows.map Grid.ofRows
private theorem box27031_0_gram356_run0_eq : (box27031_0_gram355_left.bind (run row27031Orientation.signs 10 0x9041214091747140713073a042a0a470a2707340)) = box27031_0_gram356_run0 := by decide +kernel

private theorem box27031_0_gram356_run : box27031_0_gram355_left.bind (run row27031Orientation.signs 10 0x9041214091747140713073a042a0a470a2707340) = box27031_0_gram356_run0 :=
  box27031_0_gram356_run0_eq

private def box27031_0_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram356_run0 0 0 0 10 (11318231354613) false).map Grid.toRows)
private def box27031_0_gram356_left : Option (Grid 12) := box27031_0_gram356_leftRows.map Grid.ofRows
private theorem box27031_0_gram356_left_eq : splitChild? row27031Orientation.signs box27031_0_gram356_run0 0 0 0 10 (11318231354613) false = box27031_0_gram356_left := by decide +kernel

private def box27031_0_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram356_run0 0 0 0 10 (11318231354613) true).map Grid.toRows)
private def box27031_0_gram356_right : Option (Grid 12) := box27031_0_gram356_rightRows.map Grid.ofRows
private theorem box27031_0_gram356_right_eq : splitChild? row27031Orientation.signs box27031_0_gram356_run0 0 0 0 10 (11318231354613) true = box27031_0_gram356_right := by decide +kernel

private def box27031_0_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram356_left.bind (run row27031Orientation.signs 8 0x7420429792a1a97142a021a0a270a140))).map Grid.toRows)
private def box27031_0_gram357_run0 : Option (Grid 12) := box27031_0_gram357_run0Rows.map Grid.ofRows
private theorem box27031_0_gram357_run0_eq : (box27031_0_gram356_left.bind (run row27031Orientation.signs 8 0x7420429792a1a97142a021a0a270a140)) = box27031_0_gram357_run0 := by decide +kernel

private theorem box27031_0_gram357_run : box27031_0_gram356_left.bind (run row27031Orientation.signs 8 0x7420429792a1a97142a021a0a270a140) = box27031_0_gram357_run0 :=
  box27031_0_gram357_run0_eq

def box27031_0_gram357 : Tree 12 := .close 8 0x7420429792a1a97142a021a0a270a140
private theorem box27031_0_gram357_checked : box27031_0_gram357.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram356_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram357_run (by decide +kernel)

private def box27031_0_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram356_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_0_gram358_run0 : Option (Grid 12) := box27031_0_gram358_run0Rows.map Grid.ofRows
private theorem box27031_0_gram358_run0_eq : (box27031_0_gram356_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_0_gram358_run0 := by decide +kernel

private theorem box27031_0_gram358_run : box27031_0_gram356_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_0_gram358_run0 :=
  box27031_0_gram358_run0_eq

private def box27031_0_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram358_run0 0 0 4 7 (-132702028681120) false).map Grid.toRows)
private def box27031_0_gram358_left : Option (Grid 12) := box27031_0_gram358_leftRows.map Grid.ofRows
private theorem box27031_0_gram358_left_eq : splitChild? row27031Orientation.signs box27031_0_gram358_run0 0 0 4 7 (-132702028681120) false = box27031_0_gram358_left := by decide +kernel

private def box27031_0_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram358_run0 0 0 4 7 (-132702028681120) true).map Grid.toRows)
private def box27031_0_gram358_right : Option (Grid 12) := box27031_0_gram358_rightRows.map Grid.ofRows
private theorem box27031_0_gram358_right_eq : splitChild? row27031Orientation.signs box27031_0_gram358_run0 0 0 4 7 (-132702028681120) true = box27031_0_gram358_right := by decide +kernel

private def box27031_0_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram358_left.bind (run row27031Orientation.signs 8 0x907292a0a970924090a4a97442a0a470))).map Grid.toRows)
private def box27031_0_gram359_run0 : Option (Grid 12) := box27031_0_gram359_run0Rows.map Grid.ofRows
private theorem box27031_0_gram359_run0_eq : (box27031_0_gram358_left.bind (run row27031Orientation.signs 8 0x907292a0a970924090a4a97442a0a470)) = box27031_0_gram359_run0 := by decide +kernel

private theorem box27031_0_gram359_run : box27031_0_gram358_left.bind (run row27031Orientation.signs 8 0x907292a0a970924090a4a97442a0a470) = box27031_0_gram359_run0 :=
  box27031_0_gram359_run0_eq

def box27031_0_gram359 : Tree 12 := .close 8 0x907292a0a970924090a4a97442a0a470
private theorem box27031_0_gram359_checked : box27031_0_gram359.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram358_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram359_run (by decide +kernel)

private def box27031_0_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram358_right.bind (run row27031Orientation.signs 6 0x907292a092a790a4a974a470))).map Grid.toRows)
private def box27031_0_gram360_run0 : Option (Grid 12) := box27031_0_gram360_run0Rows.map Grid.ofRows
private theorem box27031_0_gram360_run0_eq : (box27031_0_gram358_right.bind (run row27031Orientation.signs 6 0x907292a092a790a4a974a470)) = box27031_0_gram360_run0 := by decide +kernel

private theorem box27031_0_gram360_run : box27031_0_gram358_right.bind (run row27031Orientation.signs 6 0x907292a092a790a4a974a470) = box27031_0_gram360_run0 :=
  box27031_0_gram360_run0_eq

def box27031_0_gram360 : Tree 12 := .close 6 0x907292a092a790a4a974a470
private theorem box27031_0_gram360_checked : box27031_0_gram360.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram358_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram360_run (by decide +kernel)

def box27031_0_gram358 : Tree 12 := .split 1 0xa270 4 7 (-132702028681120) box27031_0_gram359 box27031_0_gram360
private theorem box27031_0_gram358_checked : box27031_0_gram358.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram356_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram358_run box27031_0_gram358_left_eq box27031_0_gram358_right_eq box27031_0_gram359_checked box27031_0_gram360_checked

def box27031_0_gram356 : Tree 12 := .split 10 0x9041214091747140713073a042a0a470a2707340 0 10 (11318231354613) box27031_0_gram357 box27031_0_gram358
private theorem box27031_0_gram356_checked : box27031_0_gram356.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram355_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram356_run box27031_0_gram356_left_eq box27031_0_gram356_right_eq box27031_0_gram357_checked box27031_0_gram358_checked

private def box27031_0_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram355_right.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_0_gram361_run0 : Option (Grid 12) := box27031_0_gram361_run0Rows.map Grid.ofRows
private theorem box27031_0_gram361_run0_eq : (box27031_0_gram355_right.bind (run row27031Orientation.signs 1 0x7340)) = box27031_0_gram361_run0 := by decide +kernel

private theorem box27031_0_gram361_run : box27031_0_gram355_right.bind (run row27031Orientation.signs 1 0x7340) = box27031_0_gram361_run0 :=
  box27031_0_gram361_run0_eq

private def box27031_0_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram361_run0 0 0 0 10 (11318231354613) false).map Grid.toRows)
private def box27031_0_gram361_left : Option (Grid 12) := box27031_0_gram361_leftRows.map Grid.ofRows
private theorem box27031_0_gram361_left_eq : splitChild? row27031Orientation.signs box27031_0_gram361_run0 0 0 0 10 (11318231354613) false = box27031_0_gram361_left := by decide +kernel

private def box27031_0_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram361_run0 0 0 0 10 (11318231354613) true).map Grid.toRows)
private def box27031_0_gram361_right : Option (Grid 12) := box27031_0_gram361_rightRows.map Grid.ofRows
private theorem box27031_0_gram361_right_eq : splitChild? row27031Orientation.signs box27031_0_gram361_run0 0 0 0 10 (11318231354613) true = box27031_0_gram361_right := by decide +kernel

private def box27031_0_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram361_left.bind (run row27031Orientation.signs 2 0xa27070a2))).map Grid.toRows)
private def box27031_0_gram362_run0 : Option (Grid 12) := box27031_0_gram362_run0Rows.map Grid.ofRows
private theorem box27031_0_gram362_run0_eq : (box27031_0_gram361_left.bind (run row27031Orientation.signs 2 0xa27070a2)) = box27031_0_gram362_run0 := by decide +kernel

private theorem box27031_0_gram362_run : box27031_0_gram361_left.bind (run row27031Orientation.signs 2 0xa27070a2) = box27031_0_gram362_run0 :=
  box27031_0_gram362_run0_eq

private def box27031_0_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram362_run0 0 0 4 7 (-132702028681120) false).map Grid.toRows)
private def box27031_0_gram362_left : Option (Grid 12) := box27031_0_gram362_leftRows.map Grid.ofRows
private theorem box27031_0_gram362_left_eq : splitChild? row27031Orientation.signs box27031_0_gram362_run0 0 0 4 7 (-132702028681120) false = box27031_0_gram362_left := by decide +kernel

private def box27031_0_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram362_run0 0 0 4 7 (-132702028681120) true).map Grid.toRows)
private def box27031_0_gram362_right : Option (Grid 12) := box27031_0_gram362_rightRows.map Grid.ofRows
private theorem box27031_0_gram362_right_eq : splitChild? row27031Orientation.signs box27031_0_gram362_run0 0 0 4 7 (-132702028681120) true = box27031_0_gram362_right := by decide +kernel

private def box27031_0_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram362_left.bind (run row27031Orientation.signs 6 0xa0949074907292a7a974a470))).map Grid.toRows)
private def box27031_0_gram363_run0 : Option (Grid 12) := box27031_0_gram363_run0Rows.map Grid.ofRows
private theorem box27031_0_gram363_run0_eq : (box27031_0_gram362_left.bind (run row27031Orientation.signs 6 0xa0949074907292a7a974a470)) = box27031_0_gram363_run0 := by decide +kernel

private theorem box27031_0_gram363_run : box27031_0_gram362_left.bind (run row27031Orientation.signs 6 0xa0949074907292a7a974a470) = box27031_0_gram363_run0 :=
  box27031_0_gram363_run0_eq

def box27031_0_gram363 : Tree 12 := .close 6 0xa0949074907292a7a974a470
private theorem box27031_0_gram363_checked : box27031_0_gram363.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram362_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram363_run (by decide +kernel)

private def box27031_0_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram362_right.bind (run row27031Orientation.signs 5 0x74204297927442a0a470))).map Grid.toRows)
private def box27031_0_gram364_run0 : Option (Grid 12) := box27031_0_gram364_run0Rows.map Grid.ofRows
private theorem box27031_0_gram364_run0_eq : (box27031_0_gram362_right.bind (run row27031Orientation.signs 5 0x74204297927442a0a470)) = box27031_0_gram364_run0 := by decide +kernel

private theorem box27031_0_gram364_run : box27031_0_gram362_right.bind (run row27031Orientation.signs 5 0x74204297927442a0a470) = box27031_0_gram364_run0 :=
  box27031_0_gram364_run0_eq

def box27031_0_gram364 : Tree 12 := .close 5 0x74204297927442a0a470
private theorem box27031_0_gram364_checked : box27031_0_gram364.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram362_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram364_run (by decide +kernel)

def box27031_0_gram362 : Tree 12 := .split 2 0xa27070a2 4 7 (-132702028681120) box27031_0_gram363 box27031_0_gram364
private theorem box27031_0_gram362_checked : box27031_0_gram362.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram361_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram362_run box27031_0_gram362_left_eq box27031_0_gram362_right_eq box27031_0_gram363_checked box27031_0_gram364_checked

private def box27031_0_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram361_right.bind (run row27031Orientation.signs 20 0x709490749072923190312130917490719341327073407140917470a2a2707140713070a273a032a0))).map Grid.toRows)
private def box27031_0_gram365_run0 : Option (Grid 12) := box27031_0_gram365_run0Rows.map Grid.ofRows
private theorem box27031_0_gram365_run0_eq : (box27031_0_gram361_right.bind (run row27031Orientation.signs 20 0x709490749072923190312130917490719341327073407140917470a2a2707140713070a273a032a0)) = box27031_0_gram365_run0 := by decide +kernel

private theorem box27031_0_gram365_run : box27031_0_gram361_right.bind (run row27031Orientation.signs 20 0x709490749072923190312130917490719341327073407140917470a2a2707140713070a273a032a0) = box27031_0_gram365_run0 :=
  box27031_0_gram365_run0_eq

def box27031_0_gram365 : Tree 12 := .close 20 0x709490749072923190312130917490719341327073407140917470a2a2707140713070a273a032a0
private theorem box27031_0_gram365_checked : box27031_0_gram365.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram361_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram365_run (by decide +kernel)

def box27031_0_gram361 : Tree 12 := .split 1 0x7340 0 10 (11318231354613) box27031_0_gram362 box27031_0_gram365
private theorem box27031_0_gram361_checked : box27031_0_gram361.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram355_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram361_run box27031_0_gram361_left_eq box27031_0_gram361_right_eq box27031_0_gram362_checked box27031_0_gram365_checked

def box27031_0_gram355 : Tree 12 := .split 0 0x0 0 7 (116736965685092) box27031_0_gram356 box27031_0_gram361
private theorem box27031_0_gram355_checked : box27031_0_gram355.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram341_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram355_run box27031_0_gram355_left_eq box27031_0_gram355_right_eq box27031_0_gram356_checked box27031_0_gram361_checked

def box27031_0_gram341 : Tree 12 := .split 1 0xa430 4 7 (-156520458802562) box27031_0_gram342 box27031_0_gram355
private theorem box27031_0_gram341_checked : box27031_0_gram341.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram340_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram341_run box27031_0_gram341_left_eq box27031_0_gram341_right_eq box27031_0_gram342_checked box27031_0_gram355_checked

private def box27031_0_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram340_right.bind (run row27031Orientation.signs 11 0x713080a370a2a270a340734070a273a032a0a430a230))).map Grid.toRows)
private def box27031_0_gram366_run0 : Option (Grid 12) := box27031_0_gram366_run0Rows.map Grid.ofRows
private theorem box27031_0_gram366_run0_eq : (box27031_0_gram340_right.bind (run row27031Orientation.signs 11 0x713080a370a2a270a340734070a273a032a0a430a230)) = box27031_0_gram366_run0 := by decide +kernel

private theorem box27031_0_gram366_run : box27031_0_gram340_right.bind (run row27031Orientation.signs 11 0x713080a370a2a270a340734070a273a032a0a430a230) = box27031_0_gram366_run0 :=
  box27031_0_gram366_run0_eq

private def box27031_0_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram366_run0 0 0 4 7 (-156520458802562) false).map Grid.toRows)
private def box27031_0_gram366_left : Option (Grid 12) := box27031_0_gram366_leftRows.map Grid.ofRows
private theorem box27031_0_gram366_left_eq : splitChild? row27031Orientation.signs box27031_0_gram366_run0 0 0 4 7 (-156520458802562) false = box27031_0_gram366_left := by decide +kernel

private def box27031_0_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram366_run0 0 0 4 7 (-156520458802562) true).map Grid.toRows)
private def box27031_0_gram366_right : Option (Grid 12) := box27031_0_gram366_rightRows.map Grid.ofRows
private theorem box27031_0_gram366_right_eq : splitChild? row27031Orientation.signs box27031_0_gram366_run0 0 0 4 7 (-156520458802562) true = box27031_0_gram366_right := by decide +kernel

private def box27031_0_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram366_left.bind (run row27031Orientation.signs 32 0x209790a47094a97492a3a273907293a03270a3407340a43092a790a4a974a054a27370a2a450a340541050a4a2733270a4507340541090a750a454a1a140a130a340a974a470))).map Grid.toRows)
private def box27031_0_gram367_run0 : Option (Grid 12) := box27031_0_gram367_run0Rows.map Grid.ofRows
private theorem box27031_0_gram367_run0_eq : (box27031_0_gram366_left.bind (run row27031Orientation.signs 32 0x209790a47094a97492a3a273907293a03270a3407340a43092a790a4a974a054a27370a2a450a340541050a4a2733270a4507340541090a750a454a1a140a130a340a974a470)) = box27031_0_gram367_run0 := by decide +kernel

private def box27031_0_gram367_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram367_run0.bind (run row27031Orientation.signs 3 0x209790a47094))).map Grid.toRows)
private def box27031_0_gram367_run32 : Option (Grid 12) := box27031_0_gram367_run32Rows.map Grid.ofRows
private theorem box27031_0_gram367_run32_eq : (box27031_0_gram367_run0.bind (run row27031Orientation.signs 3 0x209790a47094)) = box27031_0_gram367_run32 := by decide +kernel

private theorem box27031_0_gram367_run : box27031_0_gram366_left.bind (run row27031Orientation.signs 35 0x209790a47094a97492a3a273907293a03270a3407340a43092a790a4a974a054a27370a2a450a340541050a4a2733270a4507340541090a750a454a1a140a130a340a974a470) = box27031_0_gram367_run32 :=
  run_from_eq row27031Orientation.signs 32 3 0x209790a47094a97492a3a273907293a03270a3407340a43092a790a4a974a054a27370a2a450a340541050a4a2733270a4507340541090a750a454a1a140a130a340a974a470 box27031_0_gram367_run0_eq (box27031_0_gram367_run32_eq)

def box27031_0_gram367 : Tree 12 := .close 35 0x209790a47094a97492a3a273907293a03270a3407340a43092a790a4a974a054a27370a2a450a340541050a4a2733270a4507340541090a750a454a1a140a130a340a974a470
private theorem box27031_0_gram367_checked : box27031_0_gram367.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram366_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram367_run (by decide +kernel)

private def box27031_0_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram366_right.bind (run row27031Orientation.signs 5 0x93412130917432707140))).map Grid.toRows)
private def box27031_0_gram368_run0 : Option (Grid 12) := box27031_0_gram368_run0Rows.map Grid.ofRows
private theorem box27031_0_gram368_run0_eq : (box27031_0_gram366_right.bind (run row27031Orientation.signs 5 0x93412130917432707140)) = box27031_0_gram368_run0 := by decide +kernel

private theorem box27031_0_gram368_run : box27031_0_gram366_right.bind (run row27031Orientation.signs 5 0x93412130917432707140) = box27031_0_gram368_run0 :=
  box27031_0_gram368_run0_eq

private def box27031_0_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram368_run0 0 0 0 7 (106855767224696) false).map Grid.toRows)
private def box27031_0_gram368_left : Option (Grid 12) := box27031_0_gram368_leftRows.map Grid.ofRows
private theorem box27031_0_gram368_left_eq : splitChild? row27031Orientation.signs box27031_0_gram368_run0 0 0 0 7 (106855767224696) false = box27031_0_gram368_left := by decide +kernel

private def box27031_0_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram368_run0 0 0 0 7 (106855767224696) true).map Grid.toRows)
private def box27031_0_gram368_right : Option (Grid 12) := box27031_0_gram368_rightRows.map Grid.ofRows
private theorem box27031_0_gram368_right_eq : splitChild? row27031Orientation.signs box27031_0_gram368_run0 0 0 0 7 (106855767224696) true = box27031_0_gram368_right := by decide +kernel

private def box27031_0_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram368_left.bind (run row27031Orientation.signs 6 0x904142704231427032707340))).map Grid.toRows)
private def box27031_0_gram369_run0 : Option (Grid 12) := box27031_0_gram369_run0Rows.map Grid.ofRows
private theorem box27031_0_gram369_run0_eq : (box27031_0_gram368_left.bind (run row27031Orientation.signs 6 0x904142704231427032707340)) = box27031_0_gram369_run0 := by decide +kernel

private theorem box27031_0_gram369_run : box27031_0_gram368_left.bind (run row27031Orientation.signs 6 0x904142704231427032707340) = box27031_0_gram369_run0 :=
  box27031_0_gram369_run0_eq

private def box27031_0_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram369_run0 0 0 0 10 (59201686999071) false).map Grid.toRows)
private def box27031_0_gram369_left : Option (Grid 12) := box27031_0_gram369_leftRows.map Grid.ofRows
private theorem box27031_0_gram369_left_eq : splitChild? row27031Orientation.signs box27031_0_gram369_run0 0 0 0 10 (59201686999071) false = box27031_0_gram369_left := by decide +kernel

private def box27031_0_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram369_run0 0 0 0 10 (59201686999071) true).map Grid.toRows)
private def box27031_0_gram369_right : Option (Grid 12) := box27031_0_gram369_rightRows.map Grid.ofRows
private theorem box27031_0_gram369_right_eq : splitChild? row27031Orientation.signs box27031_0_gram369_run0 0 0 0 10 (59201686999071) true = box27031_0_gram369_right := by decide +kernel

private def box27031_0_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram369_left.bind (run row27031Orientation.signs 10 0xa072a240a497a9404297907292a7a974a470a270))).map Grid.toRows)
private def box27031_0_gram370_run0 : Option (Grid 12) := box27031_0_gram370_run0Rows.map Grid.ofRows
private theorem box27031_0_gram370_run0_eq : (box27031_0_gram369_left.bind (run row27031Orientation.signs 10 0xa072a240a497a9404297907292a7a974a470a270)) = box27031_0_gram370_run0 := by decide +kernel

private theorem box27031_0_gram370_run : box27031_0_gram369_left.bind (run row27031Orientation.signs 10 0xa072a240a497a9404297907292a7a974a470a270) = box27031_0_gram370_run0 :=
  box27031_0_gram370_run0_eq

def box27031_0_gram370 : Tree 12 := .close 10 0xa072a240a497a9404297907292a7a974a470a270
private theorem box27031_0_gram370_checked : box27031_0_gram370.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram369_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram370_run (by decide +kernel)

private def box27031_0_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram369_right.bind (run row27031Orientation.signs 6 0xa45154a0a470a140a430a130))).map Grid.toRows)
private def box27031_0_gram371_run0 : Option (Grid 12) := box27031_0_gram371_run0Rows.map Grid.ofRows
private theorem box27031_0_gram371_run0_eq : (box27031_0_gram369_right.bind (run row27031Orientation.signs 6 0xa45154a0a470a140a430a130)) = box27031_0_gram371_run0 := by decide +kernel

private theorem box27031_0_gram371_run : box27031_0_gram369_right.bind (run row27031Orientation.signs 6 0xa45154a0a470a140a430a130) = box27031_0_gram371_run0 :=
  box27031_0_gram371_run0_eq

def box27031_0_gram371 : Tree 12 := .close 6 0xa45154a0a470a140a430a130
private theorem box27031_0_gram371_checked : box27031_0_gram371.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram369_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram371_run (by decide +kernel)

def box27031_0_gram369 : Tree 12 := .split 6 0x904142704231427032707340 0 10 (59201686999071) box27031_0_gram370 box27031_0_gram371
private theorem box27031_0_gram369_checked : box27031_0_gram369.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram368_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram369_run box27031_0_gram369_left_eq box27031_0_gram369_right_eq box27031_0_gram370_checked box27031_0_gram371_checked

private def box27031_0_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram368_right.bind (run row27031Orientation.signs 22 0x7094907470a2907292819871903182a021a0a270a130713090a7a974917470a2a07287a0a470a27073407140))).map Grid.toRows)
private def box27031_0_gram372_run0 : Option (Grid 12) := box27031_0_gram372_run0Rows.map Grid.ofRows
private theorem box27031_0_gram372_run0_eq : (box27031_0_gram368_right.bind (run row27031Orientation.signs 22 0x7094907470a2907292819871903182a021a0a270a130713090a7a974917470a2a07287a0a470a27073407140)) = box27031_0_gram372_run0 := by decide +kernel

private theorem box27031_0_gram372_run : box27031_0_gram368_right.bind (run row27031Orientation.signs 22 0x7094907470a2907292819871903182a021a0a270a130713090a7a974917470a2a07287a0a470a27073407140) = box27031_0_gram372_run0 :=
  box27031_0_gram372_run0_eq

def box27031_0_gram372 : Tree 12 := .close 22 0x7094907470a2907292819871903182a021a0a270a130713090a7a974917470a2a07287a0a470a27073407140
private theorem box27031_0_gram372_checked : box27031_0_gram372.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram368_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram372_run (by decide +kernel)

def box27031_0_gram368 : Tree 12 := .split 5 0x93412130917432707140 0 7 (106855767224696) box27031_0_gram369 box27031_0_gram372
private theorem box27031_0_gram368_checked : box27031_0_gram368.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram366_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram368_run box27031_0_gram368_left_eq box27031_0_gram368_right_eq box27031_0_gram369_checked box27031_0_gram372_checked

def box27031_0_gram366 : Tree 12 := .split 11 0x713080a370a2a270a340734070a273a032a0a430a230 4 7 (-156520458802562) box27031_0_gram367 box27031_0_gram368
private theorem box27031_0_gram366_checked : box27031_0_gram366.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram340_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram366_run box27031_0_gram366_left_eq box27031_0_gram366_right_eq box27031_0_gram367_checked box27031_0_gram368_checked

def box27031_0_gram340 : Tree 12 := .split 0 0x0 0 10 (35259959176842) box27031_0_gram341 box27031_0_gram366
private theorem box27031_0_gram340_checked : box27031_0_gram340.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram322_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram340_run box27031_0_gram340_left_eq box27031_0_gram340_right_eq box27031_0_gram341_checked box27031_0_gram366_checked

def box27031_0_gram322 : Tree 12 := .split 1 0xa497 0 7 (82861191784946) box27031_0_gram323 box27031_0_gram340
private theorem box27031_0_gram322_checked : box27031_0_gram322.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram321_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram322_run box27031_0_gram322_left_eq box27031_0_gram322_right_eq box27031_0_gram323_checked box27031_0_gram340_checked

private theorem box27031_0_gram373_run : box27031_0_gram321_right.bind (run row27031Orientation.signs 0 0x0) = box27031_0_gram321_right :=
  run_from_zero row27031Orientation.signs 0 box27031_0_gram321_right

private def box27031_0_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram321_right 0 0 0 7 (82861191784946) false).map Grid.toRows)
private def box27031_0_gram373_left : Option (Grid 12) := box27031_0_gram373_leftRows.map Grid.ofRows
private theorem box27031_0_gram373_left_eq : splitChild? row27031Orientation.signs box27031_0_gram321_right 0 0 0 7 (82861191784946) false = box27031_0_gram373_left := by decide +kernel

private def box27031_0_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram321_right 0 0 0 7 (82861191784946) true).map Grid.toRows)
private def box27031_0_gram373_right : Option (Grid 12) := box27031_0_gram373_rightRows.map Grid.ofRows
private theorem box27031_0_gram373_right_eq : splitChild? row27031Orientation.signs box27031_0_gram321_right 0 0 0 7 (82861191784946) true = box27031_0_gram373_right := by decide +kernel

private def box27031_0_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram373_left.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_0_gram374_run0 : Option (Grid 12) := box27031_0_gram374_run0Rows.map Grid.ofRows
private theorem box27031_0_gram374_run0_eq : (box27031_0_gram373_left.bind (run row27031Orientation.signs 1 0x7340)) = box27031_0_gram374_run0 := by decide +kernel

private theorem box27031_0_gram374_run : box27031_0_gram373_left.bind (run row27031Orientation.signs 1 0x7340) = box27031_0_gram374_run0 :=
  box27031_0_gram374_run0_eq

private def box27031_0_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram374_run0 0 0 0 10 (35259959176842) false).map Grid.toRows)
private def box27031_0_gram374_left : Option (Grid 12) := box27031_0_gram374_leftRows.map Grid.ofRows
private theorem box27031_0_gram374_left_eq : splitChild? row27031Orientation.signs box27031_0_gram374_run0 0 0 0 10 (35259959176842) false = box27031_0_gram374_left := by decide +kernel

private def box27031_0_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram374_run0 0 0 0 10 (35259959176842) true).map Grid.toRows)
private def box27031_0_gram374_right : Option (Grid 12) := box27031_0_gram374_rightRows.map Grid.ofRows
private theorem box27031_0_gram374_right_eq : splitChild? row27031Orientation.signs box27031_0_gram374_run0 0 0 0 10 (35259959176842) true = box27031_0_gram374_right := by decide +kernel

private def box27031_0_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram374_left.bind (run row27031Orientation.signs 26 0xa084804384a0a480a47080437480847087a080438470804387a08470804387a08470804387a084708043847087a080a3a430a310))).map Grid.toRows)
private def box27031_0_gram375_run0 : Option (Grid 12) := box27031_0_gram375_run0Rows.map Grid.ofRows
private theorem box27031_0_gram375_run0_eq : (box27031_0_gram374_left.bind (run row27031Orientation.signs 26 0xa084804384a0a480a47080437480847087a080438470804387a08470804387a08470804387a084708043847087a080a3a430a310)) = box27031_0_gram375_run0 := by decide +kernel

private theorem box27031_0_gram375_run : box27031_0_gram374_left.bind (run row27031Orientation.signs 26 0xa084804384a0a480a47080437480847087a080438470804387a08470804387a08470804387a084708043847087a080a3a430a310) = box27031_0_gram375_run0 :=
  box27031_0_gram375_run0_eq

def box27031_0_gram375 : Tree 12 := .close 26 0xa084804384a0a480a47080437480847087a080438470804387a08470804387a08470804387a084708043847087a080a3a430a310
private theorem box27031_0_gram375_checked : box27031_0_gram375.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram374_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram375_run (by decide +kernel)

private def box27031_0_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram374_right.bind (run row27031Orientation.signs 5 0x713080a373a0a430a320))).map Grid.toRows)
private def box27031_0_gram376_run0 : Option (Grid 12) := box27031_0_gram376_run0Rows.map Grid.ofRows
private theorem box27031_0_gram376_run0_eq : (box27031_0_gram374_right.bind (run row27031Orientation.signs 5 0x713080a373a0a430a320)) = box27031_0_gram376_run0 := by decide +kernel

private theorem box27031_0_gram376_run : box27031_0_gram374_right.bind (run row27031Orientation.signs 5 0x713080a373a0a430a320) = box27031_0_gram376_run0 :=
  box27031_0_gram376_run0_eq

private def box27031_0_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram376_run0 0 0 4 7 (-61246738316794) false).map Grid.toRows)
private def box27031_0_gram376_left : Option (Grid 12) := box27031_0_gram376_leftRows.map Grid.ofRows
private theorem box27031_0_gram376_left_eq : splitChild? row27031Orientation.signs box27031_0_gram376_run0 0 0 4 7 (-61246738316794) false = box27031_0_gram376_left := by decide +kernel

private def box27031_0_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram376_run0 0 0 4 7 (-61246738316794) true).map Grid.toRows)
private def box27031_0_gram376_right : Option (Grid 12) := box27031_0_gram376_rightRows.map Grid.ofRows
private theorem box27031_0_gram376_right_eq : splitChild? row27031Orientation.signs box27031_0_gram376_run0 0 0 4 7 (-61246738316794) true = box27031_0_gram376_right := by decide +kernel

private def box27031_0_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram376_left.bind (run row27031Orientation.signs 7 0x3210213032707340a49773417140))).map Grid.toRows)
private def box27031_0_gram377_run0 : Option (Grid 12) := box27031_0_gram377_run0Rows.map Grid.ofRows
private theorem box27031_0_gram377_run0_eq : (box27031_0_gram376_left.bind (run row27031Orientation.signs 7 0x3210213032707340a49773417140)) = box27031_0_gram377_run0 := by decide +kernel

private theorem box27031_0_gram377_run : box27031_0_gram376_left.bind (run row27031Orientation.signs 7 0x3210213032707340a49773417140) = box27031_0_gram377_run0 :=
  box27031_0_gram377_run0_eq

private def box27031_0_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram377_run0 0 0 0 7 (48235534929428) false).map Grid.toRows)
private def box27031_0_gram377_left : Option (Grid 12) := box27031_0_gram377_leftRows.map Grid.ofRows
private theorem box27031_0_gram377_left_eq : splitChild? row27031Orientation.signs box27031_0_gram377_run0 0 0 0 7 (48235534929428) false = box27031_0_gram377_left := by decide +kernel

private def box27031_0_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram377_run0 0 0 0 7 (48235534929428) true).map Grid.toRows)
private def box27031_0_gram377_right : Option (Grid 12) := box27031_0_gram377_rightRows.map Grid.ofRows
private theorem box27031_0_gram377_right_eq : splitChild? row27031Orientation.signs box27031_0_gram377_run0 0 0 0 7 (48235534929428) true = box27031_0_gram377_right := by decide +kernel

private def box27031_0_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram377_left.bind (run row27031Orientation.signs 21 0x429792a14231a24042302130a120321091439341a1402130a97491744231a47042703270734071407130))).map Grid.toRows)
private def box27031_0_gram378_run0 : Option (Grid 12) := box27031_0_gram378_run0Rows.map Grid.ofRows
private theorem box27031_0_gram378_run0_eq : (box27031_0_gram377_left.bind (run row27031Orientation.signs 21 0x429792a14231a24042302130a120321091439341a1402130a97491744231a47042703270734071407130)) = box27031_0_gram378_run0 := by decide +kernel

private theorem box27031_0_gram378_run : box27031_0_gram377_left.bind (run row27031Orientation.signs 21 0x429792a14231a24042302130a120321091439341a1402130a97491744231a47042703270734071407130) = box27031_0_gram378_run0 :=
  box27031_0_gram378_run0_eq

def box27031_0_gram378 : Tree 12 := .close 21 0x429792a14231a24042302130a120321091439341a1402130a97491744231a47042703270734071407130
private theorem box27031_0_gram378_checked : box27031_0_gram378.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram377_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram378_run (by decide +kernel)

private def box27031_0_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram377_right.bind (run row27031Orientation.signs 14 0xa120a45142315021213032102130a120321021309174327073407140))).map Grid.toRows)
private def box27031_0_gram379_run0 : Option (Grid 12) := box27031_0_gram379_run0Rows.map Grid.ofRows
private theorem box27031_0_gram379_run0_eq : (box27031_0_gram377_right.bind (run row27031Orientation.signs 14 0xa120a45142315021213032102130a120321021309174327073407140)) = box27031_0_gram379_run0 := by decide +kernel

private theorem box27031_0_gram379_run : box27031_0_gram377_right.bind (run row27031Orientation.signs 14 0xa120a45142315021213032102130a120321021309174327073407140) = box27031_0_gram379_run0 :=
  box27031_0_gram379_run0_eq

private def box27031_0_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram379_run0 0 0 0 10 (59201686999071) false).map Grid.toRows)
private def box27031_0_gram379_left : Option (Grid 12) := box27031_0_gram379_leftRows.map Grid.ofRows
private theorem box27031_0_gram379_left_eq : splitChild? row27031Orientation.signs box27031_0_gram379_run0 0 0 0 10 (59201686999071) false = box27031_0_gram379_left := by decide +kernel

private def box27031_0_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram379_run0 0 0 0 10 (59201686999071) true).map Grid.toRows)
private def box27031_0_gram379_right : Option (Grid 12) := box27031_0_gram379_rightRows.map Grid.ofRows
private theorem box27031_0_gram379_right_eq : splitChild? row27031Orientation.signs box27031_0_gram379_run0 0 0 0 10 (59201686999071) true = box27031_0_gram379_right := by decide +kernel

private def box27031_0_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram379_left.bind (run row27031Orientation.signs 7 0x3240429792a1a140a974a470a270))).map Grid.toRows)
private def box27031_0_gram380_run0 : Option (Grid 12) := box27031_0_gram380_run0Rows.map Grid.ofRows
private theorem box27031_0_gram380_run0_eq : (box27031_0_gram379_left.bind (run row27031Orientation.signs 7 0x3240429792a1a140a974a470a270)) = box27031_0_gram380_run0 := by decide +kernel

private theorem box27031_0_gram380_run : box27031_0_gram379_left.bind (run row27031Orientation.signs 7 0x3240429792a1a140a974a470a270) = box27031_0_gram380_run0 :=
  box27031_0_gram380_run0_eq

def box27031_0_gram380 : Tree 12 := .close 7 0x3240429792a1a140a974a470a270
private theorem box27031_0_gram380_checked : box27031_0_gram380.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram379_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram380_run (by decide +kernel)

private def box27031_0_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram379_right.bind (run row27031Orientation.signs 8 0xa051504154a0a14054a1a451a470a120))).map Grid.toRows)
private def box27031_0_gram381_run0 : Option (Grid 12) := box27031_0_gram381_run0Rows.map Grid.ofRows
private theorem box27031_0_gram381_run0_eq : (box27031_0_gram379_right.bind (run row27031Orientation.signs 8 0xa051504154a0a14054a1a451a470a120)) = box27031_0_gram381_run0 := by decide +kernel

private theorem box27031_0_gram381_run : box27031_0_gram379_right.bind (run row27031Orientation.signs 8 0xa051504154a0a14054a1a451a470a120) = box27031_0_gram381_run0 :=
  box27031_0_gram381_run0_eq

def box27031_0_gram381 : Tree 12 := .close 8 0xa051504154a0a14054a1a451a470a120
private theorem box27031_0_gram381_checked : box27031_0_gram381.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram379_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram381_run (by decide +kernel)

def box27031_0_gram379 : Tree 12 := .split 14 0xa120a45142315021213032102130a120321021309174327073407140 0 10 (59201686999071) box27031_0_gram380 box27031_0_gram381
private theorem box27031_0_gram379_checked : box27031_0_gram379.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram377_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram379_run box27031_0_gram379_left_eq box27031_0_gram379_right_eq box27031_0_gram380_checked box27031_0_gram381_checked

def box27031_0_gram377 : Tree 12 := .split 7 0x3210213032707340a49773417140 0 7 (48235534929428) box27031_0_gram378 box27031_0_gram379
private theorem box27031_0_gram377_checked : box27031_0_gram377.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram376_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram377_run box27031_0_gram377_left_eq box27031_0_gram377_right_eq box27031_0_gram378_checked box27031_0_gram379_checked

private def box27031_0_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram376_right.bind (run row27031Orientation.signs 32 0x90323291934190419231327073409140214070a4914390727032a45193414231a1802140321073a891438043934190419231423187a084a0a4808740a3402140321091438043a4519341423184a021404230a120321091438043a451934142319031847087402130a1203210914390438043934184708740213091438043934184703270874073404297917480437341a470847087407140))).map Grid.toRows)
private def box27031_0_gram382_run0 : Option (Grid 12) := box27031_0_gram382_run0Rows.map Grid.ofRows
private theorem box27031_0_gram382_run0_eq : (box27031_0_gram376_right.bind (run row27031Orientation.signs 32 0x90323291934190419231327073409140214070a4914390727032a45193414231a1802140321073a891438043934190419231423187a084a0a4808740a3402140321091438043a4519341423184a021404230a120321091438043a451934142319031847087402130a1203210914390438043934184708740213091438043934184703270874073404297917480437341a470847087407140)) = box27031_0_gram382_run0 := by decide +kernel

private def box27031_0_gram382_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram382_run0.bind (run row27031Orientation.signs 32 0x90323291934190419231327073409140214070a4914390727032a45193414231a1802140321073a891438043934190419231423187a084a0a4808740a3402140321091438043a4519341423184a021404230a12032109143))).map Grid.toRows)
private def box27031_0_gram382_run32 : Option (Grid 12) := box27031_0_gram382_run32Rows.map Grid.ofRows
private theorem box27031_0_gram382_run32_eq : (box27031_0_gram382_run0.bind (run row27031Orientation.signs 32 0x90323291934190419231327073409140214070a4914390727032a45193414231a1802140321073a891438043934190419231423187a084a0a4808740a3402140321091438043a4519341423184a021404230a12032109143)) = box27031_0_gram382_run32 := by decide +kernel

private def box27031_0_gram382_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram382_run32.bind (run row27031Orientation.signs 12 0x90323291934190419231327073409140214070a491439072))).map Grid.toRows)
private def box27031_0_gram382_run64 : Option (Grid 12) := box27031_0_gram382_run64Rows.map Grid.ofRows
private theorem box27031_0_gram382_run64_eq : (box27031_0_gram382_run32.bind (run row27031Orientation.signs 12 0x90323291934190419231327073409140214070a491439072)) = box27031_0_gram382_run64 := by decide +kernel

private theorem box27031_0_gram382_run : box27031_0_gram376_right.bind (run row27031Orientation.signs 76 0x90323291934190419231327073409140214070a4914390727032a45193414231a1802140321073a891438043934190419231423187a084a0a4808740a3402140321091438043a4519341423184a021404230a120321091438043a451934142319031847087402130a1203210914390438043934184708740213091438043934184703270874073404297917480437341a470847087407140) = box27031_0_gram382_run64 :=
  run_from_eq row27031Orientation.signs 32 44 0x90323291934190419231327073409140214070a4914390727032a45193414231a1802140321073a891438043934190419231423187a084a0a4808740a3402140321091438043a4519341423184a021404230a120321091438043a451934142319031847087402130a1203210914390438043934184708740213091438043934184703270874073404297917480437341a470847087407140 box27031_0_gram382_run0_eq (run_from_eq row27031Orientation.signs 32 12 0x90323291934190419231327073409140214070a4914390727032a45193414231a1802140321073a891438043934190419231423187a084a0a4808740a3402140321091438043a4519341423184a021404230a12032109143 box27031_0_gram382_run32_eq (box27031_0_gram382_run64_eq))

def box27031_0_gram382 : Tree 12 := .close 76 0x90323291934190419231327073409140214070a4914390727032a45193414231a1802140321073a891438043934190419231423187a084a0a4808740a3402140321091438043a4519341423184a021404230a120321091438043a451934142319031847087402130a1203210914390438043934184708740213091438043934184703270874073404297917480437341a470847087407140
private theorem box27031_0_gram382_checked : box27031_0_gram382.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram376_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram382_run (by decide +kernel)

def box27031_0_gram376 : Tree 12 := .split 5 0x713080a373a0a430a320 4 7 (-61246738316794) box27031_0_gram377 box27031_0_gram382
private theorem box27031_0_gram376_checked : box27031_0_gram376.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram374_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram376_run box27031_0_gram376_left_eq box27031_0_gram376_right_eq box27031_0_gram377_checked box27031_0_gram382_checked

def box27031_0_gram374 : Tree 12 := .split 1 0x7340 0 10 (35259959176842) box27031_0_gram375 box27031_0_gram376
private theorem box27031_0_gram374_checked : box27031_0_gram374.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram373_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram374_run box27031_0_gram374_left_eq box27031_0_gram374_right_eq box27031_0_gram375_checked box27031_0_gram376_checked

private theorem box27031_0_gram383_run : box27031_0_gram373_right.bind (run row27031Orientation.signs 0 0x0) = box27031_0_gram373_right :=
  run_from_zero row27031Orientation.signs 0 box27031_0_gram373_right

private def box27031_0_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram373_right 0 0 0 10 (35259959176842) false).map Grid.toRows)
private def box27031_0_gram383_left : Option (Grid 12) := box27031_0_gram383_leftRows.map Grid.ofRows
private theorem box27031_0_gram383_left_eq : splitChild? row27031Orientation.signs box27031_0_gram373_right 0 0 0 10 (35259959176842) false = box27031_0_gram383_left := by decide +kernel

private def box27031_0_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram373_right 0 0 0 10 (35259959176842) true).map Grid.toRows)
private def box27031_0_gram383_right : Option (Grid 12) := box27031_0_gram383_rightRows.map Grid.ofRows
private theorem box27031_0_gram383_right_eq : splitChild? row27031Orientation.signs box27031_0_gram373_right 0 0 0 10 (35259959176842) true = box27031_0_gram383_right := by decide +kernel

private def box27031_0_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram383_left.bind (run row27031Orientation.signs 5 0x7340712080a370a2a430))).map Grid.toRows)
private def box27031_0_gram384_run0 : Option (Grid 12) := box27031_0_gram384_run0Rows.map Grid.ofRows
private theorem box27031_0_gram384_run0_eq : (box27031_0_gram383_left.bind (run row27031Orientation.signs 5 0x7340712080a370a2a430)) = box27031_0_gram384_run0 := by decide +kernel

private theorem box27031_0_gram384_run : box27031_0_gram383_left.bind (run row27031Orientation.signs 5 0x7340712080a370a2a430) = box27031_0_gram384_run0 :=
  box27031_0_gram384_run0_eq

private def box27031_0_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram384_run0 0 0 4 7 (-61246738316794) false).map Grid.toRows)
private def box27031_0_gram384_left : Option (Grid 12) := box27031_0_gram384_leftRows.map Grid.ofRows
private theorem box27031_0_gram384_left_eq : splitChild? row27031Orientation.signs box27031_0_gram384_run0 0 0 4 7 (-61246738316794) false = box27031_0_gram384_left := by decide +kernel

private def box27031_0_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram384_run0 0 0 4 7 (-61246738316794) true).map Grid.toRows)
private def box27031_0_gram384_right : Option (Grid 12) := box27031_0_gram384_rightRows.map Grid.ofRows
private theorem box27031_0_gram384_right_eq : splitChild? row27031Orientation.signs box27031_0_gram384_run0 0 0 4 7 (-61246738316794) true = box27031_0_gram384_right := by decide +kernel

private def box27031_0_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram384_left.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_0_gram385_run0 : Option (Grid 12) := box27031_0_gram385_run0Rows.map Grid.ofRows
private theorem box27031_0_gram385_run0_eq : (box27031_0_gram384_left.bind (run row27031Orientation.signs 1 0x4297)) = box27031_0_gram385_run0 := by decide +kernel

private theorem box27031_0_gram385_run : box27031_0_gram384_left.bind (run row27031Orientation.signs 1 0x4297) = box27031_0_gram385_run0 :=
  box27031_0_gram385_run0_eq

private def box27031_0_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram385_run0 0 0 0 7 (116736965685092) false).map Grid.toRows)
private def box27031_0_gram385_left : Option (Grid 12) := box27031_0_gram385_leftRows.map Grid.ofRows
private theorem box27031_0_gram385_left_eq : splitChild? row27031Orientation.signs box27031_0_gram385_run0 0 0 0 7 (116736965685092) false = box27031_0_gram385_left := by decide +kernel

private def box27031_0_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram385_run0 0 0 0 7 (116736965685092) true).map Grid.toRows)
private def box27031_0_gram385_right : Option (Grid 12) := box27031_0_gram385_rightRows.map Grid.ofRows
private theorem box27031_0_gram385_right_eq : splitChild? row27031Orientation.signs box27031_0_gram385_run0 0 0 0 7 (116736965685092) true = box27031_0_gram385_right := by decide +kernel

private def box27031_0_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram385_left.bind (run row27031Orientation.signs 9 0x42979274742042979274427042a0a470a270))).map Grid.toRows)
private def box27031_0_gram386_run0 : Option (Grid 12) := box27031_0_gram386_run0Rows.map Grid.ofRows
private theorem box27031_0_gram386_run0_eq : (box27031_0_gram385_left.bind (run row27031Orientation.signs 9 0x42979274742042979274427042a0a470a270)) = box27031_0_gram386_run0 := by decide +kernel

private theorem box27031_0_gram386_run : box27031_0_gram385_left.bind (run row27031Orientation.signs 9 0x42979274742042979274427042a0a470a270) = box27031_0_gram386_run0 :=
  box27031_0_gram386_run0_eq

def box27031_0_gram386 : Tree 12 := .close 9 0x42979274742042979274427042a0a470a270
private theorem box27031_0_gram386_checked : box27031_0_gram386.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram385_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram386_run (by decide +kernel)

private def box27031_0_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram385_right.bind (run row27031Orientation.signs 15 0x7420429792744270423142302130327073417140713070a273a0a2707340))).map Grid.toRows)
private def box27031_0_gram387_run0 : Option (Grid 12) := box27031_0_gram387_run0Rows.map Grid.ofRows
private theorem box27031_0_gram387_run0_eq : (box27031_0_gram385_right.bind (run row27031Orientation.signs 15 0x7420429792744270423142302130327073417140713070a273a0a2707340)) = box27031_0_gram387_run0 := by decide +kernel

private theorem box27031_0_gram387_run : box27031_0_gram385_right.bind (run row27031Orientation.signs 15 0x7420429792744270423142302130327073417140713070a273a0a2707340) = box27031_0_gram387_run0 :=
  box27031_0_gram387_run0_eq

def box27031_0_gram387 : Tree 12 := .close 15 0x7420429792744270423142302130327073417140713070a273a0a2707340
private theorem box27031_0_gram387_checked : box27031_0_gram387.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram385_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram387_run (by decide +kernel)

def box27031_0_gram385 : Tree 12 := .split 1 0x4297 0 7 (116736965685092) box27031_0_gram386 box27031_0_gram387
private theorem box27031_0_gram385_checked : box27031_0_gram385.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram384_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram385_run box27031_0_gram385_left_eq box27031_0_gram385_right_eq box27031_0_gram386_checked box27031_0_gram387_checked

private def box27031_0_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram384_right.bind (run row27031Orientation.signs 7 0x7341713073417130429773417140))).map Grid.toRows)
private def box27031_0_gram388_run0 : Option (Grid 12) := box27031_0_gram388_run0Rows.map Grid.ofRows
private theorem box27031_0_gram388_run0_eq : (box27031_0_gram384_right.bind (run row27031Orientation.signs 7 0x7341713073417130429773417140)) = box27031_0_gram388_run0 := by decide +kernel

private theorem box27031_0_gram388_run : box27031_0_gram384_right.bind (run row27031Orientation.signs 7 0x7341713073417130429773417140) = box27031_0_gram388_run0 :=
  box27031_0_gram388_run0_eq

private def box27031_0_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram388_run0 0 0 0 7 (116736965685092) false).map Grid.toRows)
private def box27031_0_gram388_left : Option (Grid 12) := box27031_0_gram388_leftRows.map Grid.ofRows
private theorem box27031_0_gram388_left_eq : splitChild? row27031Orientation.signs box27031_0_gram388_run0 0 0 0 7 (116736965685092) false = box27031_0_gram388_left := by decide +kernel

private def box27031_0_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram388_run0 0 0 0 7 (116736965685092) true).map Grid.toRows)
private def box27031_0_gram388_right : Option (Grid 12) := box27031_0_gram388_rightRows.map Grid.ofRows
private theorem box27031_0_gram388_right_eq : splitChild? row27031Orientation.signs box27031_0_gram388_run0 0 0 0 7 (116736965685092) true = box27031_0_gram388_right := by decide +kernel

private def box27031_0_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram388_left.bind (run row27031Orientation.signs 14 0x40a8a483804384a0a47084708740a430a48380738471a37073407140))).map Grid.toRows)
private def box27031_0_gram389_run0 : Option (Grid 12) := box27031_0_gram389_run0Rows.map Grid.ofRows
private theorem box27031_0_gram389_run0_eq : (box27031_0_gram388_left.bind (run row27031Orientation.signs 14 0x40a8a483804384a0a47084708740a430a48380738471a37073407140)) = box27031_0_gram389_run0 := by decide +kernel

private theorem box27031_0_gram389_run : box27031_0_gram388_left.bind (run row27031Orientation.signs 14 0x40a8a483804384a0a47084708740a430a48380738471a37073407140) = box27031_0_gram389_run0 :=
  box27031_0_gram389_run0_eq

def box27031_0_gram389 : Tree 12 := .close 14 0x40a8a483804384a0a47084708740a430a48380738471a37073407140
private theorem box27031_0_gram389_checked : box27031_0_gram389.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram388_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram389_run (by decide +kernel)

private def box27031_0_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram388_right.bind (run row27031Orientation.signs 9 0x42102130804384713270734070a2a2707140))).map Grid.toRows)
private def box27031_0_gram390_run0 : Option (Grid 12) := box27031_0_gram390_run0Rows.map Grid.ofRows
private theorem box27031_0_gram390_run0_eq : (box27031_0_gram388_right.bind (run row27031Orientation.signs 9 0x42102130804384713270734070a2a2707140)) = box27031_0_gram390_run0 := by decide +kernel

private theorem box27031_0_gram390_run : box27031_0_gram388_right.bind (run row27031Orientation.signs 9 0x42102130804384713270734070a2a2707140) = box27031_0_gram390_run0 :=
  box27031_0_gram390_run0_eq

private def box27031_0_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram390_run0 0 0 0 10 (11318231354613) false).map Grid.toRows)
private def box27031_0_gram390_left : Option (Grid 12) := box27031_0_gram390_leftRows.map Grid.ofRows
private theorem box27031_0_gram390_left_eq : splitChild? row27031Orientation.signs box27031_0_gram390_run0 0 0 0 10 (11318231354613) false = box27031_0_gram390_left := by decide +kernel

private def box27031_0_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram390_run0 0 0 0 10 (11318231354613) true).map Grid.toRows)
private def box27031_0_gram390_right : Option (Grid 12) := box27031_0_gram390_rightRows.map Grid.ofRows
private theorem box27031_0_gram390_right_eq : splitChild? row27031Orientation.signs box27031_0_gram390_run0 0 0 0 10 (11318231354613) true = box27031_0_gram390_right := by decide +kernel

private def box27031_0_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram390_left.bind (run row27031Orientation.signs 17 0xa084804384a0a480a4708470a4307420a4838043847187a042a0a370a270a410a310))).map Grid.toRows)
private def box27031_0_gram391_run0 : Option (Grid 12) := box27031_0_gram391_run0Rows.map Grid.ofRows
private theorem box27031_0_gram391_run0_eq : (box27031_0_gram390_left.bind (run row27031Orientation.signs 17 0xa084804384a0a480a4708470a4307420a4838043847187a042a0a370a270a410a310)) = box27031_0_gram391_run0 := by decide +kernel

private theorem box27031_0_gram391_run : box27031_0_gram390_left.bind (run row27031Orientation.signs 17 0xa084804384a0a480a4708470a4307420a4838043847187a042a0a370a270a410a310) = box27031_0_gram391_run0 :=
  box27031_0_gram391_run0_eq

def box27031_0_gram391 : Tree 12 := .close 17 0xa084804384a0a480a4708470a4307420a4838043847187a042a0a370a270a410a310
private theorem box27031_0_gram391_checked : box27031_0_gram391.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram390_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram391_run (by decide +kernel)

private def box27031_0_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram390_right.bind (run row27031Orientation.signs 32 0x908498438043907270429341924184a091a0a480a180a470a940a1402140213074204297a9749074a483804370a2907284a0a470a370a27042703270734074209274807370a242a0a470a270a430a310))).map Grid.toRows)
private def box27031_0_gram392_run0 : Option (Grid 12) := box27031_0_gram392_run0Rows.map Grid.ofRows
private theorem box27031_0_gram392_run0_eq : (box27031_0_gram390_right.bind (run row27031Orientation.signs 32 0x908498438043907270429341924184a091a0a480a180a470a940a1402140213074204297a9749074a483804370a2907284a0a470a370a27042703270734074209274807370a242a0a470a270a430a310)) = box27031_0_gram392_run0 := by decide +kernel

private def box27031_0_gram392_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram392_run0.bind (run row27031Orientation.signs 8 0x908498438043907270429341924184a0))).map Grid.toRows)
private def box27031_0_gram392_run32 : Option (Grid 12) := box27031_0_gram392_run32Rows.map Grid.ofRows
private theorem box27031_0_gram392_run32_eq : (box27031_0_gram392_run0.bind (run row27031Orientation.signs 8 0x908498438043907270429341924184a0)) = box27031_0_gram392_run32 := by decide +kernel

private theorem box27031_0_gram392_run : box27031_0_gram390_right.bind (run row27031Orientation.signs 40 0x908498438043907270429341924184a091a0a480a180a470a940a1402140213074204297a9749074a483804370a2907284a0a470a370a27042703270734074209274807370a242a0a470a270a430a310) = box27031_0_gram392_run32 :=
  run_from_eq row27031Orientation.signs 32 8 0x908498438043907270429341924184a091a0a480a180a470a940a1402140213074204297a9749074a483804370a2907284a0a470a370a27042703270734074209274807370a242a0a470a270a430a310 box27031_0_gram392_run0_eq (box27031_0_gram392_run32_eq)

def box27031_0_gram392 : Tree 12 := .close 40 0x908498438043907270429341924184a091a0a480a180a470a940a1402140213074204297a9749074a483804370a2907284a0a470a370a27042703270734074209274807370a242a0a470a270a430a310
private theorem box27031_0_gram392_checked : box27031_0_gram392.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram390_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram392_run (by decide +kernel)

def box27031_0_gram390 : Tree 12 := .split 9 0x42102130804384713270734070a2a2707140 0 10 (11318231354613) box27031_0_gram391 box27031_0_gram392
private theorem box27031_0_gram390_checked : box27031_0_gram390.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram388_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram390_run box27031_0_gram390_left_eq box27031_0_gram390_right_eq box27031_0_gram391_checked box27031_0_gram392_checked

def box27031_0_gram388 : Tree 12 := .split 7 0x7341713073417130429773417140 0 7 (116736965685092) box27031_0_gram389 box27031_0_gram390
private theorem box27031_0_gram388_checked : box27031_0_gram388.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram384_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram388_run box27031_0_gram388_left_eq box27031_0_gram388_right_eq box27031_0_gram389_checked box27031_0_gram390_checked

def box27031_0_gram384 : Tree 12 := .split 5 0x7340712080a370a2a430 4 7 (-61246738316794) box27031_0_gram385 box27031_0_gram388
private theorem box27031_0_gram384_checked : box27031_0_gram384.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram383_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram384_run box27031_0_gram384_left_eq box27031_0_gram384_right_eq box27031_0_gram385_checked box27031_0_gram388_checked

private def box27031_0_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram383_right.bind (run row27031Orientation.signs 8 0x70a2a27070a2a270713070a273a0a230))).map Grid.toRows)
private def box27031_0_gram393_run0 : Option (Grid 12) := box27031_0_gram393_run0Rows.map Grid.ofRows
private theorem box27031_0_gram393_run0_eq : (box27031_0_gram383_right.bind (run row27031Orientation.signs 8 0x70a2a27070a2a270713070a273a0a230)) = box27031_0_gram393_run0 := by decide +kernel

private theorem box27031_0_gram393_run : box27031_0_gram383_right.bind (run row27031Orientation.signs 8 0x70a2a27070a2a270713070a273a0a230) = box27031_0_gram393_run0 :=
  box27031_0_gram393_run0_eq

private def box27031_0_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram393_run0 0 0 4 7 (-61246738316794) false).map Grid.toRows)
private def box27031_0_gram393_left : Option (Grid 12) := box27031_0_gram393_leftRows.map Grid.ofRows
private theorem box27031_0_gram393_left_eq : splitChild? row27031Orientation.signs box27031_0_gram393_run0 0 0 4 7 (-61246738316794) false = box27031_0_gram393_left := by decide +kernel

private def box27031_0_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram393_run0 0 0 4 7 (-61246738316794) true).map Grid.toRows)
private def box27031_0_gram393_right : Option (Grid 12) := box27031_0_gram393_rightRows.map Grid.ofRows
private theorem box27031_0_gram393_right_eq : splitChild? row27031Orientation.signs box27031_0_gram393_run0 0 0 4 7 (-61246738316794) true = box27031_0_gram393_right := by decide +kernel

private def box27031_0_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram393_left.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_0_gram394_run0 : Option (Grid 12) := box27031_0_gram394_run0Rows.map Grid.ofRows
private theorem box27031_0_gram394_run0_eq : (box27031_0_gram393_left.bind (run row27031Orientation.signs 1 0x4297)) = box27031_0_gram394_run0 := by decide +kernel

private theorem box27031_0_gram394_run : box27031_0_gram393_left.bind (run row27031Orientation.signs 1 0x4297) = box27031_0_gram394_run0 :=
  box27031_0_gram394_run0_eq

private def box27031_0_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram394_run0 0 0 0 7 (106855767224696) false).map Grid.toRows)
private def box27031_0_gram394_left : Option (Grid 12) := box27031_0_gram394_leftRows.map Grid.ofRows
private theorem box27031_0_gram394_left_eq : splitChild? row27031Orientation.signs box27031_0_gram394_run0 0 0 0 7 (106855767224696) false = box27031_0_gram394_left := by decide +kernel

private def box27031_0_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram394_run0 0 0 0 7 (106855767224696) true).map Grid.toRows)
private def box27031_0_gram394_right : Option (Grid 12) := box27031_0_gram394_rightRows.map Grid.ofRows
private theorem box27031_0_gram394_right_eq : splitChild? row27031Orientation.signs box27031_0_gram394_run0 0 0 0 7 (106855767224696) true = box27031_0_gram394_right := by decide +kernel

private def box27031_0_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram394_left.bind (run row27031Orientation.signs 9 0x742042979274427042314230213032707340))).map Grid.toRows)
private def box27031_0_gram395_run0 : Option (Grid 12) := box27031_0_gram395_run0Rows.map Grid.ofRows
private theorem box27031_0_gram395_run0_eq : (box27031_0_gram394_left.bind (run row27031Orientation.signs 9 0x742042979274427042314230213032707340)) = box27031_0_gram395_run0 := by decide +kernel

private theorem box27031_0_gram395_run : box27031_0_gram394_left.bind (run row27031Orientation.signs 9 0x742042979274427042314230213032707340) = box27031_0_gram395_run0 :=
  box27031_0_gram395_run0_eq

def box27031_0_gram395 : Tree 12 := .close 9 0x742042979274427042314230213032707340
private theorem box27031_0_gram395_checked : box27031_0_gram395.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram394_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram395_run (by decide +kernel)

private def box27031_0_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram394_right.bind (run row27031Orientation.signs 8 0x74204297927442a0a470a270a430a072))).map Grid.toRows)
private def box27031_0_gram396_run0 : Option (Grid 12) := box27031_0_gram396_run0Rows.map Grid.ofRows
private theorem box27031_0_gram396_run0_eq : (box27031_0_gram394_right.bind (run row27031Orientation.signs 8 0x74204297927442a0a470a270a430a072)) = box27031_0_gram396_run0 := by decide +kernel

private theorem box27031_0_gram396_run : box27031_0_gram394_right.bind (run row27031Orientation.signs 8 0x74204297927442a0a470a270a430a072) = box27031_0_gram396_run0 :=
  box27031_0_gram396_run0_eq

def box27031_0_gram396 : Tree 12 := .close 8 0x74204297927442a0a470a270a430a072
private theorem box27031_0_gram396_checked : box27031_0_gram396.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram394_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram396_run (by decide +kernel)

def box27031_0_gram394 : Tree 12 := .split 1 0x4297 0 7 (106855767224696) box27031_0_gram395 box27031_0_gram396
private theorem box27031_0_gram394_checked : box27031_0_gram394.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram393_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram394_run box27031_0_gram394_left_eq box27031_0_gram394_right_eq box27031_0_gram395_checked box27031_0_gram396_checked

private def box27031_0_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram393_right.bind (run row27031Orientation.signs 12 0x423121304210321021303210213032707340429773417140))).map Grid.toRows)
private def box27031_0_gram397_run0 : Option (Grid 12) := box27031_0_gram397_run0Rows.map Grid.ofRows
private theorem box27031_0_gram397_run0_eq : (box27031_0_gram393_right.bind (run row27031Orientation.signs 12 0x423121304210321021303210213032707340429773417140)) = box27031_0_gram397_run0 := by decide +kernel

private theorem box27031_0_gram397_run : box27031_0_gram393_right.bind (run row27031Orientation.signs 12 0x423121304210321021303210213032707340429773417140) = box27031_0_gram397_run0 :=
  box27031_0_gram397_run0_eq

private def box27031_0_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram397_run0 0 0 0 7 (106855767224696) false).map Grid.toRows)
private def box27031_0_gram397_left : Option (Grid 12) := box27031_0_gram397_leftRows.map Grid.ofRows
private theorem box27031_0_gram397_left_eq : splitChild? row27031Orientation.signs box27031_0_gram397_run0 0 0 0 7 (106855767224696) false = box27031_0_gram397_left := by decide +kernel

private def box27031_0_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram397_run0 0 0 0 7 (106855767224696) true).map Grid.toRows)
private def box27031_0_gram397_right : Option (Grid 12) := box27031_0_gram397_rightRows.map Grid.ofRows
private theorem box27031_0_gram397_right_eq : splitChild? row27031Orientation.signs box27031_0_gram397_run0 0 0 0 7 (106855767224696) true = box27031_0_gram397_right := by decide +kernel

private def box27031_0_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram397_left.bind (run row27031Orientation.signs 9 0x319491722140213092749174427032707140))).map Grid.toRows)
private def box27031_0_gram398_run0 : Option (Grid 12) := box27031_0_gram398_run0Rows.map Grid.ofRows
private theorem box27031_0_gram398_run0_eq : (box27031_0_gram397_left.bind (run row27031Orientation.signs 9 0x319491722140213092749174427032707140)) = box27031_0_gram398_run0 := by decide +kernel

private theorem box27031_0_gram398_run : box27031_0_gram397_left.bind (run row27031Orientation.signs 9 0x319491722140213092749174427032707140) = box27031_0_gram398_run0 :=
  box27031_0_gram398_run0_eq

def box27031_0_gram398 : Tree 12 := .close 9 0x319491722140213092749174427032707140
private theorem box27031_0_gram398_checked : box27031_0_gram398.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram397_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram398_run (by decide +kernel)

private def box27031_0_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram397_right.bind (run row27031Orientation.signs 8 0x31949172214021309274427032707340))).map Grid.toRows)
private def box27031_0_gram399_run0 : Option (Grid 12) := box27031_0_gram399_run0Rows.map Grid.ofRows
private theorem box27031_0_gram399_run0_eq : (box27031_0_gram397_right.bind (run row27031Orientation.signs 8 0x31949172214021309274427032707340)) = box27031_0_gram399_run0 := by decide +kernel

private theorem box27031_0_gram399_run : box27031_0_gram397_right.bind (run row27031Orientation.signs 8 0x31949172214021309274427032707340) = box27031_0_gram399_run0 :=
  box27031_0_gram399_run0_eq

def box27031_0_gram399 : Tree 12 := .close 8 0x31949172214021309274427032707340
private theorem box27031_0_gram399_checked : box27031_0_gram399.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram397_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram399_run (by decide +kernel)

def box27031_0_gram397 : Tree 12 := .split 12 0x423121304210321021303210213032707340429773417140 0 7 (106855767224696) box27031_0_gram398 box27031_0_gram399
private theorem box27031_0_gram397_checked : box27031_0_gram397.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram393_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram397_run box27031_0_gram397_left_eq box27031_0_gram397_right_eq box27031_0_gram398_checked box27031_0_gram399_checked

def box27031_0_gram393 : Tree 12 := .split 8 0x70a2a27070a2a270713070a273a0a230 4 7 (-61246738316794) box27031_0_gram394 box27031_0_gram397
private theorem box27031_0_gram393_checked : box27031_0_gram393.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram383_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram393_run box27031_0_gram393_left_eq box27031_0_gram393_right_eq box27031_0_gram394_checked box27031_0_gram397_checked

def box27031_0_gram383 : Tree 12 := .split 0 0x0 0 10 (35259959176842) box27031_0_gram384 box27031_0_gram393
private theorem box27031_0_gram383_checked : box27031_0_gram383.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram373_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram383_run box27031_0_gram383_left_eq box27031_0_gram383_right_eq box27031_0_gram384_checked box27031_0_gram393_checked

def box27031_0_gram373 : Tree 12 := .split 0 0x0 0 7 (82861191784946) box27031_0_gram374 box27031_0_gram383
private theorem box27031_0_gram373_checked : box27031_0_gram373.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram321_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram373_run box27031_0_gram373_left_eq box27031_0_gram373_right_eq box27031_0_gram374_checked box27031_0_gram383_checked

def box27031_0_gram321 : Tree 12 := .split 0 0x0 4 7 (-108883598559678) box27031_0_gram322 box27031_0_gram373
private theorem box27031_0_gram321_checked : box27031_0_gram321.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram320_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram321_run box27031_0_gram321_left_eq box27031_0_gram321_right_eq box27031_0_gram322_checked box27031_0_gram373_checked

private theorem box27031_0_gram400_run : box27031_0_gram320_right.bind (run row27031Orientation.signs 0 0x0) = box27031_0_gram320_right :=
  run_from_zero row27031Orientation.signs 0 box27031_0_gram320_right

private def box27031_0_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram320_right 0 0 4 7 (-108883598559678) false).map Grid.toRows)
private def box27031_0_gram400_left : Option (Grid 12) := box27031_0_gram400_leftRows.map Grid.ofRows
private theorem box27031_0_gram400_left_eq : splitChild? row27031Orientation.signs box27031_0_gram320_right 0 0 4 7 (-108883598559678) false = box27031_0_gram400_left := by decide +kernel

private def box27031_0_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram320_right 0 0 4 7 (-108883598559678) true).map Grid.toRows)
private def box27031_0_gram400_right : Option (Grid 12) := box27031_0_gram400_rightRows.map Grid.ofRows
private theorem box27031_0_gram400_right_eq : splitChild? row27031Orientation.signs box27031_0_gram320_right 0 0 4 7 (-108883598559678) true = box27031_0_gram400_right := by decide +kernel

private def box27031_0_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram400_left.bind (run row27031Orientation.signs 22 0xa051504154a0a04354a1a45154a0a140a430a451a0515041a14054a1a451a140a120213032a0a430a043a497))).map Grid.toRows)
private def box27031_0_gram401_run0 : Option (Grid 12) := box27031_0_gram401_run0Rows.map Grid.ofRows
private theorem box27031_0_gram401_run0_eq : (box27031_0_gram400_left.bind (run row27031Orientation.signs 22 0xa051504154a0a04354a1a45154a0a140a430a451a0515041a14054a1a451a140a120213032a0a430a043a497)) = box27031_0_gram401_run0 := by decide +kernel

private theorem box27031_0_gram401_run : box27031_0_gram400_left.bind (run row27031Orientation.signs 22 0xa051504154a0a04354a1a45154a0a140a430a451a0515041a14054a1a451a140a120213032a0a430a043a497) = box27031_0_gram401_run0 :=
  box27031_0_gram401_run0_eq

def box27031_0_gram401 : Tree 12 := .close 22 0xa051504154a0a04354a1a45154a0a140a430a451a0515041a14054a1a451a140a120213032a0a430a043a497
private theorem box27031_0_gram401_checked : box27031_0_gram401.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram400_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram401_run (by decide +kernel)

private theorem box27031_0_gram402_run : box27031_0_gram400_right.bind (run row27031Orientation.signs 0 0x0) = box27031_0_gram400_right :=
  run_from_zero row27031Orientation.signs 0 box27031_0_gram400_right

private def box27031_0_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram400_right 0 0 0 10 (131026870465758) false).map Grid.toRows)
private def box27031_0_gram402_left : Option (Grid 12) := box27031_0_gram402_leftRows.map Grid.ofRows
private theorem box27031_0_gram402_left_eq : splitChild? row27031Orientation.signs box27031_0_gram400_right 0 0 0 10 (131026870465758) false = box27031_0_gram402_left := by decide +kernel

private def box27031_0_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram400_right 0 0 0 10 (131026870465758) true).map Grid.toRows)
private def box27031_0_gram402_right : Option (Grid 12) := box27031_0_gram402_rightRows.map Grid.ofRows
private theorem box27031_0_gram402_right_eq : splitChild? row27031Orientation.signs box27031_0_gram400_right 0 0 0 10 (131026870465758) true = box27031_0_gram402_right := by decide +kernel

private def box27031_0_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram402_left.bind (run row27031Orientation.signs 9 0xa051504154a054a1a451a120213032a0a430))).map Grid.toRows)
private def box27031_0_gram403_run0 : Option (Grid 12) := box27031_0_gram403_run0Rows.map Grid.ofRows
private theorem box27031_0_gram403_run0_eq : (box27031_0_gram402_left.bind (run row27031Orientation.signs 9 0xa051504154a054a1a451a120213032a0a430)) = box27031_0_gram403_run0 := by decide +kernel

private theorem box27031_0_gram403_run : box27031_0_gram402_left.bind (run row27031Orientation.signs 9 0xa051504154a054a1a451a120213032a0a430) = box27031_0_gram403_run0 :=
  box27031_0_gram403_run0_eq

def box27031_0_gram403 : Tree 12 := .close 9 0xa051504154a054a1a451a120213032a0a430
private theorem box27031_0_gram403_checked : box27031_0_gram403.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram402_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram403_run (by decide +kernel)

private def box27031_0_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram402_right.bind (run row27031Orientation.signs 8 0xa15454a3a45354a1a451a430a320a120))).map Grid.toRows)
private def box27031_0_gram404_run0 : Option (Grid 12) := box27031_0_gram404_run0Rows.map Grid.ofRows
private theorem box27031_0_gram404_run0_eq : (box27031_0_gram402_right.bind (run row27031Orientation.signs 8 0xa15454a3a45354a1a451a430a320a120)) = box27031_0_gram404_run0 := by decide +kernel

private theorem box27031_0_gram404_run : box27031_0_gram402_right.bind (run row27031Orientation.signs 8 0xa15454a3a45354a1a451a430a320a120) = box27031_0_gram404_run0 :=
  box27031_0_gram404_run0_eq

def box27031_0_gram404 : Tree 12 := .close 8 0xa15454a3a45354a1a451a430a320a120
private theorem box27031_0_gram404_checked : box27031_0_gram404.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram402_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram404_run (by decide +kernel)

def box27031_0_gram402 : Tree 12 := .split 0 0x0 0 10 (131026870465758) box27031_0_gram403 box27031_0_gram404
private theorem box27031_0_gram402_checked : box27031_0_gram402.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram400_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram402_run box27031_0_gram402_left_eq box27031_0_gram402_right_eq box27031_0_gram403_checked box27031_0_gram404_checked

def box27031_0_gram400 : Tree 12 := .split 0 0x0 4 7 (-108883598559678) box27031_0_gram401 box27031_0_gram402
private theorem box27031_0_gram400_checked : box27031_0_gram400.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram320_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram400_run box27031_0_gram400_left_eq box27031_0_gram400_right_eq box27031_0_gram401_checked box27031_0_gram402_checked

def box27031_0_gram320 : Tree 12 := .split 0 0x0 0 10 (83143414821300) box27031_0_gram321 box27031_0_gram400
theorem box27031_0_gram320_checked : box27031_0_gram320.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram320_run box27031_0_gram320_left_eq box27031_0_gram320_right_eq box27031_0_gram321_checked box27031_0_gram400_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
