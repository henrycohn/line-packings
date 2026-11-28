module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box22.Bounds

/-! # Gram checks for row 19941 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_22_gram323_run : box19941_22_gram193_right.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram193_right :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram193_right

private def box19941_22_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram193_right 0 0 1 11 (71131076820883) false).map Grid.toRows)
private def box19941_22_gram323_left : Option (Grid 12) := box19941_22_gram323_leftRows.map Grid.ofRows
private theorem box19941_22_gram323_left_eq : splitChild? row19941Orientation.signs box19941_22_gram193_right 0 0 1 11 (71131076820883) false = box19941_22_gram323_left := by decide +kernel

private def box19941_22_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram193_right 0 0 1 11 (71131076820883) true).map Grid.toRows)
private def box19941_22_gram323_right : Option (Grid 12) := box19941_22_gram323_rightRows.map Grid.ofRows
private theorem box19941_22_gram323_right_eq : splitChild? row19941Orientation.signs box19941_22_gram193_right 0 0 1 11 (71131076820883) true = box19941_22_gram323_right := by decide +kernel

private theorem box19941_22_gram324_run : box19941_22_gram323_left.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram323_left :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram323_left

private def box19941_22_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram323_left 0 0 3 11 (-71131076820884) false).map Grid.toRows)
private def box19941_22_gram324_left : Option (Grid 12) := box19941_22_gram324_leftRows.map Grid.ofRows
private theorem box19941_22_gram324_left_eq : splitChild? row19941Orientation.signs box19941_22_gram323_left 0 0 3 11 (-71131076820884) false = box19941_22_gram324_left := by decide +kernel

private def box19941_22_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram323_left 0 0 3 11 (-71131076820884) true).map Grid.toRows)
private def box19941_22_gram324_right : Option (Grid 12) := box19941_22_gram324_rightRows.map Grid.ofRows
private theorem box19941_22_gram324_right_eq : splitChild? row19941Orientation.signs box19941_22_gram323_left 0 0 3 11 (-71131076820884) true = box19941_22_gram324_right := by decide +kernel

private theorem box19941_22_gram325_run : box19941_22_gram324_left.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram324_left :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram324_left

private def box19941_22_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram324_left 0 0 4 11 (162401289652454) false).map Grid.toRows)
private def box19941_22_gram325_left : Option (Grid 12) := box19941_22_gram325_leftRows.map Grid.ofRows
private theorem box19941_22_gram325_left_eq : splitChild? row19941Orientation.signs box19941_22_gram324_left 0 0 4 11 (162401289652454) false = box19941_22_gram325_left := by decide +kernel

private def box19941_22_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram324_left 0 0 4 11 (162401289652454) true).map Grid.toRows)
private def box19941_22_gram325_right : Option (Grid 12) := box19941_22_gram325_rightRows.map Grid.ofRows
private theorem box19941_22_gram325_right_eq : splitChild? row19941Orientation.signs box19941_22_gram324_left 0 0 4 11 (162401289652454) true = box19941_22_gram325_right := by decide +kernel

private theorem box19941_22_gram326_run : box19941_22_gram325_left.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram325_left :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram325_left

private def box19941_22_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram325_left 0 0 1 11 (48313523612990) false).map Grid.toRows)
private def box19941_22_gram326_left : Option (Grid 12) := box19941_22_gram326_leftRows.map Grid.ofRows
private theorem box19941_22_gram326_left_eq : splitChild? row19941Orientation.signs box19941_22_gram325_left 0 0 1 11 (48313523612990) false = box19941_22_gram326_left := by decide +kernel

private def box19941_22_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram325_left 0 0 1 11 (48313523612990) true).map Grid.toRows)
private def box19941_22_gram326_right : Option (Grid 12) := box19941_22_gram326_rightRows.map Grid.ofRows
private theorem box19941_22_gram326_right_eq : splitChild? row19941Orientation.signs box19941_22_gram325_left 0 0 1 11 (48313523612990) true = box19941_22_gram326_right := by decide +kernel

private def box19941_22_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram326_left.bind (run row19941Orientation.signs 11 0x4310b2105041432143b040b1b03142b554b1b051b231))).map Grid.toRows)
private def box19941_22_gram327_run0 : Option (Grid 12) := box19941_22_gram327_run0Rows.map Grid.ofRows
private theorem box19941_22_gram327_run0_eq : (box19941_22_gram326_left.bind (run row19941Orientation.signs 11 0x4310b2105041432143b040b1b03142b554b1b051b231)) = box19941_22_gram327_run0 := by decide +kernel

private theorem box19941_22_gram327_run : box19941_22_gram326_left.bind (run row19941Orientation.signs 11 0x4310b2105041432143b040b1b03142b554b1b051b231) = box19941_22_gram327_run0 :=
  box19941_22_gram327_run0_eq

private def box19941_22_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram327_run0 0 0 4 11 (139583736444561) false).map Grid.toRows)
private def box19941_22_gram327_left : Option (Grid 12) := box19941_22_gram327_leftRows.map Grid.ofRows
private theorem box19941_22_gram327_left_eq : splitChild? row19941Orientation.signs box19941_22_gram327_run0 0 0 4 11 (139583736444561) false = box19941_22_gram327_left := by decide +kernel

private def box19941_22_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram327_run0 0 0 4 11 (139583736444561) true).map Grid.toRows)
private def box19941_22_gram327_right : Option (Grid 12) := box19941_22_gram327_rightRows.map Grid.ofRows
private theorem box19941_22_gram327_right_eq : splitChild? row19941Orientation.signs box19941_22_gram327_run0 0 0 4 11 (139583736444561) true = box19941_22_gram327_right := by decide +kernel

private def box19941_22_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram327_left.bind (run row19941Orientation.signs 2 0x63206052))).map Grid.toRows)
private def box19941_22_gram328_run0 : Option (Grid 12) := box19941_22_gram328_run0Rows.map Grid.ofRows
private theorem box19941_22_gram328_run0_eq : (box19941_22_gram327_left.bind (run row19941Orientation.signs 2 0x63206052)) = box19941_22_gram328_run0 := by decide +kernel

private theorem box19941_22_gram328_run : box19941_22_gram327_left.bind (run row19941Orientation.signs 2 0x63206052) = box19941_22_gram328_run0 :=
  box19941_22_gram328_run0_eq

private def box19941_22_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram328_run0 0 0 3 11 (-97591451167835) false).map Grid.toRows)
private def box19941_22_gram328_left : Option (Grid 12) := box19941_22_gram328_leftRows.map Grid.ofRows
private theorem box19941_22_gram328_left_eq : splitChild? row19941Orientation.signs box19941_22_gram328_run0 0 0 3 11 (-97591451167835) false = box19941_22_gram328_left := by decide +kernel

private def box19941_22_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram328_run0 0 0 3 11 (-97591451167835) true).map Grid.toRows)
private def box19941_22_gram328_right : Option (Grid 12) := box19941_22_gram328_rightRows.map Grid.ofRows
private theorem box19941_22_gram328_right_eq : splitChild? row19941Orientation.signs box19941_22_gram328_run0 0 0 3 11 (-97591451167835) true = box19941_22_gram328_right := by decide +kernel

private def box19941_22_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram328_left.bind (run row19941Orientation.signs 7 0x43b553626532324042b554b343b1))).map Grid.toRows)
private def box19941_22_gram329_run0 : Option (Grid 12) := box19941_22_gram329_run0Rows.map Grid.ofRows
private theorem box19941_22_gram329_run0_eq : (box19941_22_gram328_left.bind (run row19941Orientation.signs 7 0x43b553626532324042b554b343b1)) = box19941_22_gram329_run0 := by decide +kernel

private theorem box19941_22_gram329_run : box19941_22_gram328_left.bind (run row19941Orientation.signs 7 0x43b553626532324042b554b343b1) = box19941_22_gram329_run0 :=
  box19941_22_gram329_run0_eq

def box19941_22_gram329 : Tree 12 := .close 7 0x43b553626532324042b554b343b1
private theorem box19941_22_gram329_checked : box19941_22_gram329.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram328_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram329_run (by decide +kernel)

private def box19941_22_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram328_right.bind (run row19941Orientation.signs 1 0xb453))).map Grid.toRows)
private def box19941_22_gram330_run0 : Option (Grid 12) := box19941_22_gram330_run0Rows.map Grid.ofRows
private theorem box19941_22_gram330_run0_eq : (box19941_22_gram328_right.bind (run row19941Orientation.signs 1 0xb453)) = box19941_22_gram330_run0 := by decide +kernel

private theorem box19941_22_gram330_run : box19941_22_gram328_right.bind (run row19941Orientation.signs 1 0xb453) = box19941_22_gram330_run0 :=
  box19941_22_gram330_run0_eq

def box19941_22_gram330 : Tree 12 := .close 1 0xb453
private theorem box19941_22_gram330_checked : box19941_22_gram330.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram328_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram330_run (by decide +kernel)

def box19941_22_gram328 : Tree 12 := .split 2 0x63206052 3 11 (-97591451167835) box19941_22_gram329 box19941_22_gram330
private theorem box19941_22_gram328_checked : box19941_22_gram328.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram327_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram328_run box19941_22_gram328_left_eq box19941_22_gram328_right_eq box19941_22_gram329_checked box19941_22_gram330_checked

private def box19941_22_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram327_right.bind (run row19941Orientation.signs 9 0xb453536265323240431043b542b554b140b1))).map Grid.toRows)
private def box19941_22_gram331_run0 : Option (Grid 12) := box19941_22_gram331_run0Rows.map Grid.ofRows
private theorem box19941_22_gram331_run0_eq : (box19941_22_gram327_right.bind (run row19941Orientation.signs 9 0xb453536265323240431043b542b554b140b1)) = box19941_22_gram331_run0 := by decide +kernel

private theorem box19941_22_gram331_run : box19941_22_gram327_right.bind (run row19941Orientation.signs 9 0xb453536265323240431043b542b554b140b1) = box19941_22_gram331_run0 :=
  box19941_22_gram331_run0_eq

def box19941_22_gram331 : Tree 12 := .close 9 0xb453536265323240431043b542b554b140b1
private theorem box19941_22_gram331_checked : box19941_22_gram331.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram327_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram331_run (by decide +kernel)

def box19941_22_gram327 : Tree 12 := .split 11 0x4310b2105041432143b040b1b03142b554b1b051b231 4 11 (139583736444561) box19941_22_gram328 box19941_22_gram331
private theorem box19941_22_gram327_checked : box19941_22_gram327.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram326_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram327_run box19941_22_gram327_left_eq box19941_22_gram327_right_eq box19941_22_gram328_checked box19941_22_gram331_checked

private def box19941_22_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram326_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_22_gram332_run0 : Option (Grid 12) := box19941_22_gram332_run0Rows.map Grid.ofRows
private theorem box19941_22_gram332_run0_eq : (box19941_22_gram326_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_22_gram332_run0 := by decide +kernel

private theorem box19941_22_gram332_run : box19941_22_gram326_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_22_gram332_run0 :=
  box19941_22_gram332_run0_eq

private def box19941_22_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram332_run0 0 0 3 11 (-93948630028777) false).map Grid.toRows)
private def box19941_22_gram332_left : Option (Grid 12) := box19941_22_gram332_leftRows.map Grid.ofRows
private theorem box19941_22_gram332_left_eq : splitChild? row19941Orientation.signs box19941_22_gram332_run0 0 0 3 11 (-93948630028777) false = box19941_22_gram332_left := by decide +kernel

private def box19941_22_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram332_run0 0 0 3 11 (-93948630028777) true).map Grid.toRows)
private def box19941_22_gram332_right : Option (Grid 12) := box19941_22_gram332_rightRows.map Grid.ofRows
private theorem box19941_22_gram332_right_eq : splitChild? row19941Orientation.signs box19941_22_gram332_run0 0 0 3 11 (-93948630028777) true = box19941_22_gram332_right := by decide +kernel

private def box19941_22_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram332_left.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
private def box19941_22_gram333_run0 : Option (Grid 12) := box19941_22_gram333_run0Rows.map Grid.ofRows
private theorem box19941_22_gram333_run0_eq : (box19941_22_gram332_left.bind (run row19941Orientation.signs 1 0xb731)) = box19941_22_gram333_run0 := by decide +kernel

private theorem box19941_22_gram333_run : box19941_22_gram332_left.bind (run row19941Orientation.signs 1 0xb731) = box19941_22_gram333_run0 :=
  box19941_22_gram333_run0_eq

private def box19941_22_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram333_run0 0 0 4 11 (139583736444561) false).map Grid.toRows)
private def box19941_22_gram333_left : Option (Grid 12) := box19941_22_gram333_leftRows.map Grid.ofRows
private theorem box19941_22_gram333_left_eq : splitChild? row19941Orientation.signs box19941_22_gram333_run0 0 0 4 11 (139583736444561) false = box19941_22_gram333_left := by decide +kernel

private def box19941_22_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram333_run0 0 0 4 11 (139583736444561) true).map Grid.toRows)
private def box19941_22_gram333_right : Option (Grid 12) := box19941_22_gram333_rightRows.map Grid.ofRows
private theorem box19941_22_gram333_right_eq : splitChild? row19941Orientation.signs box19941_22_gram333_run0 0 0 4 11 (139583736444561) true = box19941_22_gram333_right := by decide +kernel

private def box19941_22_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram333_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_22_gram334_run0 : Option (Grid 12) := box19941_22_gram334_run0Rows.map Grid.ofRows
private theorem box19941_22_gram334_run0_eq : (box19941_22_gram333_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_22_gram334_run0 := by decide +kernel

private theorem box19941_22_gram334_run : box19941_22_gram333_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_22_gram334_run0 :=
  box19941_22_gram334_run0_eq

private def box19941_22_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram334_run0 0 0 1 11 (59722300216936) false).map Grid.toRows)
private def box19941_22_gram334_left : Option (Grid 12) := box19941_22_gram334_leftRows.map Grid.ofRows
private theorem box19941_22_gram334_left_eq : splitChild? row19941Orientation.signs box19941_22_gram334_run0 0 0 1 11 (59722300216936) false = box19941_22_gram334_left := by decide +kernel

private def box19941_22_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram334_run0 0 0 1 11 (59722300216936) true).map Grid.toRows)
private def box19941_22_gram334_right : Option (Grid 12) := box19941_22_gram334_rightRows.map Grid.ofRows
private theorem box19941_22_gram334_right_eq : splitChild? row19941Orientation.signs box19941_22_gram334_run0 0 0 1 11 (59722300216936) true = box19941_22_gram334_right := by decide +kernel

private def box19941_22_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram334_left.bind (run row19941Orientation.signs 5 0xb07370b1b7a1b051b731))).map Grid.toRows)
private def box19941_22_gram335_run0 : Option (Grid 12) := box19941_22_gram335_run0Rows.map Grid.ofRows
private theorem box19941_22_gram335_run0_eq : (box19941_22_gram334_left.bind (run row19941Orientation.signs 5 0xb07370b1b7a1b051b731)) = box19941_22_gram335_run0 := by decide +kernel

private theorem box19941_22_gram335_run : box19941_22_gram334_left.bind (run row19941Orientation.signs 5 0xb07370b1b7a1b051b731) = box19941_22_gram335_run0 :=
  box19941_22_gram335_run0_eq

def box19941_22_gram335 : Tree 12 := .close 5 0xb07370b1b7a1b051b731
private theorem box19941_22_gram335_checked : box19941_22_gram335.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram334_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram335_run (by decide +kernel)

private def box19941_22_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram334_right.bind (run row19941Orientation.signs 5 0xb7a1b74174ba71bab731))).map Grid.toRows)
private def box19941_22_gram336_run0 : Option (Grid 12) := box19941_22_gram336_run0Rows.map Grid.ofRows
private theorem box19941_22_gram336_run0_eq : (box19941_22_gram334_right.bind (run row19941Orientation.signs 5 0xb7a1b74174ba71bab731)) = box19941_22_gram336_run0 := by decide +kernel

private theorem box19941_22_gram336_run : box19941_22_gram334_right.bind (run row19941Orientation.signs 5 0xb7a1b74174ba71bab731) = box19941_22_gram336_run0 :=
  box19941_22_gram336_run0_eq

def box19941_22_gram336 : Tree 12 := .close 5 0xb7a1b74174ba71bab731
private theorem box19941_22_gram336_checked : box19941_22_gram336.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram334_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram336_run (by decide +kernel)

def box19941_22_gram334 : Tree 12 := .split 1 0xa1b4 1 11 (59722300216936) box19941_22_gram335 box19941_22_gram336
private theorem box19941_22_gram334_checked : box19941_22_gram334.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram333_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram334_run box19941_22_gram334_left_eq box19941_22_gram334_right_eq box19941_22_gram335_checked box19941_22_gram336_checked

private def box19941_22_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram333_right.bind (run row19941Orientation.signs 9 0x807487b370b3b07370b1b7a174baa1b484b0))).map Grid.toRows)
private def box19941_22_gram337_run0 : Option (Grid 12) := box19941_22_gram337_run0Rows.map Grid.ofRows
private theorem box19941_22_gram337_run0_eq : (box19941_22_gram333_right.bind (run row19941Orientation.signs 9 0x807487b370b3b07370b1b7a174baa1b484b0)) = box19941_22_gram337_run0 := by decide +kernel

private theorem box19941_22_gram337_run : box19941_22_gram333_right.bind (run row19941Orientation.signs 9 0x807487b370b3b07370b1b7a174baa1b484b0) = box19941_22_gram337_run0 :=
  box19941_22_gram337_run0_eq

def box19941_22_gram337 : Tree 12 := .close 9 0x807487b370b3b07370b1b7a174baa1b484b0
private theorem box19941_22_gram337_checked : box19941_22_gram337.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram333_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram337_run (by decide +kernel)

def box19941_22_gram333 : Tree 12 := .split 1 0xb731 4 11 (139583736444561) box19941_22_gram334 box19941_22_gram337
private theorem box19941_22_gram333_checked : box19941_22_gram333.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram332_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram333_run box19941_22_gram333_left_eq box19941_22_gram333_right_eq box19941_22_gram334_checked box19941_22_gram337_checked

private def box19941_22_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram332_right.bind (run row19941Orientation.signs 3 0x20b1b231b031))).map Grid.toRows)
private def box19941_22_gram338_run0 : Option (Grid 12) := box19941_22_gram338_run0Rows.map Grid.ofRows
private theorem box19941_22_gram338_run0_eq : (box19941_22_gram332_right.bind (run row19941Orientation.signs 3 0x20b1b231b031)) = box19941_22_gram338_run0 := by decide +kernel

private theorem box19941_22_gram338_run : box19941_22_gram332_right.bind (run row19941Orientation.signs 3 0x20b1b231b031) = box19941_22_gram338_run0 :=
  box19941_22_gram338_run0_eq

def box19941_22_gram338 : Tree 12 := .close 3 0x20b1b231b031
private theorem box19941_22_gram338_checked : box19941_22_gram338.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram332_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram338_run (by decide +kernel)

def box19941_22_gram332 : Tree 12 := .split 1 0xb051 3 11 (-93948630028777) box19941_22_gram333 box19941_22_gram338
private theorem box19941_22_gram332_checked : box19941_22_gram332.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram326_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram332_run box19941_22_gram332_left_eq box19941_22_gram332_right_eq box19941_22_gram333_checked box19941_22_gram338_checked

def box19941_22_gram326 : Tree 12 := .split 0 0x0 1 11 (48313523612990) box19941_22_gram327 box19941_22_gram332
private theorem box19941_22_gram326_checked : box19941_22_gram326.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram325_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram326_run box19941_22_gram326_left_eq box19941_22_gram326_right_eq box19941_22_gram327_checked box19941_22_gram332_checked

private def box19941_22_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram325_right.bind (run row19941Orientation.signs 1 0xb1a4))).map Grid.toRows)
private def box19941_22_gram339_run0 : Option (Grid 12) := box19941_22_gram339_run0Rows.map Grid.ofRows
private theorem box19941_22_gram339_run0_eq : (box19941_22_gram325_right.bind (run row19941Orientation.signs 1 0xb1a4)) = box19941_22_gram339_run0 := by decide +kernel

private theorem box19941_22_gram339_run : box19941_22_gram325_right.bind (run row19941Orientation.signs 1 0xb1a4) = box19941_22_gram339_run0 :=
  box19941_22_gram339_run0_eq

private def box19941_22_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram339_run0 0 0 4 11 (185218842860347) false).map Grid.toRows)
private def box19941_22_gram339_left : Option (Grid 12) := box19941_22_gram339_leftRows.map Grid.ofRows
private theorem box19941_22_gram339_left_eq : splitChild? row19941Orientation.signs box19941_22_gram339_run0 0 0 4 11 (185218842860347) false = box19941_22_gram339_left := by decide +kernel

private def box19941_22_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram339_run0 0 0 4 11 (185218842860347) true).map Grid.toRows)
private def box19941_22_gram339_right : Option (Grid 12) := box19941_22_gram339_rightRows.map Grid.ofRows
private theorem box19941_22_gram339_right_eq : splitChild? row19941Orientation.signs box19941_22_gram339_run0 0 0 4 11 (185218842860347) true = box19941_22_gram339_right := by decide +kernel

private theorem box19941_22_gram340_run : box19941_22_gram339_left.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram339_left :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram339_left

private def box19941_22_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram339_left 0 0 3 11 (-93948630028777) false).map Grid.toRows)
private def box19941_22_gram340_left : Option (Grid 12) := box19941_22_gram340_leftRows.map Grid.ofRows
private theorem box19941_22_gram340_left_eq : splitChild? row19941Orientation.signs box19941_22_gram339_left 0 0 3 11 (-93948630028777) false = box19941_22_gram340_left := by decide +kernel

private def box19941_22_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram339_left 0 0 3 11 (-93948630028777) true).map Grid.toRows)
private def box19941_22_gram340_right : Option (Grid 12) := box19941_22_gram340_rightRows.map Grid.ofRows
private theorem box19941_22_gram340_right_eq : splitChild? row19941Orientation.signs box19941_22_gram339_left 0 0 3 11 (-93948630028777) true = box19941_22_gram340_right := by decide +kernel

private theorem box19941_22_gram341_run : box19941_22_gram340_left.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram340_left :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram340_left

private def box19941_22_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram340_left 0 0 1 11 (51282247413806) false).map Grid.toRows)
private def box19941_22_gram341_left : Option (Grid 12) := box19941_22_gram341_leftRows.map Grid.ofRows
private theorem box19941_22_gram341_left_eq : splitChild? row19941Orientation.signs box19941_22_gram340_left 0 0 1 11 (51282247413806) false = box19941_22_gram341_left := by decide +kernel

private def box19941_22_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram340_left 0 0 1 11 (51282247413806) true).map Grid.toRows)
private def box19941_22_gram341_right : Option (Grid 12) := box19941_22_gram341_rightRows.map Grid.ofRows
private theorem box19941_22_gram341_right_eq : splitChild? row19941Orientation.signs box19941_22_gram340_left 0 0 1 11 (51282247413806) true = box19941_22_gram341_right := by decide +kernel

private def box19941_22_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram341_left.bind (run row19941Orientation.signs 3 0x10b3b041b031))).map Grid.toRows)
private def box19941_22_gram342_run0 : Option (Grid 12) := box19941_22_gram342_run0Rows.map Grid.ofRows
private theorem box19941_22_gram342_run0_eq : (box19941_22_gram341_left.bind (run row19941Orientation.signs 3 0x10b3b041b031)) = box19941_22_gram342_run0 := by decide +kernel

private theorem box19941_22_gram342_run : box19941_22_gram341_left.bind (run row19941Orientation.signs 3 0x10b3b041b031) = box19941_22_gram342_run0 :=
  box19941_22_gram342_run0_eq

def box19941_22_gram342 : Tree 12 := .close 3 0x10b3b041b031
private theorem box19941_22_gram342_checked : box19941_22_gram342.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram341_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram342_run (by decide +kernel)

private def box19941_22_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram341_right.bind (run row19941Orientation.signs 9 0x807487b370b3b7a174ba84b9a1b4b051b731))).map Grid.toRows)
private def box19941_22_gram343_run0 : Option (Grid 12) := box19941_22_gram343_run0Rows.map Grid.ofRows
private theorem box19941_22_gram343_run0_eq : (box19941_22_gram341_right.bind (run row19941Orientation.signs 9 0x807487b370b3b7a174ba84b9a1b4b051b731)) = box19941_22_gram343_run0 := by decide +kernel

private theorem box19941_22_gram343_run : box19941_22_gram341_right.bind (run row19941Orientation.signs 9 0x807487b370b3b7a174ba84b9a1b4b051b731) = box19941_22_gram343_run0 :=
  box19941_22_gram343_run0_eq

def box19941_22_gram343 : Tree 12 := .close 9 0x807487b370b3b7a174ba84b9a1b4b051b731
private theorem box19941_22_gram343_checked : box19941_22_gram343.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram341_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram343_run (by decide +kernel)

def box19941_22_gram341 : Tree 12 := .split 0 0x0 1 11 (51282247413806) box19941_22_gram342 box19941_22_gram343
private theorem box19941_22_gram341_checked : box19941_22_gram341.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram340_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram341_run box19941_22_gram341_left_eq box19941_22_gram341_right_eq box19941_22_gram342_checked box19941_22_gram343_checked

private def box19941_22_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram340_right.bind (run row19941Orientation.signs 3 0x312032b5b231))).map Grid.toRows)
private def box19941_22_gram344_run0 : Option (Grid 12) := box19941_22_gram344_run0Rows.map Grid.ofRows
private theorem box19941_22_gram344_run0_eq : (box19941_22_gram340_right.bind (run row19941Orientation.signs 3 0x312032b5b231)) = box19941_22_gram344_run0 := by decide +kernel

private theorem box19941_22_gram344_run : box19941_22_gram340_right.bind (run row19941Orientation.signs 3 0x312032b5b231) = box19941_22_gram344_run0 :=
  box19941_22_gram344_run0_eq

def box19941_22_gram344 : Tree 12 := .close 3 0x312032b5b231
private theorem box19941_22_gram344_checked : box19941_22_gram344.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram340_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram344_run (by decide +kernel)

def box19941_22_gram340 : Tree 12 := .split 0 0x0 3 11 (-93948630028777) box19941_22_gram341 box19941_22_gram344
private theorem box19941_22_gram340_checked : box19941_22_gram340.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram339_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram340_run box19941_22_gram340_left_eq box19941_22_gram340_right_eq box19941_22_gram341_checked box19941_22_gram344_checked

private def box19941_22_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram339_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_22_gram345_run0 : Option (Grid 12) := box19941_22_gram345_run0Rows.map Grid.ofRows
private theorem box19941_22_gram345_run0_eq : (box19941_22_gram339_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_22_gram345_run0 := by decide +kernel

private theorem box19941_22_gram345_run : box19941_22_gram339_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_22_gram345_run0 :=
  box19941_22_gram345_run0_eq

def box19941_22_gram345 : Tree 12 := .close 1 0xb084
private theorem box19941_22_gram345_checked : box19941_22_gram345.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram339_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram345_run (by decide +kernel)

def box19941_22_gram339 : Tree 12 := .split 1 0xb1a4 4 11 (185218842860347) box19941_22_gram340 box19941_22_gram345
private theorem box19941_22_gram339_checked : box19941_22_gram339.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram325_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram339_run box19941_22_gram339_left_eq box19941_22_gram339_right_eq box19941_22_gram340_checked box19941_22_gram345_checked

def box19941_22_gram325 : Tree 12 := .split 0 0x0 4 11 (162401289652454) box19941_22_gram326 box19941_22_gram339
private theorem box19941_22_gram325_checked : box19941_22_gram325.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram324_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram325_run box19941_22_gram325_left_eq box19941_22_gram325_right_eq box19941_22_gram326_checked box19941_22_gram339_checked

private def box19941_22_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram324_right.bind (run row19941Orientation.signs 2 0xb253b231))).map Grid.toRows)
private def box19941_22_gram346_run0 : Option (Grid 12) := box19941_22_gram346_run0Rows.map Grid.ofRows
private theorem box19941_22_gram346_run0_eq : (box19941_22_gram324_right.bind (run row19941Orientation.signs 2 0xb253b231)) = box19941_22_gram346_run0 := by decide +kernel

private theorem box19941_22_gram346_run : box19941_22_gram324_right.bind (run row19941Orientation.signs 2 0xb253b231) = box19941_22_gram346_run0 :=
  box19941_22_gram346_run0_eq

def box19941_22_gram346 : Tree 12 := .close 2 0xb253b231
private theorem box19941_22_gram346_checked : box19941_22_gram346.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram324_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram346_run (by decide +kernel)

def box19941_22_gram324 : Tree 12 := .split 0 0x0 3 11 (-71131076820884) box19941_22_gram325 box19941_22_gram346
private theorem box19941_22_gram324_checked : box19941_22_gram324.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram323_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram324_run box19941_22_gram324_left_eq box19941_22_gram324_right_eq box19941_22_gram325_checked box19941_22_gram346_checked

private theorem box19941_22_gram347_run : box19941_22_gram323_right.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram323_right :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram323_right

private def box19941_22_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram323_right 0 0 3 11 (-71131076820884) false).map Grid.toRows)
private def box19941_22_gram347_left : Option (Grid 12) := box19941_22_gram347_leftRows.map Grid.ofRows
private theorem box19941_22_gram347_left_eq : splitChild? row19941Orientation.signs box19941_22_gram323_right 0 0 3 11 (-71131076820884) false = box19941_22_gram347_left := by decide +kernel

private def box19941_22_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram323_right 0 0 3 11 (-71131076820884) true).map Grid.toRows)
private def box19941_22_gram347_right : Option (Grid 12) := box19941_22_gram347_rightRows.map Grid.ofRows
private theorem box19941_22_gram347_right_eq : splitChild? row19941Orientation.signs box19941_22_gram323_right 0 0 3 11 (-71131076820884) true = box19941_22_gram347_right := by decide +kernel

private theorem box19941_22_gram348_run : box19941_22_gram347_left.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram347_left :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram347_left

private def box19941_22_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram347_left 0 0 4 11 (162401289652454) false).map Grid.toRows)
private def box19941_22_gram348_left : Option (Grid 12) := box19941_22_gram348_leftRows.map Grid.ofRows
private theorem box19941_22_gram348_left_eq : splitChild? row19941Orientation.signs box19941_22_gram347_left 0 0 4 11 (162401289652454) false = box19941_22_gram348_left := by decide +kernel

private def box19941_22_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram347_left 0 0 4 11 (162401289652454) true).map Grid.toRows)
private def box19941_22_gram348_right : Option (Grid 12) := box19941_22_gram348_rightRows.map Grid.ofRows
private theorem box19941_22_gram348_right_eq : splitChild? row19941Orientation.signs box19941_22_gram347_left 0 0 4 11 (162401289652454) true = box19941_22_gram348_right := by decide +kernel

private theorem box19941_22_gram349_run : box19941_22_gram348_left.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram348_left :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram348_left

private def box19941_22_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram348_left 0 0 1 11 (93948630028776) false).map Grid.toRows)
private def box19941_22_gram349_left : Option (Grid 12) := box19941_22_gram349_leftRows.map Grid.ofRows
private theorem box19941_22_gram349_left_eq : splitChild? row19941Orientation.signs box19941_22_gram348_left 0 0 1 11 (93948630028776) false = box19941_22_gram349_left := by decide +kernel

private def box19941_22_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram348_left 0 0 1 11 (93948630028776) true).map Grid.toRows)
private def box19941_22_gram349_right : Option (Grid 12) := box19941_22_gram349_rightRows.map Grid.ofRows
private theorem box19941_22_gram349_right_eq : splitChild? row19941Orientation.signs box19941_22_gram348_left 0 0 1 11 (93948630028776) true = box19941_22_gram349_right := by decide +kernel

private def box19941_22_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram349_left.bind (run row19941Orientation.signs 3 0xa1b4b251b051))).map Grid.toRows)
private def box19941_22_gram350_run0 : Option (Grid 12) := box19941_22_gram350_run0Rows.map Grid.ofRows
private theorem box19941_22_gram350_run0_eq : (box19941_22_gram349_left.bind (run row19941Orientation.signs 3 0xa1b4b251b051)) = box19941_22_gram350_run0 := by decide +kernel

private theorem box19941_22_gram350_run : box19941_22_gram349_left.bind (run row19941Orientation.signs 3 0xa1b4b251b051) = box19941_22_gram350_run0 :=
  box19941_22_gram350_run0_eq

private def box19941_22_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram350_run0 0 0 3 11 (-93948630028777) false).map Grid.toRows)
private def box19941_22_gram350_left : Option (Grid 12) := box19941_22_gram350_leftRows.map Grid.ofRows
private theorem box19941_22_gram350_left_eq : splitChild? row19941Orientation.signs box19941_22_gram350_run0 0 0 3 11 (-93948630028777) false = box19941_22_gram350_left := by decide +kernel

private def box19941_22_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram350_run0 0 0 3 11 (-93948630028777) true).map Grid.toRows)
private def box19941_22_gram350_right : Option (Grid 12) := box19941_22_gram350_rightRows.map Grid.ofRows
private theorem box19941_22_gram350_right_eq : splitChild? row19941Orientation.signs box19941_22_gram350_run0 0 0 3 11 (-93948630028777) true = box19941_22_gram350_right := by decide +kernel

private def box19941_22_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram350_left.bind (run row19941Orientation.signs 9 0xa1b7b1a771b4b7a474b1b7a1b74174bab731))).map Grid.toRows)
private def box19941_22_gram351_run0 : Option (Grid 12) := box19941_22_gram351_run0Rows.map Grid.ofRows
private theorem box19941_22_gram351_run0_eq : (box19941_22_gram350_left.bind (run row19941Orientation.signs 9 0xa1b7b1a771b4b7a474b1b7a1b74174bab731)) = box19941_22_gram351_run0 := by decide +kernel

private theorem box19941_22_gram351_run : box19941_22_gram350_left.bind (run row19941Orientation.signs 9 0xa1b7b1a771b4b7a474b1b7a1b74174bab731) = box19941_22_gram351_run0 :=
  box19941_22_gram351_run0_eq

def box19941_22_gram351 : Tree 12 := .close 9 0xa1b7b1a771b4b7a474b1b7a1b74174bab731
private theorem box19941_22_gram351_checked : box19941_22_gram351.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram350_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram351_run (by decide +kernel)

private def box19941_22_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram350_right.bind (run row19941Orientation.signs 10 0x21b0b1302130321021b5b083b25353b1b231b031))).map Grid.toRows)
private def box19941_22_gram352_run0 : Option (Grid 12) := box19941_22_gram352_run0Rows.map Grid.ofRows
private theorem box19941_22_gram352_run0_eq : (box19941_22_gram350_right.bind (run row19941Orientation.signs 10 0x21b0b1302130321021b5b083b25353b1b231b031)) = box19941_22_gram352_run0 := by decide +kernel

private theorem box19941_22_gram352_run : box19941_22_gram350_right.bind (run row19941Orientation.signs 10 0x21b0b1302130321021b5b083b25353b1b231b031) = box19941_22_gram352_run0 :=
  box19941_22_gram352_run0_eq

def box19941_22_gram352 : Tree 12 := .close 10 0x21b0b1302130321021b5b083b25353b1b231b031
private theorem box19941_22_gram352_checked : box19941_22_gram352.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram350_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram352_run (by decide +kernel)

def box19941_22_gram350 : Tree 12 := .split 3 0xa1b4b251b051 3 11 (-93948630028777) box19941_22_gram351 box19941_22_gram352
private theorem box19941_22_gram350_checked : box19941_22_gram350.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram349_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram350_run box19941_22_gram350_left_eq box19941_22_gram350_right_eq box19941_22_gram351_checked box19941_22_gram352_checked

private def box19941_22_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram349_right.bind (run row19941Orientation.signs 32 0x972197402130321021969174907490626152653263916081867192719761726187419041612074ba84b981b961b993b8b6a7b7a46194b974a674917460328471b74164b964a7637597b471a48794b97487b372536532b6716571b741754174bab74174bab74184b081b074baa1b454b1b051b731))).map Grid.toRows)
private def box19941_22_gram353_run0 : Option (Grid 12) := box19941_22_gram353_run0Rows.map Grid.ofRows
private theorem box19941_22_gram353_run0_eq : (box19941_22_gram349_right.bind (run row19941Orientation.signs 32 0x972197402130321021969174907490626152653263916081867192719761726187419041612074ba84b981b961b993b8b6a7b7a46194b974a674917460328471b74164b964a7637597b471a48794b97487b372536532b6716571b741754174bab74174bab74184b081b074baa1b454b1b051b731)) = box19941_22_gram353_run0 := by decide +kernel

private def box19941_22_gram353_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram353_run0.bind (run row19941Orientation.signs 26 0x972197402130321021969174907490626152653263916081867192719761726187419041612074ba84b981b961b993b8b6a7b7a4))).map Grid.toRows)
private def box19941_22_gram353_run32 : Option (Grid 12) := box19941_22_gram353_run32Rows.map Grid.ofRows
private theorem box19941_22_gram353_run32_eq : (box19941_22_gram353_run0.bind (run row19941Orientation.signs 26 0x972197402130321021969174907490626152653263916081867192719761726187419041612074ba84b981b961b993b8b6a7b7a4)) = box19941_22_gram353_run32 := by decide +kernel

private theorem box19941_22_gram353_run : box19941_22_gram349_right.bind (run row19941Orientation.signs 58 0x972197402130321021969174907490626152653263916081867192719761726187419041612074ba84b981b961b993b8b6a7b7a46194b974a674917460328471b74164b964a7637597b471a48794b97487b372536532b6716571b741754174bab74174bab74184b081b074baa1b454b1b051b731) = box19941_22_gram353_run32 :=
  run_from_eq row19941Orientation.signs 32 26 0x972197402130321021969174907490626152653263916081867192719761726187419041612074ba84b981b961b993b8b6a7b7a46194b974a674917460328471b74164b964a7637597b471a48794b97487b372536532b6716571b741754174bab74174bab74184b081b074baa1b454b1b051b731 box19941_22_gram353_run0_eq (box19941_22_gram353_run32_eq)

def box19941_22_gram353 : Tree 12 := .close 58 0x972197402130321021969174907490626152653263916081867192719761726187419041612074ba84b981b961b993b8b6a7b7a46194b974a674917460328471b74164b964a7637597b471a48794b97487b372536532b6716571b741754174bab74174bab74184b081b074baa1b454b1b051b731
private theorem box19941_22_gram353_checked : box19941_22_gram353.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram349_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram353_run (by decide +kernel)

def box19941_22_gram349 : Tree 12 := .split 0 0x0 1 11 (93948630028776) box19941_22_gram350 box19941_22_gram353
private theorem box19941_22_gram349_checked : box19941_22_gram349.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram348_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram349_run box19941_22_gram349_left_eq box19941_22_gram349_right_eq box19941_22_gram350_checked box19941_22_gram353_checked

private theorem box19941_22_gram354_run : box19941_22_gram348_right.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram348_right :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram348_right

private def box19941_22_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram348_right 0 0 1 11 (93948630028776) false).map Grid.toRows)
private def box19941_22_gram354_left : Option (Grid 12) := box19941_22_gram354_leftRows.map Grid.ofRows
private theorem box19941_22_gram354_left_eq : splitChild? row19941Orientation.signs box19941_22_gram348_right 0 0 1 11 (93948630028776) false = box19941_22_gram354_left := by decide +kernel

private def box19941_22_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram348_right 0 0 1 11 (93948630028776) true).map Grid.toRows)
private def box19941_22_gram354_right : Option (Grid 12) := box19941_22_gram354_rightRows.map Grid.ofRows
private theorem box19941_22_gram354_right_eq : splitChild? row19941Orientation.signs box19941_22_gram348_right 0 0 1 11 (93948630028776) true = box19941_22_gram354_right := by decide +kernel

private def box19941_22_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram354_left.bind (run row19941Orientation.signs 7 0x84b9a9b4a1b4b94191b4b251b051))).map Grid.toRows)
private def box19941_22_gram355_run0 : Option (Grid 12) := box19941_22_gram355_run0Rows.map Grid.ofRows
private theorem box19941_22_gram355_run0_eq : (box19941_22_gram354_left.bind (run row19941Orientation.signs 7 0x84b9a9b4a1b4b94191b4b251b051)) = box19941_22_gram355_run0 := by decide +kernel

private theorem box19941_22_gram355_run : box19941_22_gram354_left.bind (run row19941Orientation.signs 7 0x84b9a9b4a1b4b94191b4b251b051) = box19941_22_gram355_run0 :=
  box19941_22_gram355_run0_eq

private def box19941_22_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram355_run0 0 0 3 11 (-93948630028777) false).map Grid.toRows)
private def box19941_22_gram355_left : Option (Grid 12) := box19941_22_gram355_leftRows.map Grid.ofRows
private theorem box19941_22_gram355_left_eq : splitChild? row19941Orientation.signs box19941_22_gram355_run0 0 0 3 11 (-93948630028777) false = box19941_22_gram355_left := by decide +kernel

private def box19941_22_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram355_run0 0 0 3 11 (-93948630028777) true).map Grid.toRows)
private def box19941_22_gram355_right : Option (Grid 12) := box19941_22_gram355_rightRows.map Grid.ofRows
private theorem box19941_22_gram355_right_eq : splitChild? row19941Orientation.signs box19941_22_gram355_run0 0 0 3 11 (-93948630028777) true = box19941_22_gram355_right := by decide +kernel

private def box19941_22_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram355_left.bind (run row19941Orientation.signs 28 0x87418470817074ba71ba87b984b997b8b798b794a1947084b974a974917487b39741874074ba71bab7a497847084874074ba87b381b3b731))).map Grid.toRows)
private def box19941_22_gram356_run0 : Option (Grid 12) := box19941_22_gram356_run0Rows.map Grid.ofRows
private theorem box19941_22_gram356_run0_eq : (box19941_22_gram355_left.bind (run row19941Orientation.signs 28 0x87418470817074ba71ba87b984b997b8b798b794a1947084b974a974917487b39741874074ba71bab7a497847084874074ba87b381b3b731)) = box19941_22_gram356_run0 := by decide +kernel

private theorem box19941_22_gram356_run : box19941_22_gram355_left.bind (run row19941Orientation.signs 28 0x87418470817074ba71ba87b984b997b8b798b794a1947084b974a974917487b39741874074ba71bab7a497847084874074ba87b381b3b731) = box19941_22_gram356_run0 :=
  box19941_22_gram356_run0_eq

def box19941_22_gram356 : Tree 12 := .close 28 0x87418470817074ba71ba87b984b997b8b798b794a1947084b974a974917487b39741874074ba71bab7a497847084874074ba87b381b3b731
private theorem box19941_22_gram356_checked : box19941_22_gram356.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram355_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram356_run (by decide +kernel)

private def box19941_22_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram355_right.bind (run row19941Orientation.signs 10 0x21b0b1302130321021b5b083b25353b1b231b031))).map Grid.toRows)
private def box19941_22_gram357_run0 : Option (Grid 12) := box19941_22_gram357_run0Rows.map Grid.ofRows
private theorem box19941_22_gram357_run0_eq : (box19941_22_gram355_right.bind (run row19941Orientation.signs 10 0x21b0b1302130321021b5b083b25353b1b231b031)) = box19941_22_gram357_run0 := by decide +kernel

private theorem box19941_22_gram357_run : box19941_22_gram355_right.bind (run row19941Orientation.signs 10 0x21b0b1302130321021b5b083b25353b1b231b031) = box19941_22_gram357_run0 :=
  box19941_22_gram357_run0_eq

def box19941_22_gram357 : Tree 12 := .close 10 0x21b0b1302130321021b5b083b25353b1b231b031
private theorem box19941_22_gram357_checked : box19941_22_gram357.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram355_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram357_run (by decide +kernel)

def box19941_22_gram355 : Tree 12 := .split 7 0x84b9a9b4a1b4b94191b4b251b051 3 11 (-93948630028777) box19941_22_gram356 box19941_22_gram357
private theorem box19941_22_gram355_checked : box19941_22_gram355.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram354_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram355_run box19941_22_gram355_left_eq box19941_22_gram355_right_eq box19941_22_gram356_checked box19941_22_gram357_checked

private def box19941_22_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram354_right.bind (run row19941Orientation.signs 14 0x405174baa1b4b7a4708454b184b0b48074ba405154b1b251b051b731))).map Grid.toRows)
private def box19941_22_gram358_run0 : Option (Grid 12) := box19941_22_gram358_run0Rows.map Grid.ofRows
private theorem box19941_22_gram358_run0_eq : (box19941_22_gram354_right.bind (run row19941Orientation.signs 14 0x405174baa1b4b7a4708454b184b0b48074ba405154b1b251b051b731)) = box19941_22_gram358_run0 := by decide +kernel

private theorem box19941_22_gram358_run : box19941_22_gram354_right.bind (run row19941Orientation.signs 14 0x405174baa1b4b7a4708454b184b0b48074ba405154b1b251b051b731) = box19941_22_gram358_run0 :=
  box19941_22_gram358_run0_eq

private def box19941_22_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram358_run0 0 0 3 11 (-93948630028777) false).map Grid.toRows)
private def box19941_22_gram358_left : Option (Grid 12) := box19941_22_gram358_leftRows.map Grid.ofRows
private theorem box19941_22_gram358_left_eq : splitChild? row19941Orientation.signs box19941_22_gram358_run0 0 0 3 11 (-93948630028777) false = box19941_22_gram358_left := by decide +kernel

private def box19941_22_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram358_run0 0 0 3 11 (-93948630028777) true).map Grid.toRows)
private def box19941_22_gram358_right : Option (Grid 12) := box19941_22_gram358_rightRows.map Grid.ofRows
private theorem box19941_22_gram358_right_eq : splitChild? row19941Orientation.signs box19941_22_gram358_run0 0 0 3 11 (-93948630028777) true = box19941_22_gram358_right := by decide +kernel

private def box19941_22_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram358_left.bind (run row19941Orientation.signs 4 0x74ba74b9b7a1b731))).map Grid.toRows)
private def box19941_22_gram359_run0 : Option (Grid 12) := box19941_22_gram359_run0Rows.map Grid.ofRows
private theorem box19941_22_gram359_run0_eq : (box19941_22_gram358_left.bind (run row19941Orientation.signs 4 0x74ba74b9b7a1b731)) = box19941_22_gram359_run0 := by decide +kernel

private theorem box19941_22_gram359_run : box19941_22_gram358_left.bind (run row19941Orientation.signs 4 0x74ba74b9b7a1b731) = box19941_22_gram359_run0 :=
  box19941_22_gram359_run0_eq

def box19941_22_gram359 : Tree 12 := .close 4 0x74ba74b9b7a1b731
private theorem box19941_22_gram359_checked : box19941_22_gram359.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram358_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram359_run (by decide +kernel)

private def box19941_22_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram358_right.bind (run row19941Orientation.signs 32 0x987487b3b7a1b741974184b074ba71ba74b9a1b491b4b7a4b741b721b4802130321074ba21b5b7a472b3b073b25372535362653240517541b48021306320321074ba21b5b7a47084b073b25354b184b0b4808740))).map Grid.toRows)
private def box19941_22_gram360_run0 : Option (Grid 12) := box19941_22_gram360_run0Rows.map Grid.ofRows
private theorem box19941_22_gram360_run0_eq : (box19941_22_gram358_right.bind (run row19941Orientation.signs 32 0x987487b3b7a1b741974184b074ba71ba74b9a1b491b4b7a4b741b721b4802130321074ba21b5b7a472b3b073b25372535362653240517541b48021306320321074ba21b5b7a47084b073b25354b184b0b4808740)) = box19941_22_gram360_run0 := by decide +kernel

private def box19941_22_gram360_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram360_run0.bind (run row19941Orientation.signs 10 0x987487b3b7a1b741974184b074ba71ba74b9a1b4))).map Grid.toRows)
private def box19941_22_gram360_run32 : Option (Grid 12) := box19941_22_gram360_run32Rows.map Grid.ofRows
private theorem box19941_22_gram360_run32_eq : (box19941_22_gram360_run0.bind (run row19941Orientation.signs 10 0x987487b3b7a1b741974184b074ba71ba74b9a1b4)) = box19941_22_gram360_run32 := by decide +kernel

private theorem box19941_22_gram360_run : box19941_22_gram358_right.bind (run row19941Orientation.signs 42 0x987487b3b7a1b741974184b074ba71ba74b9a1b491b4b7a4b741b721b4802130321074ba21b5b7a472b3b073b25372535362653240517541b48021306320321074ba21b5b7a47084b073b25354b184b0b4808740) = box19941_22_gram360_run32 :=
  run_from_eq row19941Orientation.signs 32 10 0x987487b3b7a1b741974184b074ba71ba74b9a1b491b4b7a4b741b721b4802130321074ba21b5b7a472b3b073b25372535362653240517541b48021306320321074ba21b5b7a47084b073b25354b184b0b4808740 box19941_22_gram360_run0_eq (box19941_22_gram360_run32_eq)

def box19941_22_gram360 : Tree 12 := .close 42 0x987487b3b7a1b741974184b074ba71ba74b9a1b491b4b7a4b741b721b4802130321074ba21b5b7a472b3b073b25372535362653240517541b48021306320321074ba21b5b7a47084b073b25354b184b0b4808740
private theorem box19941_22_gram360_checked : box19941_22_gram360.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram358_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram360_run (by decide +kernel)

def box19941_22_gram358 : Tree 12 := .split 14 0x405174baa1b4b7a4708454b184b0b48074ba405154b1b251b051b731 3 11 (-93948630028777) box19941_22_gram359 box19941_22_gram360
private theorem box19941_22_gram358_checked : box19941_22_gram358.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram354_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram358_run box19941_22_gram358_left_eq box19941_22_gram358_right_eq box19941_22_gram359_checked box19941_22_gram360_checked

def box19941_22_gram354 : Tree 12 := .split 0 0x0 1 11 (93948630028776) box19941_22_gram355 box19941_22_gram358
private theorem box19941_22_gram354_checked : box19941_22_gram354.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram348_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram354_run box19941_22_gram354_left_eq box19941_22_gram354_right_eq box19941_22_gram355_checked box19941_22_gram358_checked

def box19941_22_gram348 : Tree 12 := .split 0 0x0 4 11 (162401289652454) box19941_22_gram349 box19941_22_gram354
private theorem box19941_22_gram348_checked : box19941_22_gram348.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram347_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram348_run box19941_22_gram348_left_eq box19941_22_gram348_right_eq box19941_22_gram349_checked box19941_22_gram354_checked

private def box19941_22_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram347_right.bind (run row19941Orientation.signs 5 0xb2312130321021b5b253))).map Grid.toRows)
private def box19941_22_gram361_run0 : Option (Grid 12) := box19941_22_gram361_run0Rows.map Grid.ofRows
private theorem box19941_22_gram361_run0_eq : (box19941_22_gram347_right.bind (run row19941Orientation.signs 5 0xb2312130321021b5b253)) = box19941_22_gram361_run0 := by decide +kernel

private theorem box19941_22_gram361_run : box19941_22_gram347_right.bind (run row19941Orientation.signs 5 0xb2312130321021b5b253) = box19941_22_gram361_run0 :=
  box19941_22_gram361_run0_eq

def box19941_22_gram361 : Tree 12 := .close 5 0xb2312130321021b5b253
private theorem box19941_22_gram361_checked : box19941_22_gram361.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram347_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram361_run (by decide +kernel)

def box19941_22_gram347 : Tree 12 := .split 0 0x0 3 11 (-71131076820884) box19941_22_gram348 box19941_22_gram361
private theorem box19941_22_gram347_checked : box19941_22_gram347.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram323_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram347_run box19941_22_gram347_left_eq box19941_22_gram347_right_eq box19941_22_gram348_checked box19941_22_gram361_checked

def box19941_22_gram323 : Tree 12 := .split 0 0x0 1 11 (71131076820883) box19941_22_gram324 box19941_22_gram347
theorem box19941_22_gram323_checked : box19941_22_gram323.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram193_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram323_run box19941_22_gram323_left_eq box19941_22_gram323_right_eq box19941_22_gram324_checked box19941_22_gram347_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
