module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box01.Bounds

/-! # Gram checks for row 27031 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27031_1_gram336_run : box27031_1_gram0_right.bind (run row27031Orientation.signs 0 0x0) = box27031_1_gram0_right :=
  run_from_zero row27031Orientation.signs 0 box27031_1_gram0_right

private def box27031_1_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram0_right 0 0 0 10 (82208866651455) false).map Grid.toRows)
private def box27031_1_gram336_left : Option (Grid 12) := box27031_1_gram336_leftRows.map Grid.ofRows
private theorem box27031_1_gram336_left_eq : splitChild? row27031Orientation.signs box27031_1_gram0_right 0 0 0 10 (82208866651455) false = box27031_1_gram336_left := by decide +kernel

private def box27031_1_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram0_right 0 0 0 10 (82208866651455) true).map Grid.toRows)
private def box27031_1_gram336_right : Option (Grid 12) := box27031_1_gram336_rightRows.map Grid.ofRows
private theorem box27031_1_gram336_right_eq : splitChild? row27031Orientation.signs box27031_1_gram0_right 0 0 0 10 (82208866651455) true = box27031_1_gram336_right := by decide +kernel

private theorem box27031_1_gram337_run : box27031_1_gram336_left.bind (run row27031Orientation.signs 0 0x0) = box27031_1_gram336_left :=
  run_from_zero row27031Orientation.signs 0 box27031_1_gram336_left

private def box27031_1_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram336_left 0 0 4 7 (-109603744591010) false).map Grid.toRows)
private def box27031_1_gram337_left : Option (Grid 12) := box27031_1_gram337_leftRows.map Grid.ofRows
private theorem box27031_1_gram337_left_eq : splitChild? row27031Orientation.signs box27031_1_gram336_left 0 0 4 7 (-109603744591010) false = box27031_1_gram337_left := by decide +kernel

private def box27031_1_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram336_left 0 0 4 7 (-109603744591010) true).map Grid.toRows)
private def box27031_1_gram337_right : Option (Grid 12) := box27031_1_gram337_rightRows.map Grid.ofRows
private theorem box27031_1_gram337_right_eq : splitChild? row27031Orientation.signs box27031_1_gram336_left 0 0 4 7 (-109603744591010) true = box27031_1_gram337_right := by decide +kernel

private def box27031_1_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram337_left.bind (run row27031Orientation.signs 1 0xa497))).map Grid.toRows)
private def box27031_1_gram338_run0 : Option (Grid 12) := box27031_1_gram338_run0Rows.map Grid.ofRows
private theorem box27031_1_gram338_run0_eq : (box27031_1_gram337_left.bind (run row27031Orientation.signs 1 0xa497)) = box27031_1_gram338_run0 := by decide +kernel

private theorem box27031_1_gram338_run : box27031_1_gram337_left.bind (run row27031Orientation.signs 1 0xa497) = box27031_1_gram338_run0 :=
  box27031_1_gram338_run0_eq

private def box27031_1_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram338_run0 0 0 0 7 (83633224128178) false).map Grid.toRows)
private def box27031_1_gram338_left : Option (Grid 12) := box27031_1_gram338_leftRows.map Grid.ofRows
private theorem box27031_1_gram338_left_eq : splitChild? row27031Orientation.signs box27031_1_gram338_run0 0 0 0 7 (83633224128178) false = box27031_1_gram338_left := by decide +kernel

private def box27031_1_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram338_run0 0 0 0 7 (83633224128178) true).map Grid.toRows)
private def box27031_1_gram338_right : Option (Grid 12) := box27031_1_gram338_rightRows.map Grid.ofRows
private theorem box27031_1_gram338_right_eq : splitChild? row27031Orientation.signs box27031_1_gram338_run0 0 0 0 7 (83633224128178) true = box27031_1_gram338_right := by decide +kernel

private def box27031_1_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram338_left.bind (run row27031Orientation.signs 2 0x90727340))).map Grid.toRows)
private def box27031_1_gram339_run0 : Option (Grid 12) := box27031_1_gram339_run0Rows.map Grid.ofRows
private theorem box27031_1_gram339_run0_eq : (box27031_1_gram338_left.bind (run row27031Orientation.signs 2 0x90727340)) = box27031_1_gram339_run0 := by decide +kernel

private theorem box27031_1_gram339_run : box27031_1_gram338_left.bind (run row27031Orientation.signs 2 0x90727340) = box27031_1_gram339_run0 :=
  box27031_1_gram339_run0_eq

private def box27031_1_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram339_run0 0 0 0 10 (34419596384149) false).map Grid.toRows)
private def box27031_1_gram339_left : Option (Grid 12) := box27031_1_gram339_leftRows.map Grid.ofRows
private theorem box27031_1_gram339_left_eq : splitChild? row27031Orientation.signs box27031_1_gram339_run0 0 0 0 10 (34419596384149) false = box27031_1_gram339_left := by decide +kernel

private def box27031_1_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram339_run0 0 0 0 10 (34419596384149) true).map Grid.toRows)
private def box27031_1_gram339_right : Option (Grid 12) := box27031_1_gram339_rightRows.map Grid.ofRows
private theorem box27031_1_gram339_right_eq : splitChild? row27031Orientation.signs box27031_1_gram339_run0 0 0 0 10 (34419596384149) true = box27031_1_gram339_right := by decide +kernel

private def box27031_1_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram339_left.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_1_gram340_run0 : Option (Grid 12) := box27031_1_gram340_run0Rows.map Grid.ofRows
private theorem box27031_1_gram340_run0_eq : (box27031_1_gram339_left.bind (run row27031Orientation.signs 1 0xa430)) = box27031_1_gram340_run0 := by decide +kernel

private theorem box27031_1_gram340_run : box27031_1_gram339_left.bind (run row27031Orientation.signs 1 0xa430) = box27031_1_gram340_run0 :=
  box27031_1_gram340_run0_eq

private def box27031_1_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram340_run0 0 0 4 7 (-157065249771695) false).map Grid.toRows)
private def box27031_1_gram340_left : Option (Grid 12) := box27031_1_gram340_leftRows.map Grid.ofRows
private theorem box27031_1_gram340_left_eq : splitChild? row27031Orientation.signs box27031_1_gram340_run0 0 0 4 7 (-157065249771695) false = box27031_1_gram340_left := by decide +kernel

private def box27031_1_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram340_run0 0 0 4 7 (-157065249771695) true).map Grid.toRows)
private def box27031_1_gram340_right : Option (Grid 12) := box27031_1_gram340_rightRows.map Grid.ofRows
private theorem box27031_1_gram340_right_eq : splitChild? row27031Orientation.signs box27031_1_gram340_run0 0 0 4 7 (-157065249771695) true = box27031_1_gram340_right := by decide +kernel

private def box27031_1_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram340_left.bind (run row27031Orientation.signs 2 0xa497a470))).map Grid.toRows)
private def box27031_1_gram341_run0 : Option (Grid 12) := box27031_1_gram341_run0Rows.map Grid.ofRows
private theorem box27031_1_gram341_run0_eq : (box27031_1_gram340_left.bind (run row27031Orientation.signs 2 0xa497a470)) = box27031_1_gram341_run0 := by decide +kernel

private theorem box27031_1_gram341_run : box27031_1_gram340_left.bind (run row27031Orientation.signs 2 0xa497a470) = box27031_1_gram341_run0 :=
  box27031_1_gram341_run0_eq

private def box27031_1_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram341_run0 0 0 0 7 (49156979178909) false).map Grid.toRows)
private def box27031_1_gram341_left : Option (Grid 12) := box27031_1_gram341_leftRows.map Grid.ofRows
private theorem box27031_1_gram341_left_eq : splitChild? row27031Orientation.signs box27031_1_gram341_run0 0 0 0 7 (49156979178909) false = box27031_1_gram341_left := by decide +kernel

private def box27031_1_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram341_run0 0 0 0 7 (49156979178909) true).map Grid.toRows)
private def box27031_1_gram341_right : Option (Grid 12) := box27031_1_gram341_rightRows.map Grid.ofRows
private theorem box27031_1_gram341_right_eq : splitChild? row27031Orientation.signs box27031_1_gram341_run0 0 0 0 7 (49156979178909) true = box27031_1_gram341_right := by decide +kernel

private def box27031_1_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram341_left.bind (run row27031Orientation.signs 8 0xa974a94074a990a7a497a97474a0a470))).map Grid.toRows)
private def box27031_1_gram342_run0 : Option (Grid 12) := box27031_1_gram342_run0Rows.map Grid.ofRows
private theorem box27031_1_gram342_run0_eq : (box27031_1_gram341_left.bind (run row27031Orientation.signs 8 0xa974a94074a990a7a497a97474a0a470)) = box27031_1_gram342_run0 := by decide +kernel

private theorem box27031_1_gram342_run : box27031_1_gram341_left.bind (run row27031Orientation.signs 8 0xa974a94074a990a7a497a97474a0a470) = box27031_1_gram342_run0 :=
  box27031_1_gram342_run0_eq

def box27031_1_gram342 : Tree 12 := .close 8 0xa974a94074a990a7a497a97474a0a470
private theorem box27031_1_gram342_checked : box27031_1_gram342.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram341_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram342_run (by decide +kernel)

private theorem box27031_1_gram343_run : box27031_1_gram341_right.bind (run row27031Orientation.signs 0 0x0) = box27031_1_gram341_right :=
  run_from_zero row27031Orientation.signs 0 box27031_1_gram341_right

private def box27031_1_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram341_right 0 0 0 10 (10524961250496) false).map Grid.toRows)
private def box27031_1_gram343_left : Option (Grid 12) := box27031_1_gram343_leftRows.map Grid.ofRows
private theorem box27031_1_gram343_left_eq : splitChild? row27031Orientation.signs box27031_1_gram341_right 0 0 0 10 (10524961250496) false = box27031_1_gram343_left := by decide +kernel

private def box27031_1_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram341_right 0 0 0 10 (10524961250496) true).map Grid.toRows)
private def box27031_1_gram343_right : Option (Grid 12) := box27031_1_gram343_rightRows.map Grid.ofRows
private theorem box27031_1_gram343_right_eq : splitChild? row27031Orientation.signs box27031_1_gram341_right 0 0 0 10 (10524961250496) true = box27031_1_gram343_right := by decide +kernel

private def box27031_1_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram343_left.bind (run row27031Orientation.signs 3 0xa497a940a470))).map Grid.toRows)
private def box27031_1_gram344_run0 : Option (Grid 12) := box27031_1_gram344_run0Rows.map Grid.ofRows
private theorem box27031_1_gram344_run0_eq : (box27031_1_gram343_left.bind (run row27031Orientation.signs 3 0xa497a940a470)) = box27031_1_gram344_run0 := by decide +kernel

private theorem box27031_1_gram344_run : box27031_1_gram343_left.bind (run row27031Orientation.signs 3 0xa497a940a470) = box27031_1_gram344_run0 :=
  box27031_1_gram344_run0_eq

def box27031_1_gram344 : Tree 12 := .close 3 0xa497a940a470
private theorem box27031_1_gram344_checked : box27031_1_gram344.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram343_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram344_run (by decide +kernel)

private def box27031_1_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram343_right.bind (run row27031Orientation.signs 20 0x75a37540541050a4541050a49041541050a49174734071407130541050a454a173a0a270a340a140))).map Grid.toRows)
private def box27031_1_gram345_run0 : Option (Grid 12) := box27031_1_gram345_run0Rows.map Grid.ofRows
private theorem box27031_1_gram345_run0_eq : (box27031_1_gram343_right.bind (run row27031Orientation.signs 20 0x75a37540541050a4541050a49041541050a49174734071407130541050a454a173a0a270a340a140)) = box27031_1_gram345_run0 := by decide +kernel

private theorem box27031_1_gram345_run : box27031_1_gram343_right.bind (run row27031Orientation.signs 20 0x75a37540541050a4541050a49041541050a49174734071407130541050a454a173a0a270a340a140) = box27031_1_gram345_run0 :=
  box27031_1_gram345_run0_eq

private def box27031_1_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram345_run0 0 0 4 7 (-180796002362037) false).map Grid.toRows)
private def box27031_1_gram345_left : Option (Grid 12) := box27031_1_gram345_leftRows.map Grid.ofRows
private theorem box27031_1_gram345_left_eq : splitChild? row27031Orientation.signs box27031_1_gram345_run0 0 0 4 7 (-180796002362037) false = box27031_1_gram345_left := by decide +kernel

private def box27031_1_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram345_run0 0 0 4 7 (-180796002362037) true).map Grid.toRows)
private def box27031_1_gram345_right : Option (Grid 12) := box27031_1_gram345_rightRows.map Grid.ofRows
private theorem box27031_1_gram345_right_eq : splitChild? row27031Orientation.signs box27031_1_gram345_run0 0 0 4 7 (-180796002362037) true = box27031_1_gram345_right := by decide +kernel

private def box27031_1_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram345_left.bind (run row27031Orientation.signs 3 0x974090a4a974))).map Grid.toRows)
private def box27031_1_gram346_run0 : Option (Grid 12) := box27031_1_gram346_run0Rows.map Grid.ofRows
private theorem box27031_1_gram346_run0_eq : (box27031_1_gram345_left.bind (run row27031Orientation.signs 3 0x974090a4a974)) = box27031_1_gram346_run0 := by decide +kernel

private theorem box27031_1_gram346_run : box27031_1_gram345_left.bind (run row27031Orientation.signs 3 0x974090a4a974) = box27031_1_gram346_run0 :=
  box27031_1_gram346_run0_eq

def box27031_1_gram346 : Tree 12 := .close 3 0x974090a4a974
private theorem box27031_1_gram346_checked : box27031_1_gram346.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram345_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram346_run (by decide +kernel)

private def box27031_1_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram345_right.bind (run row27031Orientation.signs 12 0x42979275957475a352a3957142a0a4703270754073407140))).map Grid.toRows)
private def box27031_1_gram347_run0 : Option (Grid 12) := box27031_1_gram347_run0Rows.map Grid.ofRows
private theorem box27031_1_gram347_run0_eq : (box27031_1_gram345_right.bind (run row27031Orientation.signs 12 0x42979275957475a352a3957142a0a4703270754073407140)) = box27031_1_gram347_run0 := by decide +kernel

private theorem box27031_1_gram347_run : box27031_1_gram345_right.bind (run row27031Orientation.signs 12 0x42979275957475a352a3957142a0a4703270754073407140) = box27031_1_gram347_run0 :=
  box27031_1_gram347_run0_eq

def box27031_1_gram347 : Tree 12 := .close 12 0x42979275957475a352a3957142a0a4703270754073407140
private theorem box27031_1_gram347_checked : box27031_1_gram347.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram345_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram347_run (by decide +kernel)

def box27031_1_gram345 : Tree 12 := .split 20 0x75a37540541050a4541050a49041541050a49174734071407130541050a454a173a0a270a340a140 4 7 (-180796002362037) box27031_1_gram346 box27031_1_gram347
private theorem box27031_1_gram345_checked : box27031_1_gram345.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram343_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram345_run box27031_1_gram345_left_eq box27031_1_gram345_right_eq box27031_1_gram346_checked box27031_1_gram347_checked

def box27031_1_gram343 : Tree 12 := .split 0 0x0 0 10 (10524961250496) box27031_1_gram344 box27031_1_gram345
private theorem box27031_1_gram343_checked : box27031_1_gram343.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram341_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram343_run box27031_1_gram343_left_eq box27031_1_gram343_right_eq box27031_1_gram344_checked box27031_1_gram345_checked

def box27031_1_gram341 : Tree 12 := .split 2 0xa497a470 0 7 (49156979178909) box27031_1_gram342 box27031_1_gram343
private theorem box27031_1_gram341_checked : box27031_1_gram341.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram340_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram341_run box27031_1_gram341_left_eq box27031_1_gram341_right_eq box27031_1_gram342_checked box27031_1_gram343_checked

private def box27031_1_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram340_right.bind (run row27031Orientation.signs 6 0xa97474a0a940a497a940a470))).map Grid.toRows)
private def box27031_1_gram348_run0 : Option (Grid 12) := box27031_1_gram348_run0Rows.map Grid.ofRows
private theorem box27031_1_gram348_run0_eq : (box27031_1_gram340_right.bind (run row27031Orientation.signs 6 0xa97474a0a940a497a940a470)) = box27031_1_gram348_run0 := by decide +kernel

private theorem box27031_1_gram348_run : box27031_1_gram340_right.bind (run row27031Orientation.signs 6 0xa97474a0a940a497a940a470) = box27031_1_gram348_run0 :=
  box27031_1_gram348_run0_eq

def box27031_1_gram348 : Tree 12 := .close 6 0xa97474a0a940a497a940a470
private theorem box27031_1_gram348_checked : box27031_1_gram348.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram340_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram348_run (by decide +kernel)

def box27031_1_gram340 : Tree 12 := .split 1 0xa430 4 7 (-157065249771695) box27031_1_gram341 box27031_1_gram348
private theorem box27031_1_gram340_checked : box27031_1_gram340.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram339_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram340_run box27031_1_gram340_left_eq box27031_1_gram340_right_eq box27031_1_gram341_checked box27031_1_gram348_checked

private def box27031_1_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram339_right.bind (run row27031Orientation.signs 3 0x713073a0a430))).map Grid.toRows)
private def box27031_1_gram349_run0 : Option (Grid 12) := box27031_1_gram349_run0Rows.map Grid.ofRows
private theorem box27031_1_gram349_run0_eq : (box27031_1_gram339_right.bind (run row27031Orientation.signs 3 0x713073a0a430)) = box27031_1_gram349_run0 := by decide +kernel

private theorem box27031_1_gram349_run : box27031_1_gram339_right.bind (run row27031Orientation.signs 3 0x713073a0a430) = box27031_1_gram349_run0 :=
  box27031_1_gram349_run0_eq

private def box27031_1_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram349_run0 0 0 4 7 (-157065249771695) false).map Grid.toRows)
private def box27031_1_gram349_left : Option (Grid 12) := box27031_1_gram349_leftRows.map Grid.ofRows
private theorem box27031_1_gram349_left_eq : splitChild? row27031Orientation.signs box27031_1_gram349_run0 0 0 4 7 (-157065249771695) false = box27031_1_gram349_left := by decide +kernel

private def box27031_1_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram349_run0 0 0 4 7 (-157065249771695) true).map Grid.toRows)
private def box27031_1_gram349_right : Option (Grid 12) := box27031_1_gram349_rightRows.map Grid.ofRows
private theorem box27031_1_gram349_right_eq : splitChild? row27031Orientation.signs box27031_1_gram349_run0 0 0 4 7 (-157065249771695) true = box27031_1_gram349_right := by decide +kernel

private def box27031_1_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram349_left.bind (run row27031Orientation.signs 31 0xa054504154a0a490a970a94090a4a974a0549051a450a430541095a450a4a974a054541050a4a450541050a4541050a454a1a140a1309174a340a4977194))).map Grid.toRows)
private def box27031_1_gram350_run0 : Option (Grid 12) := box27031_1_gram350_run0Rows.map Grid.ofRows
private theorem box27031_1_gram350_run0_eq : (box27031_1_gram349_left.bind (run row27031Orientation.signs 31 0xa054504154a0a490a970a94090a4a974a0549051a450a430541095a450a4a974a054541050a4a450541050a4541050a454a1a140a1309174a340a4977194)) = box27031_1_gram350_run0 := by decide +kernel

private theorem box27031_1_gram350_run : box27031_1_gram349_left.bind (run row27031Orientation.signs 31 0xa054504154a0a490a970a94090a4a974a0549051a450a430541095a450a4a974a054541050a4a450541050a4541050a454a1a140a1309174a340a4977194) = box27031_1_gram350_run0 :=
  box27031_1_gram350_run0_eq

def box27031_1_gram350 : Tree 12 := .close 31 0xa054504154a0a490a970a94090a4a974a0549051a450a430541095a450a4a974a054541050a4a450541050a4541050a454a1a140a1309174a340a4977194
private theorem box27031_1_gram350_checked : box27031_1_gram350.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram349_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram350_run (by decide +kernel)

private def box27031_1_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram349_right.bind (run row27031Orientation.signs 3 0x90419174a470))).map Grid.toRows)
private def box27031_1_gram351_run0 : Option (Grid 12) := box27031_1_gram351_run0Rows.map Grid.ofRows
private theorem box27031_1_gram351_run0_eq : (box27031_1_gram349_right.bind (run row27031Orientation.signs 3 0x90419174a470)) = box27031_1_gram351_run0 := by decide +kernel

private theorem box27031_1_gram351_run : box27031_1_gram349_right.bind (run row27031Orientation.signs 3 0x90419174a470) = box27031_1_gram351_run0 :=
  box27031_1_gram351_run0_eq

private def box27031_1_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram351_run0 0 0 0 7 (49156979178909) false).map Grid.toRows)
private def box27031_1_gram351_left : Option (Grid 12) := box27031_1_gram351_leftRows.map Grid.ofRows
private theorem box27031_1_gram351_left_eq : splitChild? row27031Orientation.signs box27031_1_gram351_run0 0 0 0 7 (49156979178909) false = box27031_1_gram351_left := by decide +kernel

private def box27031_1_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram351_run0 0 0 0 7 (49156979178909) true).map Grid.toRows)
private def box27031_1_gram351_right : Option (Grid 12) := box27031_1_gram351_rightRows.map Grid.ofRows
private theorem box27031_1_gram351_right_eq : splitChild? row27031Orientation.signs box27031_1_gram351_run0 0 0 0 7 (49156979178909) true = box27031_1_gram351_right := by decide +kernel

private def box27031_1_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram351_left.bind (run row27031Orientation.signs 6 0xa497a940a497a9409072a470))).map Grid.toRows)
private def box27031_1_gram352_run0 : Option (Grid 12) := box27031_1_gram352_run0Rows.map Grid.ofRows
private theorem box27031_1_gram352_run0_eq : (box27031_1_gram351_left.bind (run row27031Orientation.signs 6 0xa497a940a497a9409072a470)) = box27031_1_gram352_run0 := by decide +kernel

private theorem box27031_1_gram352_run : box27031_1_gram351_left.bind (run row27031Orientation.signs 6 0xa497a940a497a9409072a470) = box27031_1_gram352_run0 :=
  box27031_1_gram352_run0_eq

def box27031_1_gram352 : Tree 12 := .close 6 0xa497a940a497a9409072a470
private theorem box27031_1_gram352_checked : box27031_1_gram352.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram351_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram352_run (by decide +kernel)

private theorem box27031_1_gram353_run : box27031_1_gram351_right.bind (run row27031Orientation.signs 0 0x0) = box27031_1_gram351_right :=
  run_from_zero row27031Orientation.signs 0 box27031_1_gram351_right

private def box27031_1_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram351_right 0 0 0 10 (58314231517802) false).map Grid.toRows)
private def box27031_1_gram353_left : Option (Grid 12) := box27031_1_gram353_leftRows.map Grid.ofRows
private theorem box27031_1_gram353_left_eq : splitChild? row27031Orientation.signs box27031_1_gram351_right 0 0 0 10 (58314231517802) false = box27031_1_gram353_left := by decide +kernel

private def box27031_1_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram351_right 0 0 0 10 (58314231517802) true).map Grid.toRows)
private def box27031_1_gram353_right : Option (Grid 12) := box27031_1_gram353_rightRows.map Grid.ofRows
private theorem box27031_1_gram353_right_eq : splitChild? row27031Orientation.signs box27031_1_gram351_right 0 0 0 10 (58314231517802) true = box27031_1_gram353_right := by decide +kernel

private def box27031_1_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram353_left.bind (run row27031Orientation.signs 32 0xa05454a0a450541050a4a451a140541050a4a451a140541050a4a451a140541050a4a451a140541050a4541050a4a451a140541050a454a1a451a140a451a140a4515041a14054a1a470a140))).map Grid.toRows)
private def box27031_1_gram354_run0 : Option (Grid 12) := box27031_1_gram354_run0Rows.map Grid.ofRows
private theorem box27031_1_gram354_run0_eq : (box27031_1_gram353_left.bind (run row27031Orientation.signs 32 0xa05454a0a450541050a4a451a140541050a4a451a140541050a4a451a140541050a4a451a140541050a4541050a4a451a140541050a454a1a451a140a451a140a4515041a14054a1a470a140)) = box27031_1_gram354_run0 := by decide +kernel

private def box27031_1_gram354_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram354_run0.bind (run row27031Orientation.signs 6 0xa05454a0a450541050a4a451))).map Grid.toRows)
private def box27031_1_gram354_run32 : Option (Grid 12) := box27031_1_gram354_run32Rows.map Grid.ofRows
private theorem box27031_1_gram354_run32_eq : (box27031_1_gram354_run0.bind (run row27031Orientation.signs 6 0xa05454a0a450541050a4a451)) = box27031_1_gram354_run32 := by decide +kernel

private theorem box27031_1_gram354_run : box27031_1_gram353_left.bind (run row27031Orientation.signs 38 0xa05454a0a450541050a4a451a140541050a4a451a140541050a4a451a140541050a4a451a140541050a4541050a4a451a140541050a454a1a451a140a451a140a4515041a14054a1a470a140) = box27031_1_gram354_run32 :=
  run_from_eq row27031Orientation.signs 32 6 0xa05454a0a450541050a4a451a140541050a4a451a140541050a4a451a140541050a4a451a140541050a4541050a4a451a140541050a454a1a451a140a451a140a4515041a14054a1a470a140 box27031_1_gram354_run0_eq (box27031_1_gram354_run32_eq)

def box27031_1_gram354 : Tree 12 := .close 38 0xa05454a0a450541050a4a451a140541050a4a451a140541050a4a451a140541050a4a451a140541050a4541050a4a451a140541050a454a1a451a140a451a140a4515041a14054a1a470a140
private theorem box27031_1_gram354_checked : box27031_1_gram354.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram353_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram354_run (by decide +kernel)

private def box27031_1_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram353_right.bind (run row27031Orientation.signs 7 0x40a554a1a45154a0a470a140a130))).map Grid.toRows)
private def box27031_1_gram355_run0 : Option (Grid 12) := box27031_1_gram355_run0Rows.map Grid.ofRows
private theorem box27031_1_gram355_run0_eq : (box27031_1_gram353_right.bind (run row27031Orientation.signs 7 0x40a554a1a45154a0a470a140a130)) = box27031_1_gram355_run0 := by decide +kernel

private theorem box27031_1_gram355_run : box27031_1_gram353_right.bind (run row27031Orientation.signs 7 0x40a554a1a45154a0a470a140a130) = box27031_1_gram355_run0 :=
  box27031_1_gram355_run0_eq

def box27031_1_gram355 : Tree 12 := .close 7 0x40a554a1a45154a0a470a140a130
private theorem box27031_1_gram355_checked : box27031_1_gram355.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram353_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram355_run (by decide +kernel)

def box27031_1_gram353 : Tree 12 := .split 0 0x0 0 10 (58314231517802) box27031_1_gram354 box27031_1_gram355
private theorem box27031_1_gram353_checked : box27031_1_gram353.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram351_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram353_run box27031_1_gram353_left_eq box27031_1_gram353_right_eq box27031_1_gram354_checked box27031_1_gram355_checked

def box27031_1_gram351 : Tree 12 := .split 3 0x90419174a470 0 7 (49156979178909) box27031_1_gram352 box27031_1_gram353
private theorem box27031_1_gram351_checked : box27031_1_gram351.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram349_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram351_run box27031_1_gram351_left_eq box27031_1_gram351_right_eq box27031_1_gram352_checked box27031_1_gram353_checked

def box27031_1_gram349 : Tree 12 := .split 3 0x713073a0a430 4 7 (-157065249771695) box27031_1_gram350 box27031_1_gram351
private theorem box27031_1_gram349_checked : box27031_1_gram349.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram339_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram349_run box27031_1_gram349_left_eq box27031_1_gram349_right_eq box27031_1_gram350_checked box27031_1_gram351_checked

def box27031_1_gram339 : Tree 12 := .split 2 0x90727340 0 10 (34419596384149) box27031_1_gram340 box27031_1_gram349
private theorem box27031_1_gram339_checked : box27031_1_gram339.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram338_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram339_run box27031_1_gram339_left_eq box27031_1_gram339_right_eq box27031_1_gram340_checked box27031_1_gram349_checked

private theorem box27031_1_gram356_run : box27031_1_gram338_right.bind (run row27031Orientation.signs 0 0x0) = box27031_1_gram338_right :=
  run_from_zero row27031Orientation.signs 0 box27031_1_gram338_right

private def box27031_1_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram338_right 0 0 0 10 (34419596384149) false).map Grid.toRows)
private def box27031_1_gram356_left : Option (Grid 12) := box27031_1_gram356_leftRows.map Grid.ofRows
private theorem box27031_1_gram356_left_eq : splitChild? row27031Orientation.signs box27031_1_gram338_right 0 0 0 10 (34419596384149) false = box27031_1_gram356_left := by decide +kernel

private def box27031_1_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram338_right 0 0 0 10 (34419596384149) true).map Grid.toRows)
private def box27031_1_gram356_right : Option (Grid 12) := box27031_1_gram356_rightRows.map Grid.ofRows
private theorem box27031_1_gram356_right_eq : splitChild? row27031Orientation.signs box27031_1_gram338_right 0 0 0 10 (34419596384149) true = box27031_1_gram356_right := by decide +kernel

private def box27031_1_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram356_left.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_1_gram357_run0 : Option (Grid 12) := box27031_1_gram357_run0Rows.map Grid.ofRows
private theorem box27031_1_gram357_run0_eq : (box27031_1_gram356_left.bind (run row27031Orientation.signs 1 0xa430)) = box27031_1_gram357_run0 := by decide +kernel

private theorem box27031_1_gram357_run : box27031_1_gram356_left.bind (run row27031Orientation.signs 1 0xa430) = box27031_1_gram357_run0 :=
  box27031_1_gram357_run0_eq

private def box27031_1_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram357_run0 0 0 4 7 (-157065249771695) false).map Grid.toRows)
private def box27031_1_gram357_left : Option (Grid 12) := box27031_1_gram357_leftRows.map Grid.ofRows
private theorem box27031_1_gram357_left_eq : splitChild? row27031Orientation.signs box27031_1_gram357_run0 0 0 4 7 (-157065249771695) false = box27031_1_gram357_left := by decide +kernel

private def box27031_1_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram357_run0 0 0 4 7 (-157065249771695) true).map Grid.toRows)
private def box27031_1_gram357_right : Option (Grid 12) := box27031_1_gram357_rightRows.map Grid.ofRows
private theorem box27031_1_gram357_right_eq : splitChild? row27031Orientation.signs box27031_1_gram357_run0 0 0 4 7 (-157065249771695) true = box27031_1_gram357_right := by decide +kernel

private def box27031_1_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram357_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_1_gram358_run0 : Option (Grid 12) := box27031_1_gram358_run0Rows.map Grid.ofRows
private theorem box27031_1_gram358_run0_eq : (box27031_1_gram357_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_1_gram358_run0 := by decide +kernel

private theorem box27031_1_gram358_run : box27031_1_gram357_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_1_gram358_run0 :=
  box27031_1_gram358_run0_eq

private def box27031_1_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram358_run0 0 0 0 7 (117372370851143) false).map Grid.toRows)
private def box27031_1_gram358_left : Option (Grid 12) := box27031_1_gram358_leftRows.map Grid.ofRows
private theorem box27031_1_gram358_left_eq : splitChild? row27031Orientation.signs box27031_1_gram358_run0 0 0 0 7 (117372370851143) false = box27031_1_gram358_left := by decide +kernel

private def box27031_1_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram358_run0 0 0 0 7 (117372370851143) true).map Grid.toRows)
private def box27031_1_gram358_right : Option (Grid 12) := box27031_1_gram358_rightRows.map Grid.ofRows
private theorem box27031_1_gram358_right_eq : splitChild? row27031Orientation.signs box27031_1_gram358_run0 0 0 0 7 (117372370851143) true = box27031_1_gram358_right := by decide +kernel

private def box27031_1_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram358_left.bind (run row27031Orientation.signs 2 0x91749072))).map Grid.toRows)
private def box27031_1_gram359_run0 : Option (Grid 12) := box27031_1_gram359_run0Rows.map Grid.ofRows
private theorem box27031_1_gram359_run0_eq : (box27031_1_gram358_left.bind (run row27031Orientation.signs 2 0x91749072)) = box27031_1_gram359_run0 := by decide +kernel

private theorem box27031_1_gram359_run : box27031_1_gram358_left.bind (run row27031Orientation.signs 2 0x91749072) = box27031_1_gram359_run0 :=
  box27031_1_gram359_run0_eq

private def box27031_1_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram359_run0 0 0 0 10 (10524961250496) false).map Grid.toRows)
private def box27031_1_gram359_left : Option (Grid 12) := box27031_1_gram359_leftRows.map Grid.ofRows
private theorem box27031_1_gram359_left_eq : splitChild? row27031Orientation.signs box27031_1_gram359_run0 0 0 0 10 (10524961250496) false = box27031_1_gram359_left := by decide +kernel

private def box27031_1_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram359_run0 0 0 0 10 (10524961250496) true).map Grid.toRows)
private def box27031_1_gram359_right : Option (Grid 12) := box27031_1_gram359_rightRows.map Grid.ofRows
private theorem box27031_1_gram359_right_eq : splitChild? row27031Orientation.signs box27031_1_gram359_run0 0 0 0 10 (10524961250496) true = box27031_1_gram359_right := by decide +kernel

private def box27031_1_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram359_left.bind (run row27031Orientation.signs 2 0xa270a430))).map Grid.toRows)
private def box27031_1_gram360_run0 : Option (Grid 12) := box27031_1_gram360_run0Rows.map Grid.ofRows
private theorem box27031_1_gram360_run0_eq : (box27031_1_gram359_left.bind (run row27031Orientation.signs 2 0xa270a430)) = box27031_1_gram360_run0 := by decide +kernel

private theorem box27031_1_gram360_run : box27031_1_gram359_left.bind (run row27031Orientation.signs 2 0xa270a430) = box27031_1_gram360_run0 :=
  box27031_1_gram360_run0_eq

private def box27031_1_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram360_run0 0 0 4 7 (-180796002362037) false).map Grid.toRows)
private def box27031_1_gram360_left : Option (Grid 12) := box27031_1_gram360_leftRows.map Grid.ofRows
private theorem box27031_1_gram360_left_eq : splitChild? row27031Orientation.signs box27031_1_gram360_run0 0 0 4 7 (-180796002362037) false = box27031_1_gram360_left := by decide +kernel

private def box27031_1_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram360_run0 0 0 4 7 (-180796002362037) true).map Grid.toRows)
private def box27031_1_gram360_right : Option (Grid 12) := box27031_1_gram360_rightRows.map Grid.ofRows
private theorem box27031_1_gram360_right_eq : splitChild? row27031Orientation.signs box27031_1_gram360_run0 0 0 4 7 (-180796002362037) true = box27031_1_gram360_right := by decide +kernel

private def box27031_1_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram360_left.bind (run row27031Orientation.signs 8 0xa094a974907292a790a7a497a974a470))).map Grid.toRows)
private def box27031_1_gram361_run0 : Option (Grid 12) := box27031_1_gram361_run0Rows.map Grid.ofRows
private theorem box27031_1_gram361_run0_eq : (box27031_1_gram360_left.bind (run row27031Orientation.signs 8 0xa094a974907292a790a7a497a974a470)) = box27031_1_gram361_run0 := by decide +kernel

private theorem box27031_1_gram361_run : box27031_1_gram360_left.bind (run row27031Orientation.signs 8 0xa094a974907292a790a7a497a974a470) = box27031_1_gram361_run0 :=
  box27031_1_gram361_run0_eq

def box27031_1_gram361 : Tree 12 := .close 8 0xa094a974907292a790a7a497a974a470
private theorem box27031_1_gram361_checked : box27031_1_gram361.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram360_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram361_run (by decide +kernel)

private def box27031_1_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram360_right.bind (run row27031Orientation.signs 7 0xa970a92090a4a9749071a4707140))).map Grid.toRows)
private def box27031_1_gram362_run0 : Option (Grid 12) := box27031_1_gram362_run0Rows.map Grid.ofRows
private theorem box27031_1_gram362_run0_eq : (box27031_1_gram360_right.bind (run row27031Orientation.signs 7 0xa970a92090a4a9749071a4707140)) = box27031_1_gram362_run0 := by decide +kernel

private theorem box27031_1_gram362_run : box27031_1_gram360_right.bind (run row27031Orientation.signs 7 0xa970a92090a4a9749071a4707140) = box27031_1_gram362_run0 :=
  box27031_1_gram362_run0_eq

def box27031_1_gram362 : Tree 12 := .close 7 0xa970a92090a4a9749071a4707140
private theorem box27031_1_gram362_checked : box27031_1_gram362.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram360_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram362_run (by decide +kernel)

def box27031_1_gram360 : Tree 12 := .split 2 0xa270a430 4 7 (-180796002362037) box27031_1_gram361 box27031_1_gram362
private theorem box27031_1_gram360_checked : box27031_1_gram360.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram359_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram360_run box27031_1_gram360_left_eq box27031_1_gram360_right_eq box27031_1_gram361_checked box27031_1_gram362_checked

private def box27031_1_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram359_right.bind (run row27031Orientation.signs 6 0x90419174713073a0a270a430))).map Grid.toRows)
private def box27031_1_gram363_run0 : Option (Grid 12) := box27031_1_gram363_run0Rows.map Grid.ofRows
private theorem box27031_1_gram363_run0_eq : (box27031_1_gram359_right.bind (run row27031Orientation.signs 6 0x90419174713073a0a270a430)) = box27031_1_gram363_run0 := by decide +kernel

private theorem box27031_1_gram363_run : box27031_1_gram359_right.bind (run row27031Orientation.signs 6 0x90419174713073a0a270a430) = box27031_1_gram363_run0 :=
  box27031_1_gram363_run0_eq

private def box27031_1_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram363_run0 0 0 4 7 (-180796002362037) false).map Grid.toRows)
private def box27031_1_gram363_left : Option (Grid 12) := box27031_1_gram363_leftRows.map Grid.ofRows
private theorem box27031_1_gram363_left_eq : splitChild? row27031Orientation.signs box27031_1_gram363_run0 0 0 4 7 (-180796002362037) false = box27031_1_gram363_left := by decide +kernel

private def box27031_1_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram363_run0 0 0 4 7 (-180796002362037) true).map Grid.toRows)
private def box27031_1_gram363_right : Option (Grid 12) := box27031_1_gram363_rightRows.map Grid.ofRows
private theorem box27031_1_gram363_right_eq : splitChild? row27031Orientation.signs box27031_1_gram363_run0 0 0 4 7 (-180796002362037) true = box27031_1_gram363_right := by decide +kernel

private def box27031_1_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram363_left.bind (run row27031Orientation.signs 8 0x92a0a290a970a92092a790a4a974a470))).map Grid.toRows)
private def box27031_1_gram364_run0 : Option (Grid 12) := box27031_1_gram364_run0Rows.map Grid.ofRows
private theorem box27031_1_gram364_run0_eq : (box27031_1_gram363_left.bind (run row27031Orientation.signs 8 0x92a0a290a970a92092a790a4a974a470)) = box27031_1_gram364_run0 := by decide +kernel

private theorem box27031_1_gram364_run : box27031_1_gram363_left.bind (run row27031Orientation.signs 8 0x92a0a290a970a92092a790a4a974a470) = box27031_1_gram364_run0 :=
  box27031_1_gram364_run0_eq

def box27031_1_gram364 : Tree 12 := .close 8 0x92a0a290a970a92092a790a4a974a470
private theorem box27031_1_gram364_checked : box27031_1_gram364.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram363_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram364_run (by decide +kernel)

private def box27031_1_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram363_right.bind (run row27031Orientation.signs 6 0x907292a0a97090a4a974a470))).map Grid.toRows)
private def box27031_1_gram365_run0 : Option (Grid 12) := box27031_1_gram365_run0Rows.map Grid.ofRows
private theorem box27031_1_gram365_run0_eq : (box27031_1_gram363_right.bind (run row27031Orientation.signs 6 0x907292a0a97090a4a974a470)) = box27031_1_gram365_run0 := by decide +kernel

private theorem box27031_1_gram365_run : box27031_1_gram363_right.bind (run row27031Orientation.signs 6 0x907292a0a97090a4a974a470) = box27031_1_gram365_run0 :=
  box27031_1_gram365_run0_eq

def box27031_1_gram365 : Tree 12 := .close 6 0x907292a0a97090a4a974a470
private theorem box27031_1_gram365_checked : box27031_1_gram365.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram363_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram365_run (by decide +kernel)

def box27031_1_gram363 : Tree 12 := .split 6 0x90419174713073a0a270a430 4 7 (-180796002362037) box27031_1_gram364 box27031_1_gram365
private theorem box27031_1_gram363_checked : box27031_1_gram363.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram359_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram363_run box27031_1_gram363_left_eq box27031_1_gram363_right_eq box27031_1_gram364_checked box27031_1_gram365_checked

def box27031_1_gram359 : Tree 12 := .split 2 0x91749072 0 10 (10524961250496) box27031_1_gram360 box27031_1_gram363
private theorem box27031_1_gram359_checked : box27031_1_gram359.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram358_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram359_run box27031_1_gram359_left_eq box27031_1_gram359_right_eq box27031_1_gram360_checked box27031_1_gram363_checked

private def box27031_1_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram358_right.bind (run row27031Orientation.signs 3 0x90a7907270a2))).map Grid.toRows)
private def box27031_1_gram366_run0 : Option (Grid 12) := box27031_1_gram366_run0Rows.map Grid.ofRows
private theorem box27031_1_gram366_run0_eq : (box27031_1_gram358_right.bind (run row27031Orientation.signs 3 0x90a7907270a2)) = box27031_1_gram366_run0 := by decide +kernel

private theorem box27031_1_gram366_run : box27031_1_gram358_right.bind (run row27031Orientation.signs 3 0x90a7907270a2) = box27031_1_gram366_run0 :=
  box27031_1_gram366_run0_eq

private def box27031_1_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram366_run0 0 0 0 10 (10524961250496) false).map Grid.toRows)
private def box27031_1_gram366_left : Option (Grid 12) := box27031_1_gram366_leftRows.map Grid.ofRows
private theorem box27031_1_gram366_left_eq : splitChild? row27031Orientation.signs box27031_1_gram366_run0 0 0 0 10 (10524961250496) false = box27031_1_gram366_left := by decide +kernel

private def box27031_1_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram366_run0 0 0 0 10 (10524961250496) true).map Grid.toRows)
private def box27031_1_gram366_right : Option (Grid 12) := box27031_1_gram366_rightRows.map Grid.ofRows
private theorem box27031_1_gram366_right_eq : splitChild? row27031Orientation.signs box27031_1_gram366_run0 0 0 0 10 (10524961250496) true = box27031_1_gram366_right := by decide +kernel

private def box27031_1_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram366_left.bind (run row27031Orientation.signs 4 0xa27090a7a974a470))).map Grid.toRows)
private def box27031_1_gram367_run0 : Option (Grid 12) := box27031_1_gram367_run0Rows.map Grid.ofRows
private theorem box27031_1_gram367_run0_eq : (box27031_1_gram366_left.bind (run row27031Orientation.signs 4 0xa27090a7a974a470)) = box27031_1_gram367_run0 := by decide +kernel

private theorem box27031_1_gram367_run : box27031_1_gram366_left.bind (run row27031Orientation.signs 4 0xa27090a7a974a470) = box27031_1_gram367_run0 :=
  box27031_1_gram367_run0_eq

private def box27031_1_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram367_run0 0 0 4 7 (-180796002362037) false).map Grid.toRows)
private def box27031_1_gram367_left : Option (Grid 12) := box27031_1_gram367_leftRows.map Grid.ofRows
private theorem box27031_1_gram367_left_eq : splitChild? row27031Orientation.signs box27031_1_gram367_run0 0 0 4 7 (-180796002362037) false = box27031_1_gram367_left := by decide +kernel

private def box27031_1_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram367_run0 0 0 4 7 (-180796002362037) true).map Grid.toRows)
private def box27031_1_gram367_right : Option (Grid 12) := box27031_1_gram367_rightRows.map Grid.ofRows
private theorem box27031_1_gram367_right_eq : splitChild? row27031Orientation.signs box27031_1_gram367_run0 0 0 4 7 (-180796002362037) true = box27031_1_gram367_right := by decide +kernel

private def box27031_1_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram367_left.bind (run row27031Orientation.signs 6 0x907292a092a790a4a974a470))).map Grid.toRows)
private def box27031_1_gram368_run0 : Option (Grid 12) := box27031_1_gram368_run0Rows.map Grid.ofRows
private theorem box27031_1_gram368_run0_eq : (box27031_1_gram367_left.bind (run row27031Orientation.signs 6 0x907292a092a790a4a974a470)) = box27031_1_gram368_run0 := by decide +kernel

private theorem box27031_1_gram368_run : box27031_1_gram367_left.bind (run row27031Orientation.signs 6 0x907292a092a790a4a974a470) = box27031_1_gram368_run0 :=
  box27031_1_gram368_run0_eq

def box27031_1_gram368 : Tree 12 := .close 6 0x907292a092a790a4a974a470
private theorem box27031_1_gram368_checked : box27031_1_gram368.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram367_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram368_run (by decide +kernel)

private def box27031_1_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram367_right.bind (run row27031Orientation.signs 5 0x907292a092a790a4a974))).map Grid.toRows)
private def box27031_1_gram369_run0 : Option (Grid 12) := box27031_1_gram369_run0Rows.map Grid.ofRows
private theorem box27031_1_gram369_run0_eq : (box27031_1_gram367_right.bind (run row27031Orientation.signs 5 0x907292a092a790a4a974)) = box27031_1_gram369_run0 := by decide +kernel

private theorem box27031_1_gram369_run : box27031_1_gram367_right.bind (run row27031Orientation.signs 5 0x907292a092a790a4a974) = box27031_1_gram369_run0 :=
  box27031_1_gram369_run0_eq

def box27031_1_gram369 : Tree 12 := .close 5 0x907292a092a790a4a974
private theorem box27031_1_gram369_checked : box27031_1_gram369.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram367_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram369_run (by decide +kernel)

def box27031_1_gram367 : Tree 12 := .split 4 0xa27090a7a974a470 4 7 (-180796002362037) box27031_1_gram368 box27031_1_gram369
private theorem box27031_1_gram367_checked : box27031_1_gram367.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram366_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram367_run box27031_1_gram367_left_eq box27031_1_gram367_right_eq box27031_1_gram368_checked box27031_1_gram369_checked

private def box27031_1_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram366_right.bind (run row27031Orientation.signs 11 0x907292a0a970a27092a790a4a97470a2a470a270a430))).map Grid.toRows)
private def box27031_1_gram370_run0 : Option (Grid 12) := box27031_1_gram370_run0Rows.map Grid.ofRows
private theorem box27031_1_gram370_run0_eq : (box27031_1_gram366_right.bind (run row27031Orientation.signs 11 0x907292a0a970a27092a790a4a97470a2a470a270a430)) = box27031_1_gram370_run0 := by decide +kernel

private theorem box27031_1_gram370_run : box27031_1_gram366_right.bind (run row27031Orientation.signs 11 0x907292a0a970a27092a790a4a97470a2a470a270a430) = box27031_1_gram370_run0 :=
  box27031_1_gram370_run0_eq

def box27031_1_gram370 : Tree 12 := .close 11 0x907292a0a970a27092a790a4a97470a2a470a270a430
private theorem box27031_1_gram370_checked : box27031_1_gram370.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram366_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram370_run (by decide +kernel)

def box27031_1_gram366 : Tree 12 := .split 3 0x90a7907270a2 0 10 (10524961250496) box27031_1_gram367 box27031_1_gram370
private theorem box27031_1_gram366_checked : box27031_1_gram366.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram358_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram366_run box27031_1_gram366_left_eq box27031_1_gram366_right_eq box27031_1_gram367_checked box27031_1_gram370_checked

def box27031_1_gram358 : Tree 12 := .split 2 0xa4977194 0 7 (117372370851143) box27031_1_gram359 box27031_1_gram366
private theorem box27031_1_gram358_checked : box27031_1_gram358.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram357_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram358_run box27031_1_gram358_left_eq box27031_1_gram358_right_eq box27031_1_gram359_checked box27031_1_gram366_checked

private theorem box27031_1_gram371_run : box27031_1_gram357_right.bind (run row27031Orientation.signs 0 0x0) = box27031_1_gram357_right :=
  run_from_zero row27031Orientation.signs 0 box27031_1_gram357_right

private def box27031_1_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram357_right 0 0 0 7 (117372370851143) false).map Grid.toRows)
private def box27031_1_gram371_left : Option (Grid 12) := box27031_1_gram371_leftRows.map Grid.ofRows
private theorem box27031_1_gram371_left_eq : splitChild? row27031Orientation.signs box27031_1_gram357_right 0 0 0 7 (117372370851143) false = box27031_1_gram371_left := by decide +kernel

private def box27031_1_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram357_right 0 0 0 7 (117372370851143) true).map Grid.toRows)
private def box27031_1_gram371_right : Option (Grid 12) := box27031_1_gram371_rightRows.map Grid.ofRows
private theorem box27031_1_gram371_right_eq : splitChild? row27031Orientation.signs box27031_1_gram357_right 0 0 0 7 (117372370851143) true = box27031_1_gram371_right := by decide +kernel

private def box27031_1_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram371_left.bind (run row27031Orientation.signs 6 0x904191747140713073a07340))).map Grid.toRows)
private def box27031_1_gram372_run0 : Option (Grid 12) := box27031_1_gram372_run0Rows.map Grid.ofRows
private theorem box27031_1_gram372_run0_eq : (box27031_1_gram371_left.bind (run row27031Orientation.signs 6 0x904191747140713073a07340)) = box27031_1_gram372_run0 := by decide +kernel

private theorem box27031_1_gram372_run : box27031_1_gram371_left.bind (run row27031Orientation.signs 6 0x904191747140713073a07340) = box27031_1_gram372_run0 :=
  box27031_1_gram372_run0_eq

private def box27031_1_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram372_run0 0 0 0 10 (10524961250496) false).map Grid.toRows)
private def box27031_1_gram372_left : Option (Grid 12) := box27031_1_gram372_leftRows.map Grid.ofRows
private theorem box27031_1_gram372_left_eq : splitChild? row27031Orientation.signs box27031_1_gram372_run0 0 0 0 10 (10524961250496) false = box27031_1_gram372_left := by decide +kernel

private def box27031_1_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram372_run0 0 0 0 10 (10524961250496) true).map Grid.toRows)
private def box27031_1_gram372_right : Option (Grid 12) := box27031_1_gram372_rightRows.map Grid.ofRows
private theorem box27031_1_gram372_right_eq : splitChild? row27031Orientation.signs box27031_1_gram372_run0 0 0 0 10 (10524961250496) true = box27031_1_gram372_right := by decide +kernel

private def box27031_1_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram372_left.bind (run row27031Orientation.signs 8 0x429792a1a97121a0a14042a0a470a270))).map Grid.toRows)
private def box27031_1_gram373_run0 : Option (Grid 12) := box27031_1_gram373_run0Rows.map Grid.ofRows
private theorem box27031_1_gram373_run0_eq : (box27031_1_gram372_left.bind (run row27031Orientation.signs 8 0x429792a1a97121a0a14042a0a470a270)) = box27031_1_gram373_run0 := by decide +kernel

private theorem box27031_1_gram373_run : box27031_1_gram372_left.bind (run row27031Orientation.signs 8 0x429792a1a97121a0a14042a0a470a270) = box27031_1_gram373_run0 :=
  box27031_1_gram373_run0_eq

def box27031_1_gram373 : Tree 12 := .close 8 0x429792a1a97121a0a14042a0a470a270
private theorem box27031_1_gram373_checked : box27031_1_gram373.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram372_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram373_run (by decide +kernel)

private def box27031_1_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram372_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_1_gram374_run0 : Option (Grid 12) := box27031_1_gram374_run0Rows.map Grid.ofRows
private theorem box27031_1_gram374_run0_eq : (box27031_1_gram372_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_1_gram374_run0 := by decide +kernel

private theorem box27031_1_gram374_run : box27031_1_gram372_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_1_gram374_run0 :=
  box27031_1_gram374_run0_eq

private def box27031_1_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram374_run0 0 0 4 7 (-133334497181353) false).map Grid.toRows)
private def box27031_1_gram374_left : Option (Grid 12) := box27031_1_gram374_leftRows.map Grid.ofRows
private theorem box27031_1_gram374_left_eq : splitChild? row27031Orientation.signs box27031_1_gram374_run0 0 0 4 7 (-133334497181353) false = box27031_1_gram374_left := by decide +kernel

private def box27031_1_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram374_run0 0 0 4 7 (-133334497181353) true).map Grid.toRows)
private def box27031_1_gram374_right : Option (Grid 12) := box27031_1_gram374_rightRows.map Grid.ofRows
private theorem box27031_1_gram374_right_eq : splitChild? row27031Orientation.signs box27031_1_gram374_run0 0 0 4 7 (-133334497181353) true = box27031_1_gram374_right := by decide +kernel

private def box27031_1_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram374_left.bind (run row27031Orientation.signs 8 0x907292a0a970924090a4a97442a0a470))).map Grid.toRows)
private def box27031_1_gram375_run0 : Option (Grid 12) := box27031_1_gram375_run0Rows.map Grid.ofRows
private theorem box27031_1_gram375_run0_eq : (box27031_1_gram374_left.bind (run row27031Orientation.signs 8 0x907292a0a970924090a4a97442a0a470)) = box27031_1_gram375_run0 := by decide +kernel

private theorem box27031_1_gram375_run : box27031_1_gram374_left.bind (run row27031Orientation.signs 8 0x907292a0a970924090a4a97442a0a470) = box27031_1_gram375_run0 :=
  box27031_1_gram375_run0_eq

def box27031_1_gram375 : Tree 12 := .close 8 0x907292a0a970924090a4a97442a0a470
private theorem box27031_1_gram375_checked : box27031_1_gram375.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram374_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram375_run (by decide +kernel)

private def box27031_1_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram374_right.bind (run row27031Orientation.signs 6 0x907292a092a790a4a974a470))).map Grid.toRows)
private def box27031_1_gram376_run0 : Option (Grid 12) := box27031_1_gram376_run0Rows.map Grid.ofRows
private theorem box27031_1_gram376_run0_eq : (box27031_1_gram374_right.bind (run row27031Orientation.signs 6 0x907292a092a790a4a974a470)) = box27031_1_gram376_run0 := by decide +kernel

private theorem box27031_1_gram376_run : box27031_1_gram374_right.bind (run row27031Orientation.signs 6 0x907292a092a790a4a974a470) = box27031_1_gram376_run0 :=
  box27031_1_gram376_run0_eq

def box27031_1_gram376 : Tree 12 := .close 6 0x907292a092a790a4a974a470
private theorem box27031_1_gram376_checked : box27031_1_gram376.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram374_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram376_run (by decide +kernel)

def box27031_1_gram374 : Tree 12 := .split 1 0xa270 4 7 (-133334497181353) box27031_1_gram375 box27031_1_gram376
private theorem box27031_1_gram374_checked : box27031_1_gram374.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram372_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram374_run box27031_1_gram374_left_eq box27031_1_gram374_right_eq box27031_1_gram375_checked box27031_1_gram376_checked

def box27031_1_gram372 : Tree 12 := .split 6 0x904191747140713073a07340 0 10 (10524961250496) box27031_1_gram373 box27031_1_gram374
private theorem box27031_1_gram372_checked : box27031_1_gram372.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram371_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram372_run box27031_1_gram372_left_eq box27031_1_gram372_right_eq box27031_1_gram373_checked box27031_1_gram374_checked

private def box27031_1_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram371_right.bind (run row27031Orientation.signs 2 0x70a27340))).map Grid.toRows)
private def box27031_1_gram377_run0 : Option (Grid 12) := box27031_1_gram377_run0Rows.map Grid.ofRows
private theorem box27031_1_gram377_run0_eq : (box27031_1_gram371_right.bind (run row27031Orientation.signs 2 0x70a27340)) = box27031_1_gram377_run0 := by decide +kernel

private theorem box27031_1_gram377_run : box27031_1_gram371_right.bind (run row27031Orientation.signs 2 0x70a27340) = box27031_1_gram377_run0 :=
  box27031_1_gram377_run0_eq

private def box27031_1_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram377_run0 0 0 0 10 (10524961250496) false).map Grid.toRows)
private def box27031_1_gram377_left : Option (Grid 12) := box27031_1_gram377_leftRows.map Grid.ofRows
private theorem box27031_1_gram377_left_eq : splitChild? row27031Orientation.signs box27031_1_gram377_run0 0 0 0 10 (10524961250496) false = box27031_1_gram377_left := by decide +kernel

private def box27031_1_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram377_run0 0 0 0 10 (10524961250496) true).map Grid.toRows)
private def box27031_1_gram377_right : Option (Grid 12) := box27031_1_gram377_rightRows.map Grid.ofRows
private theorem box27031_1_gram377_right_eq : splitChild? row27031Orientation.signs box27031_1_gram377_run0 0 0 0 10 (10524961250496) true = box27031_1_gram377_right := by decide +kernel

private def box27031_1_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram377_left.bind (run row27031Orientation.signs 2 0x70a2a270))).map Grid.toRows)
private def box27031_1_gram378_run0 : Option (Grid 12) := box27031_1_gram378_run0Rows.map Grid.ofRows
private theorem box27031_1_gram378_run0_eq : (box27031_1_gram377_left.bind (run row27031Orientation.signs 2 0x70a2a270)) = box27031_1_gram378_run0 := by decide +kernel

private theorem box27031_1_gram378_run : box27031_1_gram377_left.bind (run row27031Orientation.signs 2 0x70a2a270) = box27031_1_gram378_run0 :=
  box27031_1_gram378_run0_eq

private def box27031_1_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram378_run0 0 0 4 7 (-133334497181353) false).map Grid.toRows)
private def box27031_1_gram378_left : Option (Grid 12) := box27031_1_gram378_leftRows.map Grid.ofRows
private theorem box27031_1_gram378_left_eq : splitChild? row27031Orientation.signs box27031_1_gram378_run0 0 0 4 7 (-133334497181353) false = box27031_1_gram378_left := by decide +kernel

private def box27031_1_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram378_run0 0 0 4 7 (-133334497181353) true).map Grid.toRows)
private def box27031_1_gram378_right : Option (Grid 12) := box27031_1_gram378_rightRows.map Grid.ofRows
private theorem box27031_1_gram378_right_eq : splitChild? row27031Orientation.signs box27031_1_gram378_run0 0 0 4 7 (-133334497181353) true = box27031_1_gram378_right := by decide +kernel

private def box27031_1_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram378_left.bind (run row27031Orientation.signs 6 0xa0949074907292a7a974a470))).map Grid.toRows)
private def box27031_1_gram379_run0 : Option (Grid 12) := box27031_1_gram379_run0Rows.map Grid.ofRows
private theorem box27031_1_gram379_run0_eq : (box27031_1_gram378_left.bind (run row27031Orientation.signs 6 0xa0949074907292a7a974a470)) = box27031_1_gram379_run0 := by decide +kernel

private theorem box27031_1_gram379_run : box27031_1_gram378_left.bind (run row27031Orientation.signs 6 0xa0949074907292a7a974a470) = box27031_1_gram379_run0 :=
  box27031_1_gram379_run0_eq

def box27031_1_gram379 : Tree 12 := .close 6 0xa0949074907292a7a974a470
private theorem box27031_1_gram379_checked : box27031_1_gram379.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram378_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram379_run (by decide +kernel)

private def box27031_1_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram378_right.bind (run row27031Orientation.signs 5 0x74204297927442a0a470))).map Grid.toRows)
private def box27031_1_gram380_run0 : Option (Grid 12) := box27031_1_gram380_run0Rows.map Grid.ofRows
private theorem box27031_1_gram380_run0_eq : (box27031_1_gram378_right.bind (run row27031Orientation.signs 5 0x74204297927442a0a470)) = box27031_1_gram380_run0 := by decide +kernel

private theorem box27031_1_gram380_run : box27031_1_gram378_right.bind (run row27031Orientation.signs 5 0x74204297927442a0a470) = box27031_1_gram380_run0 :=
  box27031_1_gram380_run0_eq

def box27031_1_gram380 : Tree 12 := .close 5 0x74204297927442a0a470
private theorem box27031_1_gram380_checked : box27031_1_gram380.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram378_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram380_run (by decide +kernel)

def box27031_1_gram378 : Tree 12 := .split 2 0x70a2a270 4 7 (-133334497181353) box27031_1_gram379 box27031_1_gram380
private theorem box27031_1_gram378_checked : box27031_1_gram378.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram377_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram378_run box27031_1_gram378_left_eq box27031_1_gram378_right_eq box27031_1_gram379_checked box27031_1_gram380_checked

private def box27031_1_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram377_right.bind (run row27031Orientation.signs 20 0x709490749072923190313270213090719341917470a2a270327073407140713070a273a032a0a270))).map Grid.toRows)
private def box27031_1_gram381_run0 : Option (Grid 12) := box27031_1_gram381_run0Rows.map Grid.ofRows
private theorem box27031_1_gram381_run0_eq : (box27031_1_gram377_right.bind (run row27031Orientation.signs 20 0x709490749072923190313270213090719341917470a2a270327073407140713070a273a032a0a270)) = box27031_1_gram381_run0 := by decide +kernel

private theorem box27031_1_gram381_run : box27031_1_gram377_right.bind (run row27031Orientation.signs 20 0x709490749072923190313270213090719341917470a2a270327073407140713070a273a032a0a270) = box27031_1_gram381_run0 :=
  box27031_1_gram381_run0_eq

def box27031_1_gram381 : Tree 12 := .close 20 0x709490749072923190313270213090719341917470a2a270327073407140713070a273a032a0a270
private theorem box27031_1_gram381_checked : box27031_1_gram381.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram377_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram381_run (by decide +kernel)

def box27031_1_gram377 : Tree 12 := .split 2 0x70a27340 0 10 (10524961250496) box27031_1_gram378 box27031_1_gram381
private theorem box27031_1_gram377_checked : box27031_1_gram377.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram371_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram377_run box27031_1_gram377_left_eq box27031_1_gram377_right_eq box27031_1_gram378_checked box27031_1_gram381_checked

def box27031_1_gram371 : Tree 12 := .split 0 0x0 0 7 (117372370851143) box27031_1_gram372 box27031_1_gram377
private theorem box27031_1_gram371_checked : box27031_1_gram371.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram357_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram371_run box27031_1_gram371_left_eq box27031_1_gram371_right_eq box27031_1_gram372_checked box27031_1_gram377_checked

def box27031_1_gram357 : Tree 12 := .split 1 0xa430 4 7 (-157065249771695) box27031_1_gram358 box27031_1_gram371
private theorem box27031_1_gram357_checked : box27031_1_gram357.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram356_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram357_run box27031_1_gram357_left_eq box27031_1_gram357_right_eq box27031_1_gram358_checked box27031_1_gram371_checked

private def box27031_1_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram356_right.bind (run row27031Orientation.signs 12 0x80a370a2a270a340713070a2a270734070a273a0a430a230))).map Grid.toRows)
private def box27031_1_gram382_run0 : Option (Grid 12) := box27031_1_gram382_run0Rows.map Grid.ofRows
private theorem box27031_1_gram382_run0_eq : (box27031_1_gram356_right.bind (run row27031Orientation.signs 12 0x80a370a2a270a340713070a2a270734070a273a0a430a230)) = box27031_1_gram382_run0 := by decide +kernel

private theorem box27031_1_gram382_run : box27031_1_gram356_right.bind (run row27031Orientation.signs 12 0x80a370a2a270a340713070a2a270734070a273a0a430a230) = box27031_1_gram382_run0 :=
  box27031_1_gram382_run0_eq

private def box27031_1_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram382_run0 0 0 4 7 (-157065249771695) false).map Grid.toRows)
private def box27031_1_gram382_left : Option (Grid 12) := box27031_1_gram382_leftRows.map Grid.ofRows
private theorem box27031_1_gram382_left_eq : splitChild? row27031Orientation.signs box27031_1_gram382_run0 0 0 4 7 (-157065249771695) false = box27031_1_gram382_left := by decide +kernel

private def box27031_1_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram382_run0 0 0 4 7 (-157065249771695) true).map Grid.toRows)
private def box27031_1_gram382_right : Option (Grid 12) := box27031_1_gram382_rightRows.map Grid.ofRows
private theorem box27031_1_gram382_right_eq : splitChild? row27031Orientation.signs box27031_1_gram382_run0 0 0 4 7 (-157065249771695) true = box27031_1_gram382_right := by decide +kernel

private def box27031_1_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram382_left.bind (run row27031Orientation.signs 32 0x4321324021402130429792a3a27393a042a032a03270a34090a4a974a05470a2a450541050a4a2733270a4507340541050a470a254a1a140a130a2734231a340213090a7a974a470427032707340))).map Grid.toRows)
private def box27031_1_gram383_run0 : Option (Grid 12) := box27031_1_gram383_run0Rows.map Grid.ofRows
private theorem box27031_1_gram383_run0_eq : (box27031_1_gram382_left.bind (run row27031Orientation.signs 32 0x4321324021402130429792a3a27393a042a032a03270a34090a4a974a05470a2a450541050a4a2733270a4507340541050a470a254a1a140a130a2734231a340213090a7a974a470427032707340)) = box27031_1_gram383_run0 := by decide +kernel

private def box27031_1_gram383_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram383_run0.bind (run row27031Orientation.signs 7 0x4321324021402130429792a3a273))).map Grid.toRows)
private def box27031_1_gram383_run32 : Option (Grid 12) := box27031_1_gram383_run32Rows.map Grid.ofRows
private theorem box27031_1_gram383_run32_eq : (box27031_1_gram383_run0.bind (run row27031Orientation.signs 7 0x4321324021402130429792a3a273)) = box27031_1_gram383_run32 := by decide +kernel

private theorem box27031_1_gram383_run : box27031_1_gram382_left.bind (run row27031Orientation.signs 39 0x4321324021402130429792a3a27393a042a032a03270a34090a4a974a05470a2a450541050a4a2733270a4507340541050a470a254a1a140a130a2734231a340213090a7a974a470427032707340) = box27031_1_gram383_run32 :=
  run_from_eq row27031Orientation.signs 32 7 0x4321324021402130429792a3a27393a042a032a03270a34090a4a974a05470a2a450541050a4a2733270a4507340541050a470a254a1a140a130a2734231a340213090a7a974a470427032707340 box27031_1_gram383_run0_eq (box27031_1_gram383_run32_eq)

def box27031_1_gram383 : Tree 12 := .close 39 0x4321324021402130429792a3a27393a042a032a03270a34090a4a974a05470a2a450541050a4a2733270a4507340541050a470a254a1a140a130a2734231a340213090a7a974a470427032707340
private theorem box27031_1_gram383_checked : box27031_1_gram383.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram382_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram383_run (by decide +kernel)

private def box27031_1_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram382_right.bind (run row27031Orientation.signs 2 0x91747140))).map Grid.toRows)
private def box27031_1_gram384_run0 : Option (Grid 12) := box27031_1_gram384_run0Rows.map Grid.ofRows
private theorem box27031_1_gram384_run0_eq : (box27031_1_gram382_right.bind (run row27031Orientation.signs 2 0x91747140)) = box27031_1_gram384_run0 := by decide +kernel

private theorem box27031_1_gram384_run : box27031_1_gram382_right.bind (run row27031Orientation.signs 2 0x91747140) = box27031_1_gram384_run0 :=
  box27031_1_gram384_run0_eq

private def box27031_1_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram384_run0 0 0 0 7 (107541025905901) false).map Grid.toRows)
private def box27031_1_gram384_left : Option (Grid 12) := box27031_1_gram384_leftRows.map Grid.ofRows
private theorem box27031_1_gram384_left_eq : splitChild? row27031Orientation.signs box27031_1_gram384_run0 0 0 0 7 (107541025905901) false = box27031_1_gram384_left := by decide +kernel

private def box27031_1_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram384_run0 0 0 0 7 (107541025905901) true).map Grid.toRows)
private def box27031_1_gram384_right : Option (Grid 12) := box27031_1_gram384_rightRows.map Grid.ofRows
private theorem box27031_1_gram384_right_eq : splitChild? row27031Orientation.signs box27031_1_gram384_run0 0 0 0 7 (107541025905901) true = box27031_1_gram384_right := by decide +kernel

private def box27031_1_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram384_left.bind (run row27031Orientation.signs 1 0x9041))).map Grid.toRows)
private def box27031_1_gram385_run0 : Option (Grid 12) := box27031_1_gram385_run0Rows.map Grid.ofRows
private theorem box27031_1_gram385_run0_eq : (box27031_1_gram384_left.bind (run row27031Orientation.signs 1 0x9041)) = box27031_1_gram385_run0 := by decide +kernel

private theorem box27031_1_gram385_run : box27031_1_gram384_left.bind (run row27031Orientation.signs 1 0x9041) = box27031_1_gram385_run0 :=
  box27031_1_gram385_run0_eq

private def box27031_1_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram385_run0 0 0 0 10 (58314231517802) false).map Grid.toRows)
private def box27031_1_gram385_left : Option (Grid 12) := box27031_1_gram385_leftRows.map Grid.ofRows
private theorem box27031_1_gram385_left_eq : splitChild? row27031Orientation.signs box27031_1_gram385_run0 0 0 0 10 (58314231517802) false = box27031_1_gram385_left := by decide +kernel

private def box27031_1_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram385_run0 0 0 0 10 (58314231517802) true).map Grid.toRows)
private def box27031_1_gram385_right : Option (Grid 12) := box27031_1_gram385_rightRows.map Grid.ofRows
private theorem box27031_1_gram385_right_eq : splitChild? row27031Orientation.signs box27031_1_gram385_run0 0 0 0 10 (58314231517802) true = box27031_1_gram385_right := by decide +kernel

private def box27031_1_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram385_left.bind (run row27031Orientation.signs 11 0xa974a94242a0a497a9404297907292a7a974a470a270))).map Grid.toRows)
private def box27031_1_gram386_run0 : Option (Grid 12) := box27031_1_gram386_run0Rows.map Grid.ofRows
private theorem box27031_1_gram386_run0_eq : (box27031_1_gram385_left.bind (run row27031Orientation.signs 11 0xa974a94242a0a497a9404297907292a7a974a470a270)) = box27031_1_gram386_run0 := by decide +kernel

private theorem box27031_1_gram386_run : box27031_1_gram385_left.bind (run row27031Orientation.signs 11 0xa974a94242a0a497a9404297907292a7a974a470a270) = box27031_1_gram386_run0 :=
  box27031_1_gram386_run0_eq

def box27031_1_gram386 : Tree 12 := .close 11 0xa974a94242a0a497a9404297907292a7a974a470a270
private theorem box27031_1_gram386_checked : box27031_1_gram386.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram385_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram386_run (by decide +kernel)

private def box27031_1_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram385_right.bind (run row27031Orientation.signs 8 0x9074907292a790a4a974a470a270a430))).map Grid.toRows)
private def box27031_1_gram387_run0 : Option (Grid 12) := box27031_1_gram387_run0Rows.map Grid.ofRows
private theorem box27031_1_gram387_run0_eq : (box27031_1_gram385_right.bind (run row27031Orientation.signs 8 0x9074907292a790a4a974a470a270a430)) = box27031_1_gram387_run0 := by decide +kernel

private theorem box27031_1_gram387_run : box27031_1_gram385_right.bind (run row27031Orientation.signs 8 0x9074907292a790a4a974a470a270a430) = box27031_1_gram387_run0 :=
  box27031_1_gram387_run0_eq

def box27031_1_gram387 : Tree 12 := .close 8 0x9074907292a790a4a974a470a270a430
private theorem box27031_1_gram387_checked : box27031_1_gram387.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram385_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram387_run (by decide +kernel)

def box27031_1_gram385 : Tree 12 := .split 1 0x9041 0 10 (58314231517802) box27031_1_gram386 box27031_1_gram387
private theorem box27031_1_gram385_checked : box27031_1_gram385.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram384_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram385_run box27031_1_gram385_left_eq box27031_1_gram385_right_eq box27031_1_gram386_checked box27031_1_gram387_checked

private def box27031_1_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram384_right.bind (run row27031Orientation.signs 17 0x907470a29072928198a082a021a0a270a13090a4a97470a2a0729071a470a2707140))).map Grid.toRows)
private def box27031_1_gram388_run0 : Option (Grid 12) := box27031_1_gram388_run0Rows.map Grid.ofRows
private theorem box27031_1_gram388_run0_eq : (box27031_1_gram384_right.bind (run row27031Orientation.signs 17 0x907470a29072928198a082a021a0a270a13090a4a97470a2a0729071a470a2707140)) = box27031_1_gram388_run0 := by decide +kernel

private theorem box27031_1_gram388_run : box27031_1_gram384_right.bind (run row27031Orientation.signs 17 0x907470a29072928198a082a021a0a270a13090a4a97470a2a0729071a470a2707140) = box27031_1_gram388_run0 :=
  box27031_1_gram388_run0_eq

def box27031_1_gram388 : Tree 12 := .close 17 0x907470a29072928198a082a021a0a270a13090a4a97470a2a0729071a470a2707140
private theorem box27031_1_gram388_checked : box27031_1_gram388.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram384_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram388_run (by decide +kernel)

def box27031_1_gram384 : Tree 12 := .split 2 0x91747140 0 7 (107541025905901) box27031_1_gram385 box27031_1_gram388
private theorem box27031_1_gram384_checked : box27031_1_gram384.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram382_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram384_run box27031_1_gram384_left_eq box27031_1_gram384_right_eq box27031_1_gram385_checked box27031_1_gram388_checked

def box27031_1_gram382 : Tree 12 := .split 12 0x80a370a2a270a340713070a2a270734070a273a0a430a230 4 7 (-157065249771695) box27031_1_gram383 box27031_1_gram384
private theorem box27031_1_gram382_checked : box27031_1_gram382.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram356_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram382_run box27031_1_gram382_left_eq box27031_1_gram382_right_eq box27031_1_gram383_checked box27031_1_gram384_checked

def box27031_1_gram356 : Tree 12 := .split 0 0x0 0 10 (34419596384149) box27031_1_gram357 box27031_1_gram382
private theorem box27031_1_gram356_checked : box27031_1_gram356.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram338_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram356_run box27031_1_gram356_left_eq box27031_1_gram356_right_eq box27031_1_gram357_checked box27031_1_gram382_checked

def box27031_1_gram338 : Tree 12 := .split 1 0xa497 0 7 (83633224128178) box27031_1_gram339 box27031_1_gram356
private theorem box27031_1_gram338_checked : box27031_1_gram338.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram337_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram338_run box27031_1_gram338_left_eq box27031_1_gram338_right_eq box27031_1_gram339_checked box27031_1_gram356_checked

private theorem box27031_1_gram389_run : box27031_1_gram337_right.bind (run row27031Orientation.signs 0 0x0) = box27031_1_gram337_right :=
  run_from_zero row27031Orientation.signs 0 box27031_1_gram337_right

private def box27031_1_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram337_right 0 0 0 7 (83633224128178) false).map Grid.toRows)
private def box27031_1_gram389_left : Option (Grid 12) := box27031_1_gram389_leftRows.map Grid.ofRows
private theorem box27031_1_gram389_left_eq : splitChild? row27031Orientation.signs box27031_1_gram337_right 0 0 0 7 (83633224128178) false = box27031_1_gram389_left := by decide +kernel

private def box27031_1_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram337_right 0 0 0 7 (83633224128178) true).map Grid.toRows)
private def box27031_1_gram389_right : Option (Grid 12) := box27031_1_gram389_rightRows.map Grid.ofRows
private theorem box27031_1_gram389_right_eq : splitChild? row27031Orientation.signs box27031_1_gram337_right 0 0 0 7 (83633224128178) true = box27031_1_gram389_right := by decide +kernel

private def box27031_1_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram389_left.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_1_gram390_run0 : Option (Grid 12) := box27031_1_gram390_run0Rows.map Grid.ofRows
private theorem box27031_1_gram390_run0_eq : (box27031_1_gram389_left.bind (run row27031Orientation.signs 1 0x7340)) = box27031_1_gram390_run0 := by decide +kernel

private theorem box27031_1_gram390_run : box27031_1_gram389_left.bind (run row27031Orientation.signs 1 0x7340) = box27031_1_gram390_run0 :=
  box27031_1_gram390_run0_eq

private def box27031_1_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram390_run0 0 0 0 10 (34419596384149) false).map Grid.toRows)
private def box27031_1_gram390_left : Option (Grid 12) := box27031_1_gram390_leftRows.map Grid.ofRows
private theorem box27031_1_gram390_left_eq : splitChild? row27031Orientation.signs box27031_1_gram390_run0 0 0 0 10 (34419596384149) false = box27031_1_gram390_left := by decide +kernel

private def box27031_1_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram390_run0 0 0 0 10 (34419596384149) true).map Grid.toRows)
private def box27031_1_gram390_right : Option (Grid 12) := box27031_1_gram390_rightRows.map Grid.ofRows
private theorem box27031_1_gram390_right_eq : splitChild? row27031Orientation.signs box27031_1_gram390_run0 0 0 0 10 (34419596384149) true = box27031_1_gram390_right := by decide +kernel

private def box27031_1_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram390_left.bind (run row27031Orientation.signs 3 0x87a080a3a430))).map Grid.toRows)
private def box27031_1_gram391_run0 : Option (Grid 12) := box27031_1_gram391_run0Rows.map Grid.ofRows
private theorem box27031_1_gram391_run0_eq : (box27031_1_gram390_left.bind (run row27031Orientation.signs 3 0x87a080a3a430)) = box27031_1_gram391_run0 := by decide +kernel

private theorem box27031_1_gram391_run : box27031_1_gram390_left.bind (run row27031Orientation.signs 3 0x87a080a3a430) = box27031_1_gram391_run0 :=
  box27031_1_gram391_run0_eq

private def box27031_1_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram391_run0 0 0 4 7 (-62142239410325) false).map Grid.toRows)
private def box27031_1_gram391_left : Option (Grid 12) := box27031_1_gram391_leftRows.map Grid.ofRows
private theorem box27031_1_gram391_left_eq : splitChild? row27031Orientation.signs box27031_1_gram391_run0 0 0 4 7 (-62142239410325) false = box27031_1_gram391_left := by decide +kernel

private def box27031_1_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram391_run0 0 0 4 7 (-62142239410325) true).map Grid.toRows)
private def box27031_1_gram391_right : Option (Grid 12) := box27031_1_gram391_rightRows.map Grid.ofRows
private theorem box27031_1_gram391_right_eq : splitChild? row27031Orientation.signs box27031_1_gram391_run0 0 0 4 7 (-62142239410325) true = box27031_1_gram391_right := by decide +kernel

private def box27031_1_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram391_left.bind (run row27031Orientation.signs 10 0x40a8804384a0804384a0847080a3a340a497a470))).map Grid.toRows)
private def box27031_1_gram392_run0 : Option (Grid 12) := box27031_1_gram392_run0Rows.map Grid.ofRows
private theorem box27031_1_gram392_run0_eq : (box27031_1_gram391_left.bind (run row27031Orientation.signs 10 0x40a8804384a0804384a0847080a3a340a497a470)) = box27031_1_gram392_run0 := by decide +kernel

private theorem box27031_1_gram392_run : box27031_1_gram391_left.bind (run row27031Orientation.signs 10 0x40a8804384a0804384a0847080a3a340a497a470) = box27031_1_gram392_run0 :=
  box27031_1_gram392_run0_eq

def box27031_1_gram392 : Tree 12 := .close 10 0x40a8804384a0804384a0847080a3a340a497a470
private theorem box27031_1_gram392_checked : box27031_1_gram392.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram391_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram392_run (by decide +kernel)

private def box27031_1_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram391_right.bind (run row27031Orientation.signs 5 0x807487a0804384708740))).map Grid.toRows)
private def box27031_1_gram393_run0 : Option (Grid 12) := box27031_1_gram393_run0Rows.map Grid.ofRows
private theorem box27031_1_gram393_run0_eq : (box27031_1_gram391_right.bind (run row27031Orientation.signs 5 0x807487a0804384708740)) = box27031_1_gram393_run0 := by decide +kernel

private theorem box27031_1_gram393_run : box27031_1_gram391_right.bind (run row27031Orientation.signs 5 0x807487a0804384708740) = box27031_1_gram393_run0 :=
  box27031_1_gram393_run0_eq

def box27031_1_gram393 : Tree 12 := .close 5 0x807487a0804384708740
private theorem box27031_1_gram393_checked : box27031_1_gram393.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram391_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram393_run (by decide +kernel)

def box27031_1_gram391 : Tree 12 := .split 3 0x87a080a3a430 4 7 (-62142239410325) box27031_1_gram392 box27031_1_gram393
private theorem box27031_1_gram391_checked : box27031_1_gram391.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram390_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram391_run box27031_1_gram391_left_eq box27031_1_gram391_right_eq box27031_1_gram392_checked box27031_1_gram393_checked

private def box27031_1_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram390_right.bind (run row27031Orientation.signs 8 0x80a3a32032102130713073a032a0a430))).map Grid.toRows)
private def box27031_1_gram394_run0 : Option (Grid 12) := box27031_1_gram394_run0Rows.map Grid.ofRows
private theorem box27031_1_gram394_run0_eq : (box27031_1_gram390_right.bind (run row27031Orientation.signs 8 0x80a3a32032102130713073a032a0a430)) = box27031_1_gram394_run0 := by decide +kernel

private theorem box27031_1_gram394_run : box27031_1_gram390_right.bind (run row27031Orientation.signs 8 0x80a3a32032102130713073a032a0a430) = box27031_1_gram394_run0 :=
  box27031_1_gram394_run0_eq

private def box27031_1_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram394_run0 0 0 4 7 (-62142239410325) false).map Grid.toRows)
private def box27031_1_gram394_left : Option (Grid 12) := box27031_1_gram394_leftRows.map Grid.ofRows
private theorem box27031_1_gram394_left_eq : splitChild? row27031Orientation.signs box27031_1_gram394_run0 0 0 4 7 (-62142239410325) false = box27031_1_gram394_left := by decide +kernel

private def box27031_1_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram394_run0 0 0 4 7 (-62142239410325) true).map Grid.toRows)
private def box27031_1_gram394_right : Option (Grid 12) := box27031_1_gram394_rightRows.map Grid.ofRows
private theorem box27031_1_gram394_right_eq : splitChild? row27031Orientation.signs box27031_1_gram394_run0 0 0 4 7 (-62142239410325) true = box27031_1_gram394_right := by decide +kernel

private def box27031_1_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram394_left.bind (run row27031Orientation.signs 2 0x73417140))).map Grid.toRows)
private def box27031_1_gram395_run0 : Option (Grid 12) := box27031_1_gram395_run0Rows.map Grid.ofRows
private theorem box27031_1_gram395_run0_eq : (box27031_1_gram394_left.bind (run row27031Orientation.signs 2 0x73417140)) = box27031_1_gram395_run0 := by decide +kernel

private theorem box27031_1_gram395_run : box27031_1_gram394_left.bind (run row27031Orientation.signs 2 0x73417140) = box27031_1_gram395_run0 :=
  box27031_1_gram395_run0_eq

private def box27031_1_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram395_run0 0 0 0 7 (49156979178909) false).map Grid.toRows)
private def box27031_1_gram395_left : Option (Grid 12) := box27031_1_gram395_leftRows.map Grid.ofRows
private theorem box27031_1_gram395_left_eq : splitChild? row27031Orientation.signs box27031_1_gram395_run0 0 0 0 7 (49156979178909) false = box27031_1_gram395_left := by decide +kernel

private def box27031_1_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram395_run0 0 0 0 7 (49156979178909) true).map Grid.toRows)
private def box27031_1_gram395_right : Option (Grid 12) := box27031_1_gram395_rightRows.map Grid.ofRows
private theorem box27031_1_gram395_right_eq : splitChild? row27031Orientation.signs box27031_1_gram395_run0 0 0 0 7 (49156979178909) true = box27031_1_gram395_right := by decide +kernel

private def box27031_1_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram395_left.bind (run row27031Orientation.signs 10 0x3240321042979274423121303210213032707340))).map Grid.toRows)
private def box27031_1_gram396_run0 : Option (Grid 12) := box27031_1_gram396_run0Rows.map Grid.ofRows
private theorem box27031_1_gram396_run0_eq : (box27031_1_gram395_left.bind (run row27031Orientation.signs 10 0x3240321042979274423121303210213032707340)) = box27031_1_gram396_run0 := by decide +kernel

private theorem box27031_1_gram396_run : box27031_1_gram395_left.bind (run row27031Orientation.signs 10 0x3240321042979274423121303210213032707340) = box27031_1_gram396_run0 :=
  box27031_1_gram396_run0_eq

def box27031_1_gram396 : Tree 12 := .close 10 0x3240321042979274423121303210213032707340
private theorem box27031_1_gram396_checked : box27031_1_gram396.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram395_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram396_run (by decide +kernel)

private def box27031_1_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram395_right.bind (run row27031Orientation.signs 17 0x4231a4512130a1203210502121303210213032102130321021309174327073407140))).map Grid.toRows)
private def box27031_1_gram397_run0 : Option (Grid 12) := box27031_1_gram397_run0Rows.map Grid.ofRows
private theorem box27031_1_gram397_run0_eq : (box27031_1_gram395_right.bind (run row27031Orientation.signs 17 0x4231a4512130a1203210502121303210213032102130321021309174327073407140)) = box27031_1_gram397_run0 := by decide +kernel

private theorem box27031_1_gram397_run : box27031_1_gram395_right.bind (run row27031Orientation.signs 17 0x4231a4512130a1203210502121303210213032102130321021309174327073407140) = box27031_1_gram397_run0 :=
  box27031_1_gram397_run0_eq

private def box27031_1_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram397_run0 0 0 0 10 (58314231517802) false).map Grid.toRows)
private def box27031_1_gram397_left : Option (Grid 12) := box27031_1_gram397_leftRows.map Grid.ofRows
private theorem box27031_1_gram397_left_eq : splitChild? row27031Orientation.signs box27031_1_gram397_run0 0 0 0 10 (58314231517802) false = box27031_1_gram397_left := by decide +kernel

private def box27031_1_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram397_run0 0 0 0 10 (58314231517802) true).map Grid.toRows)
private def box27031_1_gram397_right : Option (Grid 12) := box27031_1_gram397_rightRows.map Grid.ofRows
private theorem box27031_1_gram397_right_eq : splitChild? row27031Orientation.signs box27031_1_gram397_run0 0 0 0 10 (58314231517802) true = box27031_1_gram397_right := by decide +kernel

private def box27031_1_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram397_left.bind (run row27031Orientation.signs 11 0x429792a1423121407420429792a1a140a974a470a270))).map Grid.toRows)
private def box27031_1_gram398_run0 : Option (Grid 12) := box27031_1_gram398_run0Rows.map Grid.ofRows
private theorem box27031_1_gram398_run0_eq : (box27031_1_gram397_left.bind (run row27031Orientation.signs 11 0x429792a1423121407420429792a1a140a974a470a270)) = box27031_1_gram398_run0 := by decide +kernel

private theorem box27031_1_gram398_run : box27031_1_gram397_left.bind (run row27031Orientation.signs 11 0x429792a1423121407420429792a1a140a974a470a270) = box27031_1_gram398_run0 :=
  box27031_1_gram398_run0_eq

def box27031_1_gram398 : Tree 12 := .close 11 0x429792a1423121407420429792a1a140a974a470a270
private theorem box27031_1_gram398_checked : box27031_1_gram398.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram397_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram398_run (by decide +kernel)

private def box27031_1_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram397_right.bind (run row27031Orientation.signs 8 0xa05454a1a45154a0a140a451a470a120))).map Grid.toRows)
private def box27031_1_gram399_run0 : Option (Grid 12) := box27031_1_gram399_run0Rows.map Grid.ofRows
private theorem box27031_1_gram399_run0_eq : (box27031_1_gram397_right.bind (run row27031Orientation.signs 8 0xa05454a1a45154a0a140a451a470a120)) = box27031_1_gram399_run0 := by decide +kernel

private theorem box27031_1_gram399_run : box27031_1_gram397_right.bind (run row27031Orientation.signs 8 0xa05454a1a45154a0a140a451a470a120) = box27031_1_gram399_run0 :=
  box27031_1_gram399_run0_eq

def box27031_1_gram399 : Tree 12 := .close 8 0xa05454a1a45154a0a140a451a470a120
private theorem box27031_1_gram399_checked : box27031_1_gram399.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram397_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram399_run (by decide +kernel)

def box27031_1_gram397 : Tree 12 := .split 17 0x4231a4512130a1203210502121303210213032102130321021309174327073407140 0 10 (58314231517802) box27031_1_gram398 box27031_1_gram399
private theorem box27031_1_gram397_checked : box27031_1_gram397.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram395_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram397_run box27031_1_gram397_left_eq box27031_1_gram397_right_eq box27031_1_gram398_checked box27031_1_gram399_checked

def box27031_1_gram395 : Tree 12 := .split 2 0x73417140 0 7 (49156979178909) box27031_1_gram396 box27031_1_gram397
private theorem box27031_1_gram395_checked : box27031_1_gram395.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram394_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram395_run box27031_1_gram395_left_eq box27031_1_gram395_right_eq box27031_1_gram396_checked box27031_1_gram397_checked

private def box27031_1_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram394_right.bind (run row27031Orientation.signs 32 0x934093209310321090729041923132707340214070a49143a45193414231a18021403210914380439341423184a0a4802140914380439341423184a02140321091438043a4519341423184a02140a120321091438043a45193414231847087402130a120321091438043934190318470874021303210914390438043934184708740213091438043934184703270874073404297917480437341a470847087407140))).map Grid.toRows)
private def box27031_1_gram400_run0 : Option (Grid 12) := box27031_1_gram400_run0Rows.map Grid.ofRows
private theorem box27031_1_gram400_run0_eq : (box27031_1_gram394_right.bind (run row27031Orientation.signs 32 0x934093209310321090729041923132707340214070a49143a45193414231a18021403210914380439341423184a0a4802140914380439341423184a02140321091438043a4519341423184a02140a120321091438043a45193414231847087402130a120321091438043934190318470874021303210914390438043934184708740213091438043934184703270874073404297917480437341a470847087407140)) = box27031_1_gram400_run0 := by decide +kernel

private def box27031_1_gram400_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram400_run0.bind (run row27031Orientation.signs 32 0x934093209310321090729041923132707340214070a49143a45193414231a18021403210914380439341423184a0a4802140914380439341423184a02140321091438043a4519341423184a02140a120321091438043a45193414231847087402130))).map Grid.toRows)
private def box27031_1_gram400_run32 : Option (Grid 12) := box27031_1_gram400_run32Rows.map Grid.ofRows
private theorem box27031_1_gram400_run32_eq : (box27031_1_gram400_run0.bind (run row27031Orientation.signs 32 0x934093209310321090729041923132707340214070a49143a45193414231a18021403210914380439341423184a0a4802140914380439341423184a02140321091438043a4519341423184a02140a120321091438043a45193414231847087402130)) = box27031_1_gram400_run32 := by decide +kernel

private def box27031_1_gram400_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram400_run32.bind (run row27031Orientation.signs 17 0x934093209310321090729041923132707340214070a49143a45193414231a1802140))).map Grid.toRows)
private def box27031_1_gram400_run64 : Option (Grid 12) := box27031_1_gram400_run64Rows.map Grid.ofRows
private theorem box27031_1_gram400_run64_eq : (box27031_1_gram400_run32.bind (run row27031Orientation.signs 17 0x934093209310321090729041923132707340214070a49143a45193414231a1802140)) = box27031_1_gram400_run64 := by decide +kernel

private theorem box27031_1_gram400_run : box27031_1_gram394_right.bind (run row27031Orientation.signs 81 0x934093209310321090729041923132707340214070a49143a45193414231a18021403210914380439341423184a0a4802140914380439341423184a02140321091438043a4519341423184a02140a120321091438043a45193414231847087402130a120321091438043934190318470874021303210914390438043934184708740213091438043934184703270874073404297917480437341a470847087407140) = box27031_1_gram400_run64 :=
  run_from_eq row27031Orientation.signs 32 49 0x934093209310321090729041923132707340214070a49143a45193414231a18021403210914380439341423184a0a4802140914380439341423184a02140321091438043a4519341423184a02140a120321091438043a45193414231847087402130a120321091438043934190318470874021303210914390438043934184708740213091438043934184703270874073404297917480437341a470847087407140 box27031_1_gram400_run0_eq (run_from_eq row27031Orientation.signs 32 17 0x934093209310321090729041923132707340214070a49143a45193414231a18021403210914380439341423184a0a4802140914380439341423184a02140321091438043a4519341423184a02140a120321091438043a45193414231847087402130 box27031_1_gram400_run32_eq (box27031_1_gram400_run64_eq))

def box27031_1_gram400 : Tree 12 := .close 81 0x934093209310321090729041923132707340214070a49143a45193414231a18021403210914380439341423184a0a4802140914380439341423184a02140321091438043a4519341423184a02140a120321091438043a45193414231847087402130a120321091438043934190318470874021303210914390438043934184708740213091438043934184703270874073404297917480437341a470847087407140
private theorem box27031_1_gram400_checked : box27031_1_gram400.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram394_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram400_run (by decide +kernel)

def box27031_1_gram394 : Tree 12 := .split 8 0x80a3a32032102130713073a032a0a430 4 7 (-62142239410325) box27031_1_gram395 box27031_1_gram400
private theorem box27031_1_gram394_checked : box27031_1_gram394.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram390_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram394_run box27031_1_gram394_left_eq box27031_1_gram394_right_eq box27031_1_gram395_checked box27031_1_gram400_checked

def box27031_1_gram390 : Tree 12 := .split 1 0x7340 0 10 (34419596384149) box27031_1_gram391 box27031_1_gram394
private theorem box27031_1_gram390_checked : box27031_1_gram390.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram389_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram390_run box27031_1_gram390_left_eq box27031_1_gram390_right_eq box27031_1_gram391_checked box27031_1_gram394_checked

private theorem box27031_1_gram401_run : box27031_1_gram389_right.bind (run row27031Orientation.signs 0 0x0) = box27031_1_gram389_right :=
  run_from_zero row27031Orientation.signs 0 box27031_1_gram389_right

private def box27031_1_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram389_right 0 0 0 10 (34419596384149) false).map Grid.toRows)
private def box27031_1_gram401_left : Option (Grid 12) := box27031_1_gram401_leftRows.map Grid.ofRows
private theorem box27031_1_gram401_left_eq : splitChild? row27031Orientation.signs box27031_1_gram389_right 0 0 0 10 (34419596384149) false = box27031_1_gram401_left := by decide +kernel

private def box27031_1_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram389_right 0 0 0 10 (34419596384149) true).map Grid.toRows)
private def box27031_1_gram401_right : Option (Grid 12) := box27031_1_gram401_rightRows.map Grid.ofRows
private theorem box27031_1_gram401_right_eq : splitChild? row27031Orientation.signs box27031_1_gram389_right 0 0 0 10 (34419596384149) true = box27031_1_gram401_right := by decide +kernel

private def box27031_1_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram401_left.bind (run row27031Orientation.signs 8 0x70a2a2707340712080a370a2a430a310))).map Grid.toRows)
private def box27031_1_gram402_run0 : Option (Grid 12) := box27031_1_gram402_run0Rows.map Grid.ofRows
private theorem box27031_1_gram402_run0_eq : (box27031_1_gram401_left.bind (run row27031Orientation.signs 8 0x70a2a2707340712080a370a2a430a310)) = box27031_1_gram402_run0 := by decide +kernel

private theorem box27031_1_gram402_run : box27031_1_gram401_left.bind (run row27031Orientation.signs 8 0x70a2a2707340712080a370a2a430a310) = box27031_1_gram402_run0 :=
  box27031_1_gram402_run0_eq

private def box27031_1_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram402_run0 0 0 4 7 (-62142239410325) false).map Grid.toRows)
private def box27031_1_gram402_left : Option (Grid 12) := box27031_1_gram402_leftRows.map Grid.ofRows
private theorem box27031_1_gram402_left_eq : splitChild? row27031Orientation.signs box27031_1_gram402_run0 0 0 4 7 (-62142239410325) false = box27031_1_gram402_left := by decide +kernel

private def box27031_1_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram402_run0 0 0 4 7 (-62142239410325) true).map Grid.toRows)
private def box27031_1_gram402_right : Option (Grid 12) := box27031_1_gram402_rightRows.map Grid.ofRows
private theorem box27031_1_gram402_right_eq : splitChild? row27031Orientation.signs box27031_1_gram402_run0 0 0 4 7 (-62142239410325) true = box27031_1_gram402_right := by decide +kernel

private def box27031_1_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram402_left.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_1_gram403_run0 : Option (Grid 12) := box27031_1_gram403_run0Rows.map Grid.ofRows
private theorem box27031_1_gram403_run0_eq : (box27031_1_gram402_left.bind (run row27031Orientation.signs 1 0x4297)) = box27031_1_gram403_run0 := by decide +kernel

private theorem box27031_1_gram403_run : box27031_1_gram402_left.bind (run row27031Orientation.signs 1 0x4297) = box27031_1_gram403_run0 :=
  box27031_1_gram403_run0_eq

private def box27031_1_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram403_run0 0 0 0 7 (117372370851143) false).map Grid.toRows)
private def box27031_1_gram403_left : Option (Grid 12) := box27031_1_gram403_leftRows.map Grid.ofRows
private theorem box27031_1_gram403_left_eq : splitChild? row27031Orientation.signs box27031_1_gram403_run0 0 0 0 7 (117372370851143) false = box27031_1_gram403_left := by decide +kernel

private def box27031_1_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram403_run0 0 0 0 7 (117372370851143) true).map Grid.toRows)
private def box27031_1_gram403_right : Option (Grid 12) := box27031_1_gram403_rightRows.map Grid.ofRows
private theorem box27031_1_gram403_right_eq : splitChild? row27031Orientation.signs box27031_1_gram403_run0 0 0 0 7 (117372370851143) true = box27031_1_gram403_right := by decide +kernel

private def box27031_1_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram403_left.bind (run row27031Orientation.signs 11 0x4297927474204297927442979274427042a0a470a270))).map Grid.toRows)
private def box27031_1_gram404_run0 : Option (Grid 12) := box27031_1_gram404_run0Rows.map Grid.ofRows
private theorem box27031_1_gram404_run0_eq : (box27031_1_gram403_left.bind (run row27031Orientation.signs 11 0x4297927474204297927442979274427042a0a470a270)) = box27031_1_gram404_run0 := by decide +kernel

private theorem box27031_1_gram404_run : box27031_1_gram403_left.bind (run row27031Orientation.signs 11 0x4297927474204297927442979274427042a0a470a270) = box27031_1_gram404_run0 :=
  box27031_1_gram404_run0_eq

def box27031_1_gram404 : Tree 12 := .close 11 0x4297927474204297927442979274427042a0a470a270
private theorem box27031_1_gram404_checked : box27031_1_gram404.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram403_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram404_run (by decide +kernel)

private def box27031_1_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram403_right.bind (run row27031Orientation.signs 13 0x7420429792744270423142302130327073417140713073a07340))).map Grid.toRows)
private def box27031_1_gram405_run0 : Option (Grid 12) := box27031_1_gram405_run0Rows.map Grid.ofRows
private theorem box27031_1_gram405_run0_eq : (box27031_1_gram403_right.bind (run row27031Orientation.signs 13 0x7420429792744270423142302130327073417140713073a07340)) = box27031_1_gram405_run0 := by decide +kernel

private theorem box27031_1_gram405_run : box27031_1_gram403_right.bind (run row27031Orientation.signs 13 0x7420429792744270423142302130327073417140713073a07340) = box27031_1_gram405_run0 :=
  box27031_1_gram405_run0_eq

def box27031_1_gram405 : Tree 12 := .close 13 0x7420429792744270423142302130327073417140713073a07340
private theorem box27031_1_gram405_checked : box27031_1_gram405.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram403_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram405_run (by decide +kernel)

def box27031_1_gram403 : Tree 12 := .split 1 0x4297 0 7 (117372370851143) box27031_1_gram404 box27031_1_gram405
private theorem box27031_1_gram403_checked : box27031_1_gram403.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram402_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram403_run box27031_1_gram403_left_eq box27031_1_gram403_right_eq box27031_1_gram404_checked box27031_1_gram405_checked

private def box27031_1_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram402_right.bind (run row27031Orientation.signs 8 0x73417140713073417130429773417140))).map Grid.toRows)
private def box27031_1_gram406_run0 : Option (Grid 12) := box27031_1_gram406_run0Rows.map Grid.ofRows
private theorem box27031_1_gram406_run0_eq : (box27031_1_gram402_right.bind (run row27031Orientation.signs 8 0x73417140713073417130429773417140)) = box27031_1_gram406_run0 := by decide +kernel

private theorem box27031_1_gram406_run : box27031_1_gram402_right.bind (run row27031Orientation.signs 8 0x73417140713073417130429773417140) = box27031_1_gram406_run0 :=
  box27031_1_gram406_run0_eq

private def box27031_1_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram406_run0 0 0 0 7 (117372370851143) false).map Grid.toRows)
private def box27031_1_gram406_left : Option (Grid 12) := box27031_1_gram406_leftRows.map Grid.ofRows
private theorem box27031_1_gram406_left_eq : splitChild? row27031Orientation.signs box27031_1_gram406_run0 0 0 0 7 (117372370851143) false = box27031_1_gram406_left := by decide +kernel

private def box27031_1_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram406_run0 0 0 0 7 (117372370851143) true).map Grid.toRows)
private def box27031_1_gram406_right : Option (Grid 12) := box27031_1_gram406_rightRows.map Grid.ofRows
private theorem box27031_1_gram406_right_eq : splitChild? row27031Orientation.signs box27031_1_gram406_run0 0 0 0 7 (117372370851143) true = box27031_1_gram406_right := by decide +kernel

private def box27031_1_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram406_left.bind (run row27031Orientation.signs 14 0x40a8a483804384a0a47084708740a430a48380738471a37073407140))).map Grid.toRows)
private def box27031_1_gram407_run0 : Option (Grid 12) := box27031_1_gram407_run0Rows.map Grid.ofRows
private theorem box27031_1_gram407_run0_eq : (box27031_1_gram406_left.bind (run row27031Orientation.signs 14 0x40a8a483804384a0a47084708740a430a48380738471a37073407140)) = box27031_1_gram407_run0 := by decide +kernel

private theorem box27031_1_gram407_run : box27031_1_gram406_left.bind (run row27031Orientation.signs 14 0x40a8a483804384a0a47084708740a430a48380738471a37073407140) = box27031_1_gram407_run0 :=
  box27031_1_gram407_run0_eq

def box27031_1_gram407 : Tree 12 := .close 14 0x40a8a483804384a0a47084708740a430a48380738471a37073407140
private theorem box27031_1_gram407_checked : box27031_1_gram407.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram406_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram407_run (by decide +kernel)

private def box27031_1_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram406_right.bind (run row27031Orientation.signs 9 0x42102130804370a28471a270327073407140))).map Grid.toRows)
private def box27031_1_gram408_run0 : Option (Grid 12) := box27031_1_gram408_run0Rows.map Grid.ofRows
private theorem box27031_1_gram408_run0_eq : (box27031_1_gram406_right.bind (run row27031Orientation.signs 9 0x42102130804370a28471a270327073407140)) = box27031_1_gram408_run0 := by decide +kernel

private theorem box27031_1_gram408_run : box27031_1_gram406_right.bind (run row27031Orientation.signs 9 0x42102130804370a28471a270327073407140) = box27031_1_gram408_run0 :=
  box27031_1_gram408_run0_eq

private def box27031_1_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram408_run0 0 0 0 10 (10524961250496) false).map Grid.toRows)
private def box27031_1_gram408_left : Option (Grid 12) := box27031_1_gram408_leftRows.map Grid.ofRows
private theorem box27031_1_gram408_left_eq : splitChild? row27031Orientation.signs box27031_1_gram408_run0 0 0 0 10 (10524961250496) false = box27031_1_gram408_left := by decide +kernel

private def box27031_1_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram408_run0 0 0 0 10 (10524961250496) true).map Grid.toRows)
private def box27031_1_gram408_right : Option (Grid 12) := box27031_1_gram408_rightRows.map Grid.ofRows
private theorem box27031_1_gram408_right_eq : splitChild? row27031Orientation.signs box27031_1_gram408_run0 0 0 0 10 (10524961250496) true = box27031_1_gram408_right := by decide +kernel

private def box27031_1_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram408_left.bind (run row27031Orientation.signs 23 0x8074704287a074a042a0a48074204297804384a0a470a4307420a4838043847187a042a0a370a270a430a410a310))).map Grid.toRows)
private def box27031_1_gram409_run0 : Option (Grid 12) := box27031_1_gram409_run0Rows.map Grid.ofRows
private theorem box27031_1_gram409_run0_eq : (box27031_1_gram408_left.bind (run row27031Orientation.signs 23 0x8074704287a074a042a0a48074204297804384a0a470a4307420a4838043847187a042a0a370a270a430a410a310)) = box27031_1_gram409_run0 := by decide +kernel

private theorem box27031_1_gram409_run : box27031_1_gram408_left.bind (run row27031Orientation.signs 23 0x8074704287a074a042a0a48074204297804384a0a470a4307420a4838043847187a042a0a370a270a430a410a310) = box27031_1_gram409_run0 :=
  box27031_1_gram409_run0_eq

def box27031_1_gram409 : Tree 12 := .close 23 0x8074704287a074a042a0a48074204297804384a0a470a4307420a4838043847187a042a0a370a270a430a410a310
private theorem box27031_1_gram409_checked : box27031_1_gram409.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram408_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram409_run (by decide +kernel)

private def box27031_1_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram408_right.bind (run row27031Orientation.signs 19 0x3194917221a0a180a270a140714074209274804370a284a042a0a470a270807370a2a270a430))).map Grid.toRows)
private def box27031_1_gram410_run0 : Option (Grid 12) := box27031_1_gram410_run0Rows.map Grid.ofRows
private theorem box27031_1_gram410_run0_eq : (box27031_1_gram408_right.bind (run row27031Orientation.signs 19 0x3194917221a0a180a270a140714074209274804370a284a042a0a470a270807370a2a270a430)) = box27031_1_gram410_run0 := by decide +kernel

private theorem box27031_1_gram410_run : box27031_1_gram408_right.bind (run row27031Orientation.signs 19 0x3194917221a0a180a270a140714074209274804370a284a042a0a470a270807370a2a270a430) = box27031_1_gram410_run0 :=
  box27031_1_gram410_run0_eq

def box27031_1_gram410 : Tree 12 := .close 19 0x3194917221a0a180a270a140714074209274804370a284a042a0a470a270807370a2a270a430
private theorem box27031_1_gram410_checked : box27031_1_gram410.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram408_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram410_run (by decide +kernel)

def box27031_1_gram408 : Tree 12 := .split 9 0x42102130804370a28471a270327073407140 0 10 (10524961250496) box27031_1_gram409 box27031_1_gram410
private theorem box27031_1_gram408_checked : box27031_1_gram408.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram406_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram408_run box27031_1_gram408_left_eq box27031_1_gram408_right_eq box27031_1_gram409_checked box27031_1_gram410_checked

def box27031_1_gram406 : Tree 12 := .split 8 0x73417140713073417130429773417140 0 7 (117372370851143) box27031_1_gram407 box27031_1_gram408
private theorem box27031_1_gram406_checked : box27031_1_gram406.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram402_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram406_run box27031_1_gram406_left_eq box27031_1_gram406_right_eq box27031_1_gram407_checked box27031_1_gram408_checked

def box27031_1_gram402 : Tree 12 := .split 8 0x70a2a2707340712080a370a2a430a310 4 7 (-62142239410325) box27031_1_gram403 box27031_1_gram406
private theorem box27031_1_gram402_checked : box27031_1_gram402.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram401_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram402_run box27031_1_gram402_left_eq box27031_1_gram402_right_eq box27031_1_gram403_checked box27031_1_gram406_checked

private def box27031_1_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram401_right.bind (run row27031Orientation.signs 7 0x70a2a270713070a273a0a430a230))).map Grid.toRows)
private def box27031_1_gram411_run0 : Option (Grid 12) := box27031_1_gram411_run0Rows.map Grid.ofRows
private theorem box27031_1_gram411_run0_eq : (box27031_1_gram401_right.bind (run row27031Orientation.signs 7 0x70a2a270713070a273a0a430a230)) = box27031_1_gram411_run0 := by decide +kernel

private theorem box27031_1_gram411_run : box27031_1_gram401_right.bind (run row27031Orientation.signs 7 0x70a2a270713070a273a0a430a230) = box27031_1_gram411_run0 :=
  box27031_1_gram411_run0_eq

private def box27031_1_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram411_run0 0 0 4 7 (-62142239410325) false).map Grid.toRows)
private def box27031_1_gram411_left : Option (Grid 12) := box27031_1_gram411_leftRows.map Grid.ofRows
private theorem box27031_1_gram411_left_eq : splitChild? row27031Orientation.signs box27031_1_gram411_run0 0 0 4 7 (-62142239410325) false = box27031_1_gram411_left := by decide +kernel

private def box27031_1_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram411_run0 0 0 4 7 (-62142239410325) true).map Grid.toRows)
private def box27031_1_gram411_right : Option (Grid 12) := box27031_1_gram411_rightRows.map Grid.ofRows
private theorem box27031_1_gram411_right_eq : splitChild? row27031Orientation.signs box27031_1_gram411_run0 0 0 4 7 (-62142239410325) true = box27031_1_gram411_right := by decide +kernel

private def box27031_1_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram411_left.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_1_gram412_run0 : Option (Grid 12) := box27031_1_gram412_run0Rows.map Grid.ofRows
private theorem box27031_1_gram412_run0_eq : (box27031_1_gram411_left.bind (run row27031Orientation.signs 1 0x4297)) = box27031_1_gram412_run0 := by decide +kernel

private theorem box27031_1_gram412_run : box27031_1_gram411_left.bind (run row27031Orientation.signs 1 0x4297) = box27031_1_gram412_run0 :=
  box27031_1_gram412_run0_eq

private def box27031_1_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram412_run0 0 0 0 7 (107541025905901) false).map Grid.toRows)
private def box27031_1_gram412_left : Option (Grid 12) := box27031_1_gram412_leftRows.map Grid.ofRows
private theorem box27031_1_gram412_left_eq : splitChild? row27031Orientation.signs box27031_1_gram412_run0 0 0 0 7 (107541025905901) false = box27031_1_gram412_left := by decide +kernel

private def box27031_1_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram412_run0 0 0 0 7 (107541025905901) true).map Grid.toRows)
private def box27031_1_gram412_right : Option (Grid 12) := box27031_1_gram412_rightRows.map Grid.ofRows
private theorem box27031_1_gram412_right_eq : splitChild? row27031Orientation.signs box27031_1_gram412_run0 0 0 0 7 (107541025905901) true = box27031_1_gram412_right := by decide +kernel

private def box27031_1_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram412_left.bind (run row27031Orientation.signs 14 0xa094a97490749072a470742042979274427042314230213032707340))).map Grid.toRows)
private def box27031_1_gram413_run0 : Option (Grid 12) := box27031_1_gram413_run0Rows.map Grid.ofRows
private theorem box27031_1_gram413_run0_eq : (box27031_1_gram412_left.bind (run row27031Orientation.signs 14 0xa094a97490749072a470742042979274427042314230213032707340)) = box27031_1_gram413_run0 := by decide +kernel

private theorem box27031_1_gram413_run : box27031_1_gram412_left.bind (run row27031Orientation.signs 14 0xa094a97490749072a470742042979274427042314230213032707340) = box27031_1_gram413_run0 :=
  box27031_1_gram413_run0_eq

def box27031_1_gram413 : Tree 12 := .close 14 0xa094a97490749072a470742042979274427042314230213032707340
private theorem box27031_1_gram413_checked : box27031_1_gram413.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram412_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram413_run (by decide +kernel)

private def box27031_1_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram412_right.bind (run row27031Orientation.signs 7 0x74204297927442a0a470a270a072))).map Grid.toRows)
private def box27031_1_gram414_run0 : Option (Grid 12) := box27031_1_gram414_run0Rows.map Grid.ofRows
private theorem box27031_1_gram414_run0_eq : (box27031_1_gram412_right.bind (run row27031Orientation.signs 7 0x74204297927442a0a470a270a072)) = box27031_1_gram414_run0 := by decide +kernel

private theorem box27031_1_gram414_run : box27031_1_gram412_right.bind (run row27031Orientation.signs 7 0x74204297927442a0a470a270a072) = box27031_1_gram414_run0 :=
  box27031_1_gram414_run0_eq

def box27031_1_gram414 : Tree 12 := .close 7 0x74204297927442a0a470a270a072
private theorem box27031_1_gram414_checked : box27031_1_gram414.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram412_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram414_run (by decide +kernel)

def box27031_1_gram412 : Tree 12 := .split 1 0x4297 0 7 (107541025905901) box27031_1_gram413 box27031_1_gram414
private theorem box27031_1_gram412_checked : box27031_1_gram412.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram411_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram412_run box27031_1_gram412_left_eq box27031_1_gram412_right_eq box27031_1_gram413_checked box27031_1_gram414_checked

private def box27031_1_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram411_right.bind (run row27031Orientation.signs 11 0x21304210321021303210213032707340429773417140))).map Grid.toRows)
private def box27031_1_gram415_run0 : Option (Grid 12) := box27031_1_gram415_run0Rows.map Grid.ofRows
private theorem box27031_1_gram415_run0_eq : (box27031_1_gram411_right.bind (run row27031Orientation.signs 11 0x21304210321021303210213032707340429773417140)) = box27031_1_gram415_run0 := by decide +kernel

private theorem box27031_1_gram415_run : box27031_1_gram411_right.bind (run row27031Orientation.signs 11 0x21304210321021303210213032707340429773417140) = box27031_1_gram415_run0 :=
  box27031_1_gram415_run0_eq

private def box27031_1_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram415_run0 0 0 0 7 (107541025905901) false).map Grid.toRows)
private def box27031_1_gram415_left : Option (Grid 12) := box27031_1_gram415_leftRows.map Grid.ofRows
private theorem box27031_1_gram415_left_eq : splitChild? row27031Orientation.signs box27031_1_gram415_run0 0 0 0 7 (107541025905901) false = box27031_1_gram415_left := by decide +kernel

private def box27031_1_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram415_run0 0 0 0 7 (107541025905901) true).map Grid.toRows)
private def box27031_1_gram415_right : Option (Grid 12) := box27031_1_gram415_rightRows.map Grid.ofRows
private theorem box27031_1_gram415_right_eq : splitChild? row27031Orientation.signs box27031_1_gram415_run0 0 0 0 7 (107541025905901) true = box27031_1_gram415_right := by decide +kernel

private def box27031_1_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram415_left.bind (run row27031Orientation.signs 12 0x319491722130321092744270213091744231327073407140))).map Grid.toRows)
private def box27031_1_gram416_run0 : Option (Grid 12) := box27031_1_gram416_run0Rows.map Grid.ofRows
private theorem box27031_1_gram416_run0_eq : (box27031_1_gram415_left.bind (run row27031Orientation.signs 12 0x319491722130321092744270213091744231327073407140)) = box27031_1_gram416_run0 := by decide +kernel

private theorem box27031_1_gram416_run : box27031_1_gram415_left.bind (run row27031Orientation.signs 12 0x319491722130321092744270213091744231327073407140) = box27031_1_gram416_run0 :=
  box27031_1_gram416_run0_eq

def box27031_1_gram416 : Tree 12 := .close 12 0x319491722130321092744270213091744231327073407140
private theorem box27031_1_gram416_checked : box27031_1_gram416.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram415_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram416_run (by decide +kernel)

private def box27031_1_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram415_right.bind (run row27031Orientation.signs 12 0x319491727140214021303210927442702130423132707340))).map Grid.toRows)
private def box27031_1_gram417_run0 : Option (Grid 12) := box27031_1_gram417_run0Rows.map Grid.ofRows
private theorem box27031_1_gram417_run0_eq : (box27031_1_gram415_right.bind (run row27031Orientation.signs 12 0x319491727140214021303210927442702130423132707340)) = box27031_1_gram417_run0 := by decide +kernel

private theorem box27031_1_gram417_run : box27031_1_gram415_right.bind (run row27031Orientation.signs 12 0x319491727140214021303210927442702130423132707340) = box27031_1_gram417_run0 :=
  box27031_1_gram417_run0_eq

def box27031_1_gram417 : Tree 12 := .close 12 0x319491727140214021303210927442702130423132707340
private theorem box27031_1_gram417_checked : box27031_1_gram417.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram415_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram417_run (by decide +kernel)

def box27031_1_gram415 : Tree 12 := .split 11 0x21304210321021303210213032707340429773417140 0 7 (107541025905901) box27031_1_gram416 box27031_1_gram417
private theorem box27031_1_gram415_checked : box27031_1_gram415.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram411_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram415_run box27031_1_gram415_left_eq box27031_1_gram415_right_eq box27031_1_gram416_checked box27031_1_gram417_checked

def box27031_1_gram411 : Tree 12 := .split 7 0x70a2a270713070a273a0a430a230 4 7 (-62142239410325) box27031_1_gram412 box27031_1_gram415
private theorem box27031_1_gram411_checked : box27031_1_gram411.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram401_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram411_run box27031_1_gram411_left_eq box27031_1_gram411_right_eq box27031_1_gram412_checked box27031_1_gram415_checked

def box27031_1_gram401 : Tree 12 := .split 0 0x0 0 10 (34419596384149) box27031_1_gram402 box27031_1_gram411
private theorem box27031_1_gram401_checked : box27031_1_gram401.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram389_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram401_run box27031_1_gram401_left_eq box27031_1_gram401_right_eq box27031_1_gram402_checked box27031_1_gram411_checked

def box27031_1_gram389 : Tree 12 := .split 0 0x0 0 7 (83633224128178) box27031_1_gram390 box27031_1_gram401
private theorem box27031_1_gram389_checked : box27031_1_gram389.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram337_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram389_run box27031_1_gram389_left_eq box27031_1_gram389_right_eq box27031_1_gram390_checked box27031_1_gram401_checked

def box27031_1_gram337 : Tree 12 := .split 0 0x0 4 7 (-109603744591010) box27031_1_gram338 box27031_1_gram389
private theorem box27031_1_gram337_checked : box27031_1_gram337.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram336_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram337_run box27031_1_gram337_left_eq box27031_1_gram337_right_eq box27031_1_gram338_checked box27031_1_gram389_checked

private theorem box27031_1_gram418_run : box27031_1_gram336_right.bind (run row27031Orientation.signs 0 0x0) = box27031_1_gram336_right :=
  run_from_zero row27031Orientation.signs 0 box27031_1_gram336_right

private def box27031_1_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram336_right 0 0 4 7 (-109603744591010) false).map Grid.toRows)
private def box27031_1_gram418_left : Option (Grid 12) := box27031_1_gram418_leftRows.map Grid.ofRows
private theorem box27031_1_gram418_left_eq : splitChild? row27031Orientation.signs box27031_1_gram336_right 0 0 4 7 (-109603744591010) false = box27031_1_gram418_left := by decide +kernel

private def box27031_1_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram336_right 0 0 4 7 (-109603744591010) true).map Grid.toRows)
private def box27031_1_gram418_right : Option (Grid 12) := box27031_1_gram418_rightRows.map Grid.ofRows
private theorem box27031_1_gram418_right_eq : splitChild? row27031Orientation.signs box27031_1_gram336_right 0 0 4 7 (-109603744591010) true = box27031_1_gram418_right := by decide +kernel

private def box27031_1_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram418_left.bind (run row27031Orientation.signs 29 0xa054a043504354a1a451504154a0a14054a1a451a0515041a140a43054a1a451a0515041a140a04354a1a451a140a120213032a0a430a043a497))).map Grid.toRows)
private def box27031_1_gram419_run0 : Option (Grid 12) := box27031_1_gram419_run0Rows.map Grid.ofRows
private theorem box27031_1_gram419_run0_eq : (box27031_1_gram418_left.bind (run row27031Orientation.signs 29 0xa054a043504354a1a451504154a0a14054a1a451a0515041a140a43054a1a451a0515041a140a04354a1a451a140a120213032a0a430a043a497)) = box27031_1_gram419_run0 := by decide +kernel

private theorem box27031_1_gram419_run : box27031_1_gram418_left.bind (run row27031Orientation.signs 29 0xa054a043504354a1a451504154a0a14054a1a451a0515041a140a43054a1a451a0515041a140a04354a1a451a140a120213032a0a430a043a497) = box27031_1_gram419_run0 :=
  box27031_1_gram419_run0_eq

def box27031_1_gram419 : Tree 12 := .close 29 0xa054a043504354a1a451504154a0a14054a1a451a0515041a140a43054a1a451a0515041a140a04354a1a451a140a120213032a0a430a043a497
private theorem box27031_1_gram419_checked : box27031_1_gram419.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram418_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram419_run (by decide +kernel)

private theorem box27031_1_gram420_run : box27031_1_gram418_right.bind (run row27031Orientation.signs 0 0x0) = box27031_1_gram418_right :=
  run_from_zero row27031Orientation.signs 0 box27031_1_gram418_right

private def box27031_1_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram418_right 0 0 0 10 (129998136918761) false).map Grid.toRows)
private def box27031_1_gram420_left : Option (Grid 12) := box27031_1_gram420_leftRows.map Grid.ofRows
private theorem box27031_1_gram420_left_eq : splitChild? row27031Orientation.signs box27031_1_gram418_right 0 0 0 10 (129998136918761) false = box27031_1_gram420_left := by decide +kernel

private def box27031_1_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram418_right 0 0 0 10 (129998136918761) true).map Grid.toRows)
private def box27031_1_gram420_right : Option (Grid 12) := box27031_1_gram420_rightRows.map Grid.ofRows
private theorem box27031_1_gram420_right_eq : splitChild? row27031Orientation.signs box27031_1_gram418_right 0 0 0 10 (129998136918761) true = box27031_1_gram420_right := by decide +kernel

private def box27031_1_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram420_left.bind (run row27031Orientation.signs 9 0xa051504154a054a1a451a120213032a0a430))).map Grid.toRows)
private def box27031_1_gram421_run0 : Option (Grid 12) := box27031_1_gram421_run0Rows.map Grid.ofRows
private theorem box27031_1_gram421_run0_eq : (box27031_1_gram420_left.bind (run row27031Orientation.signs 9 0xa051504154a054a1a451a120213032a0a430)) = box27031_1_gram421_run0 := by decide +kernel

private theorem box27031_1_gram421_run : box27031_1_gram420_left.bind (run row27031Orientation.signs 9 0xa051504154a054a1a451a120213032a0a430) = box27031_1_gram421_run0 :=
  box27031_1_gram421_run0_eq

def box27031_1_gram421 : Tree 12 := .close 9 0xa051504154a054a1a451a120213032a0a430
private theorem box27031_1_gram421_checked : box27031_1_gram421.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram420_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram421_run (by decide +kernel)

private def box27031_1_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram420_right.bind (run row27031Orientation.signs 8 0xa15454a3a14354a1a451a430a320a120))).map Grid.toRows)
private def box27031_1_gram422_run0 : Option (Grid 12) := box27031_1_gram422_run0Rows.map Grid.ofRows
private theorem box27031_1_gram422_run0_eq : (box27031_1_gram420_right.bind (run row27031Orientation.signs 8 0xa15454a3a14354a1a451a430a320a120)) = box27031_1_gram422_run0 := by decide +kernel

private theorem box27031_1_gram422_run : box27031_1_gram420_right.bind (run row27031Orientation.signs 8 0xa15454a3a14354a1a451a430a320a120) = box27031_1_gram422_run0 :=
  box27031_1_gram422_run0_eq

def box27031_1_gram422 : Tree 12 := .close 8 0xa15454a3a14354a1a451a430a320a120
private theorem box27031_1_gram422_checked : box27031_1_gram422.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram420_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram422_run (by decide +kernel)

def box27031_1_gram420 : Tree 12 := .split 0 0x0 0 10 (129998136918761) box27031_1_gram421 box27031_1_gram422
private theorem box27031_1_gram420_checked : box27031_1_gram420.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram418_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram420_run box27031_1_gram420_left_eq box27031_1_gram420_right_eq box27031_1_gram421_checked box27031_1_gram422_checked

def box27031_1_gram418 : Tree 12 := .split 0 0x0 4 7 (-109603744591010) box27031_1_gram419 box27031_1_gram420
private theorem box27031_1_gram418_checked : box27031_1_gram418.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram336_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram418_run box27031_1_gram418_left_eq box27031_1_gram418_right_eq box27031_1_gram419_checked box27031_1_gram420_checked

def box27031_1_gram336 : Tree 12 := .split 0 0x0 0 10 (82208866651455) box27031_1_gram337 box27031_1_gram418
theorem box27031_1_gram336_checked : box27031_1_gram336.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram336_run box27031_1_gram336_left_eq box27031_1_gram336_right_eq box27031_1_gram337_checked box27031_1_gram418_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
