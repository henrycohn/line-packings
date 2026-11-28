module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.Bounds

/-! # Gram checks for row 19941 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_25_gram367_run : box19941_25_gram213_right.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram213_right :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram213_right

private def box19941_25_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram213_right 0 0 1 11 (72498875745468) false).map Grid.toRows)
private def box19941_25_gram367_left : Option (Grid 12) := box19941_25_gram367_leftRows.map Grid.ofRows
private theorem box19941_25_gram367_left_eq : splitChild? row19941Orientation.signs box19941_25_gram213_right 0 0 1 11 (72498875745468) false = box19941_25_gram367_left := by decide +kernel

private def box19941_25_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram213_right 0 0 1 11 (72498875745468) true).map Grid.toRows)
private def box19941_25_gram367_right : Option (Grid 12) := box19941_25_gram367_rightRows.map Grid.ofRows
private theorem box19941_25_gram367_right_eq : splitChild? row19941Orientation.signs box19941_25_gram213_right 0 0 1 11 (72498875745468) true = box19941_25_gram367_right := by decide +kernel

private theorem box19941_25_gram368_run : box19941_25_gram367_left.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram367_left :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram367_left

private def box19941_25_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram367_left 0 0 3 11 (-72498875745469) false).map Grid.toRows)
private def box19941_25_gram368_left : Option (Grid 12) := box19941_25_gram368_leftRows.map Grid.ofRows
private theorem box19941_25_gram368_left_eq : splitChild? row19941Orientation.signs box19941_25_gram367_left 0 0 3 11 (-72498875745469) false = box19941_25_gram368_left := by decide +kernel

private def box19941_25_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram367_left 0 0 3 11 (-72498875745469) true).map Grid.toRows)
private def box19941_25_gram368_right : Option (Grid 12) := box19941_25_gram368_rightRows.map Grid.ofRows
private theorem box19941_25_gram368_right_eq : splitChild? row19941Orientation.signs box19941_25_gram367_left 0 0 3 11 (-72498875745469) true = box19941_25_gram368_right := by decide +kernel

private theorem box19941_25_gram369_run : box19941_25_gram368_left.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram368_left :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram368_left

private def box19941_25_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram368_left 0 0 4 11 (163226658534249) false).map Grid.toRows)
private def box19941_25_gram369_left : Option (Grid 12) := box19941_25_gram369_leftRows.map Grid.ofRows
private theorem box19941_25_gram369_left_eq : splitChild? row19941Orientation.signs box19941_25_gram368_left 0 0 4 11 (163226658534249) false = box19941_25_gram369_left := by decide +kernel

private def box19941_25_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram368_left 0 0 4 11 (163226658534249) true).map Grid.toRows)
private def box19941_25_gram369_right : Option (Grid 12) := box19941_25_gram369_rightRows.map Grid.ofRows
private theorem box19941_25_gram369_right_eq : splitChild? row19941Orientation.signs box19941_25_gram368_left 0 0 4 11 (163226658534249) true = box19941_25_gram369_right := by decide +kernel

private theorem box19941_25_gram370_run : box19941_25_gram369_left.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram369_left :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram369_left

private def box19941_25_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram369_left 0 0 1 11 (49816930048273) false).map Grid.toRows)
private def box19941_25_gram370_left : Option (Grid 12) := box19941_25_gram370_leftRows.map Grid.ofRows
private theorem box19941_25_gram370_left_eq : splitChild? row19941Orientation.signs box19941_25_gram369_left 0 0 1 11 (49816930048273) false = box19941_25_gram370_left := by decide +kernel

private def box19941_25_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram369_left 0 0 1 11 (49816930048273) true).map Grid.toRows)
private def box19941_25_gram370_right : Option (Grid 12) := box19941_25_gram370_rightRows.map Grid.ofRows
private theorem box19941_25_gram370_right_eq : splitChild? row19941Orientation.signs box19941_25_gram369_left 0 0 1 11 (49816930048273) true = box19941_25_gram370_right := by decide +kernel

private def box19941_25_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram370_left.bind (run row19941Orientation.signs 9 0x5041432143b040b1b03142b5b05254b1b251))).map Grid.toRows)
private def box19941_25_gram371_run0 : Option (Grid 12) := box19941_25_gram371_run0Rows.map Grid.ofRows
private theorem box19941_25_gram371_run0_eq : (box19941_25_gram370_left.bind (run row19941Orientation.signs 9 0x5041432143b040b1b03142b5b05254b1b251)) = box19941_25_gram371_run0 := by decide +kernel

private theorem box19941_25_gram371_run : box19941_25_gram370_left.bind (run row19941Orientation.signs 9 0x5041432143b040b1b03142b5b05254b1b251) = box19941_25_gram371_run0 :=
  box19941_25_gram371_run0_eq

private def box19941_25_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram371_run0 0 0 3 11 (-95180821442664) false).map Grid.toRows)
private def box19941_25_gram371_left : Option (Grid 12) := box19941_25_gram371_leftRows.map Grid.ofRows
private theorem box19941_25_gram371_left_eq : splitChild? row19941Orientation.signs box19941_25_gram371_run0 0 0 3 11 (-95180821442664) false = box19941_25_gram371_left := by decide +kernel

private def box19941_25_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram371_run0 0 0 3 11 (-95180821442664) true).map Grid.toRows)
private def box19941_25_gram371_right : Option (Grid 12) := box19941_25_gram371_rightRows.map Grid.ofRows
private theorem box19941_25_gram371_right_eq : splitChild? row19941Orientation.signs box19941_25_gram371_run0 0 0 3 11 (-95180821442664) true = box19941_25_gram371_right := by decide +kernel

private def box19941_25_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram371_left.bind (run row19941Orientation.signs 3 0x6320b2106052))).map Grid.toRows)
private def box19941_25_gram372_run0 : Option (Grid 12) := box19941_25_gram372_run0Rows.map Grid.ofRows
private theorem box19941_25_gram372_run0_eq : (box19941_25_gram371_left.bind (run row19941Orientation.signs 3 0x6320b2106052)) = box19941_25_gram372_run0 := by decide +kernel

private theorem box19941_25_gram372_run : box19941_25_gram371_left.bind (run row19941Orientation.signs 3 0x6320b2106052) = box19941_25_gram372_run0 :=
  box19941_25_gram372_run0_eq

private def box19941_25_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram372_run0 0 0 4 11 (140544712837054) false).map Grid.toRows)
private def box19941_25_gram372_left : Option (Grid 12) := box19941_25_gram372_leftRows.map Grid.ofRows
private theorem box19941_25_gram372_left_eq : splitChild? row19941Orientation.signs box19941_25_gram372_run0 0 0 4 11 (140544712837054) false = box19941_25_gram372_left := by decide +kernel

private def box19941_25_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram372_run0 0 0 4 11 (140544712837054) true).map Grid.toRows)
private def box19941_25_gram372_right : Option (Grid 12) := box19941_25_gram372_rightRows.map Grid.ofRows
private theorem box19941_25_gram372_right_eq : splitChild? row19941Orientation.signs box19941_25_gram372_run0 0 0 4 11 (140544712837054) true = box19941_25_gram372_right := by decide +kernel

private def box19941_25_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram372_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_25_gram373_run0 : Option (Grid 12) := box19941_25_gram373_run0Rows.map Grid.ofRows
private theorem box19941_25_gram373_run0_eq : (box19941_25_gram372_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_25_gram373_run0 := by decide +kernel

private theorem box19941_25_gram373_run : box19941_25_gram372_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_25_gram373_run0 :=
  box19941_25_gram373_run0_eq

private def box19941_25_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram373_run0 0 0 1 11 (38475957199675) false).map Grid.toRows)
private def box19941_25_gram373_left : Option (Grid 12) := box19941_25_gram373_leftRows.map Grid.ofRows
private theorem box19941_25_gram373_left_eq : splitChild? row19941Orientation.signs box19941_25_gram373_run0 0 0 1 11 (38475957199675) false = box19941_25_gram373_left := by decide +kernel

private def box19941_25_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram373_run0 0 0 1 11 (38475957199675) true).map Grid.toRows)
private def box19941_25_gram373_right : Option (Grid 12) := box19941_25_gram373_rightRows.map Grid.ofRows
private theorem box19941_25_gram373_right_eq : splitChild? row19941Orientation.signs box19941_25_gram373_run0 0 0 1 11 (38475957199675) true = box19941_25_gram373_right := by decide +kernel

private def box19941_25_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram373_left.bind (run row19941Orientation.signs 7 0xb453536265323240425354b143b1))).map Grid.toRows)
private def box19941_25_gram374_run0 : Option (Grid 12) := box19941_25_gram374_run0Rows.map Grid.ofRows
private theorem box19941_25_gram374_run0_eq : (box19941_25_gram373_left.bind (run row19941Orientation.signs 7 0xb453536265323240425354b143b1)) = box19941_25_gram374_run0 := by decide +kernel

private theorem box19941_25_gram374_run : box19941_25_gram373_left.bind (run row19941Orientation.signs 7 0xb453536265323240425354b143b1) = box19941_25_gram374_run0 :=
  box19941_25_gram374_run0_eq

def box19941_25_gram374 : Tree 12 := .close 7 0xb453536265323240425354b143b1
private theorem box19941_25_gram374_checked : box19941_25_gram374.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram373_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram374_run (by decide +kernel)

private def box19941_25_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram373_right.bind (run row19941Orientation.signs 6 0xb730b31070b1b7a1b051b031))).map Grid.toRows)
private def box19941_25_gram375_run0 : Option (Grid 12) := box19941_25_gram375_run0Rows.map Grid.ofRows
private theorem box19941_25_gram375_run0_eq : (box19941_25_gram373_right.bind (run row19941Orientation.signs 6 0xb730b31070b1b7a1b051b031)) = box19941_25_gram375_run0 := by decide +kernel

private theorem box19941_25_gram375_run : box19941_25_gram373_right.bind (run row19941Orientation.signs 6 0xb730b31070b1b7a1b051b031) = box19941_25_gram375_run0 :=
  box19941_25_gram375_run0_eq

def box19941_25_gram375 : Tree 12 := .close 6 0xb730b31070b1b7a1b051b031
private theorem box19941_25_gram375_checked : box19941_25_gram375.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram373_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram375_run (by decide +kernel)

def box19941_25_gram373 : Tree 12 := .split 1 0xa1b4 1 11 (38475957199675) box19941_25_gram374 box19941_25_gram375
private theorem box19941_25_gram373_checked : box19941_25_gram373.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram372_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram373_run box19941_25_gram373_left_eq box19941_25_gram373_right_eq box19941_25_gram374_checked box19941_25_gram375_checked

private def box19941_25_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram372_right.bind (run row19941Orientation.signs 9 0x52b3b253536265323240431042b554b140b1))).map Grid.toRows)
private def box19941_25_gram376_run0 : Option (Grid 12) := box19941_25_gram376_run0Rows.map Grid.ofRows
private theorem box19941_25_gram376_run0_eq : (box19941_25_gram372_right.bind (run row19941Orientation.signs 9 0x52b3b253536265323240431042b554b140b1)) = box19941_25_gram376_run0 := by decide +kernel

private theorem box19941_25_gram376_run : box19941_25_gram372_right.bind (run row19941Orientation.signs 9 0x52b3b253536265323240431042b554b140b1) = box19941_25_gram376_run0 :=
  box19941_25_gram376_run0_eq

def box19941_25_gram376 : Tree 12 := .close 9 0x52b3b253536265323240431042b554b140b1
private theorem box19941_25_gram376_checked : box19941_25_gram376.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram372_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram376_run (by decide +kernel)

def box19941_25_gram372 : Tree 12 := .split 3 0x6320b2106052 4 11 (140544712837054) box19941_25_gram373 box19941_25_gram376
private theorem box19941_25_gram372_checked : box19941_25_gram372.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram371_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram372_run box19941_25_gram372_left_eq box19941_25_gram372_right_eq box19941_25_gram373_checked box19941_25_gram376_checked

private def box19941_25_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram371_right.bind (run row19941Orientation.signs 3 0x10b3b052b231))).map Grid.toRows)
private def box19941_25_gram377_run0 : Option (Grid 12) := box19941_25_gram377_run0Rows.map Grid.ofRows
private theorem box19941_25_gram377_run0_eq : (box19941_25_gram371_right.bind (run row19941Orientation.signs 3 0x10b3b052b231)) = box19941_25_gram377_run0 := by decide +kernel

private theorem box19941_25_gram377_run : box19941_25_gram371_right.bind (run row19941Orientation.signs 3 0x10b3b052b231) = box19941_25_gram377_run0 :=
  box19941_25_gram377_run0_eq

def box19941_25_gram377 : Tree 12 := .close 3 0x10b3b052b231
private theorem box19941_25_gram377_checked : box19941_25_gram377.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram371_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram377_run (by decide +kernel)

def box19941_25_gram371 : Tree 12 := .split 9 0x5041432143b040b1b03142b5b05254b1b251 3 11 (-95180821442664) box19941_25_gram372 box19941_25_gram377
private theorem box19941_25_gram371_checked : box19941_25_gram371.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram370_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram371_run box19941_25_gram371_left_eq box19941_25_gram371_right_eq box19941_25_gram372_checked box19941_25_gram377_checked

private def box19941_25_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram370_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_25_gram378_run0 : Option (Grid 12) := box19941_25_gram378_run0Rows.map Grid.ofRows
private theorem box19941_25_gram378_run0_eq : (box19941_25_gram370_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_25_gram378_run0 := by decide +kernel

private theorem box19941_25_gram378_run : box19941_25_gram370_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_25_gram378_run0 :=
  box19941_25_gram378_run0_eq

private def box19941_25_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram378_run0 0 0 3 11 (-95180821442664) false).map Grid.toRows)
private def box19941_25_gram378_left : Option (Grid 12) := box19941_25_gram378_leftRows.map Grid.ofRows
private theorem box19941_25_gram378_left_eq : splitChild? row19941Orientation.signs box19941_25_gram378_run0 0 0 3 11 (-95180821442664) false = box19941_25_gram378_left := by decide +kernel

private def box19941_25_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram378_run0 0 0 3 11 (-95180821442664) true).map Grid.toRows)
private def box19941_25_gram378_right : Option (Grid 12) := box19941_25_gram378_rightRows.map Grid.ofRows
private theorem box19941_25_gram378_right_eq : splitChild? row19941Orientation.signs box19941_25_gram378_run0 0 0 3 11 (-95180821442664) true = box19941_25_gram378_right := by decide +kernel

private def box19941_25_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram378_left.bind (run row19941Orientation.signs 2 0x74bab731))).map Grid.toRows)
private def box19941_25_gram379_run0 : Option (Grid 12) := box19941_25_gram379_run0Rows.map Grid.ofRows
private theorem box19941_25_gram379_run0_eq : (box19941_25_gram378_left.bind (run row19941Orientation.signs 2 0x74bab731)) = box19941_25_gram379_run0 := by decide +kernel

private theorem box19941_25_gram379_run : box19941_25_gram378_left.bind (run row19941Orientation.signs 2 0x74bab731) = box19941_25_gram379_run0 :=
  box19941_25_gram379_run0_eq

private def box19941_25_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram379_run0 0 0 4 11 (140544712837054) false).map Grid.toRows)
private def box19941_25_gram379_left : Option (Grid 12) := box19941_25_gram379_leftRows.map Grid.ofRows
private theorem box19941_25_gram379_left_eq : splitChild? row19941Orientation.signs box19941_25_gram379_run0 0 0 4 11 (140544712837054) false = box19941_25_gram379_left := by decide +kernel

private def box19941_25_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram379_run0 0 0 4 11 (140544712837054) true).map Grid.toRows)
private def box19941_25_gram379_right : Option (Grid 12) := box19941_25_gram379_rightRows.map Grid.ofRows
private theorem box19941_25_gram379_right_eq : splitChild? row19941Orientation.signs box19941_25_gram379_run0 0 0 4 11 (140544712837054) true = box19941_25_gram379_right := by decide +kernel

private def box19941_25_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram379_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_25_gram380_run0 : Option (Grid 12) := box19941_25_gram380_run0Rows.map Grid.ofRows
private theorem box19941_25_gram380_run0_eq : (box19941_25_gram379_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_25_gram380_run0 := by decide +kernel

private theorem box19941_25_gram380_run : box19941_25_gram379_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_25_gram380_run0 :=
  box19941_25_gram380_run0_eq

private def box19941_25_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram380_run0 0 0 1 11 (61157902896870) false).map Grid.toRows)
private def box19941_25_gram380_left : Option (Grid 12) := box19941_25_gram380_leftRows.map Grid.ofRows
private theorem box19941_25_gram380_left_eq : splitChild? row19941Orientation.signs box19941_25_gram380_run0 0 0 1 11 (61157902896870) false = box19941_25_gram380_left := by decide +kernel

private def box19941_25_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram380_run0 0 0 1 11 (61157902896870) true).map Grid.toRows)
private def box19941_25_gram380_right : Option (Grid 12) := box19941_25_gram380_rightRows.map Grid.ofRows
private theorem box19941_25_gram380_right_eq : splitChild? row19941Orientation.signs box19941_25_gram380_run0 0 0 1 11 (61157902896870) true = box19941_25_gram380_right := by decide +kernel

private def box19941_25_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram380_left.bind (run row19941Orientation.signs 4 0x70b370b1b7a1b051))).map Grid.toRows)
private def box19941_25_gram381_run0 : Option (Grid 12) := box19941_25_gram381_run0Rows.map Grid.ofRows
private theorem box19941_25_gram381_run0_eq : (box19941_25_gram380_left.bind (run row19941Orientation.signs 4 0x70b370b1b7a1b051)) = box19941_25_gram381_run0 := by decide +kernel

private theorem box19941_25_gram381_run : box19941_25_gram380_left.bind (run row19941Orientation.signs 4 0x70b370b1b7a1b051) = box19941_25_gram381_run0 :=
  box19941_25_gram381_run0_eq

def box19941_25_gram381 : Tree 12 := .close 4 0x70b370b1b7a1b051
private theorem box19941_25_gram381_checked : box19941_25_gram381.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram380_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram381_run (by decide +kernel)

private def box19941_25_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram380_right.bind (run row19941Orientation.signs 6 0xb7a1b74174bab7a474b1b731))).map Grid.toRows)
private def box19941_25_gram382_run0 : Option (Grid 12) := box19941_25_gram382_run0Rows.map Grid.ofRows
private theorem box19941_25_gram382_run0_eq : (box19941_25_gram380_right.bind (run row19941Orientation.signs 6 0xb7a1b74174bab7a474b1b731)) = box19941_25_gram382_run0 := by decide +kernel

private theorem box19941_25_gram382_run : box19941_25_gram380_right.bind (run row19941Orientation.signs 6 0xb7a1b74174bab7a474b1b731) = box19941_25_gram382_run0 :=
  box19941_25_gram382_run0_eq

def box19941_25_gram382 : Tree 12 := .close 6 0xb7a1b74174bab7a474b1b731
private theorem box19941_25_gram382_checked : box19941_25_gram382.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram380_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram382_run (by decide +kernel)

def box19941_25_gram380 : Tree 12 := .split 1 0xa1b4 1 11 (61157902896870) box19941_25_gram381 box19941_25_gram382
private theorem box19941_25_gram380_checked : box19941_25_gram380.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram379_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram380_run box19941_25_gram380_left_eq box19941_25_gram380_right_eq box19941_25_gram381_checked box19941_25_gram382_checked

private def box19941_25_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram379_right.bind (run row19941Orientation.signs 8 0xb47575b475b374b1b7a174baa1b454b1))).map Grid.toRows)
private def box19941_25_gram383_run0 : Option (Grid 12) := box19941_25_gram383_run0Rows.map Grid.ofRows
private theorem box19941_25_gram383_run0_eq : (box19941_25_gram379_right.bind (run row19941Orientation.signs 8 0xb47575b475b374b1b7a174baa1b454b1)) = box19941_25_gram383_run0 := by decide +kernel

private theorem box19941_25_gram383_run : box19941_25_gram379_right.bind (run row19941Orientation.signs 8 0xb47575b475b374b1b7a174baa1b454b1) = box19941_25_gram383_run0 :=
  box19941_25_gram383_run0_eq

def box19941_25_gram383 : Tree 12 := .close 8 0xb47575b475b374b1b7a174baa1b454b1
private theorem box19941_25_gram383_checked : box19941_25_gram383.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram379_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram383_run (by decide +kernel)

def box19941_25_gram379 : Tree 12 := .split 2 0x74bab731 4 11 (140544712837054) box19941_25_gram380 box19941_25_gram383
private theorem box19941_25_gram379_checked : box19941_25_gram379.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram378_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram379_run box19941_25_gram379_left_eq box19941_25_gram379_right_eq box19941_25_gram380_checked box19941_25_gram383_checked

private def box19941_25_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram378_right.bind (run row19941Orientation.signs 3 0x20b1b231b031))).map Grid.toRows)
private def box19941_25_gram384_run0 : Option (Grid 12) := box19941_25_gram384_run0Rows.map Grid.ofRows
private theorem box19941_25_gram384_run0_eq : (box19941_25_gram378_right.bind (run row19941Orientation.signs 3 0x20b1b231b031)) = box19941_25_gram384_run0 := by decide +kernel

private theorem box19941_25_gram384_run : box19941_25_gram378_right.bind (run row19941Orientation.signs 3 0x20b1b231b031) = box19941_25_gram384_run0 :=
  box19941_25_gram384_run0_eq

def box19941_25_gram384 : Tree 12 := .close 3 0x20b1b231b031
private theorem box19941_25_gram384_checked : box19941_25_gram384.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram378_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram384_run (by decide +kernel)

def box19941_25_gram378 : Tree 12 := .split 1 0xb051 3 11 (-95180821442664) box19941_25_gram379 box19941_25_gram384
private theorem box19941_25_gram378_checked : box19941_25_gram378.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram370_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram378_run box19941_25_gram378_left_eq box19941_25_gram378_right_eq box19941_25_gram379_checked box19941_25_gram384_checked

def box19941_25_gram370 : Tree 12 := .split 0 0x0 1 11 (49816930048273) box19941_25_gram371 box19941_25_gram378
private theorem box19941_25_gram370_checked : box19941_25_gram370.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram369_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram370_run box19941_25_gram370_left_eq box19941_25_gram370_right_eq box19941_25_gram371_checked box19941_25_gram378_checked

private def box19941_25_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram369_right.bind (run row19941Orientation.signs 4 0x84b9b94191b4b1a4))).map Grid.toRows)
private def box19941_25_gram385_run0 : Option (Grid 12) := box19941_25_gram385_run0Rows.map Grid.ofRows
private theorem box19941_25_gram385_run0_eq : (box19941_25_gram369_right.bind (run row19941Orientation.signs 4 0x84b9b94191b4b1a4)) = box19941_25_gram385_run0 := by decide +kernel

private theorem box19941_25_gram385_run : box19941_25_gram369_right.bind (run row19941Orientation.signs 4 0x84b9b94191b4b1a4) = box19941_25_gram385_run0 :=
  box19941_25_gram385_run0_eq

private def box19941_25_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram385_run0 0 0 4 11 (185908604231444) false).map Grid.toRows)
private def box19941_25_gram385_left : Option (Grid 12) := box19941_25_gram385_leftRows.map Grid.ofRows
private theorem box19941_25_gram385_left_eq : splitChild? row19941Orientation.signs box19941_25_gram385_run0 0 0 4 11 (185908604231444) false = box19941_25_gram385_left := by decide +kernel

private def box19941_25_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram385_run0 0 0 4 11 (185908604231444) true).map Grid.toRows)
private def box19941_25_gram385_right : Option (Grid 12) := box19941_25_gram385_rightRows.map Grid.ofRows
private theorem box19941_25_gram385_right_eq : splitChild? row19941Orientation.signs box19941_25_gram385_run0 0 0 4 11 (185908604231444) true = box19941_25_gram385_right := by decide +kernel

private def box19941_25_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram385_left.bind (run row19941Orientation.signs 2 0xa1b4b084))).map Grid.toRows)
private def box19941_25_gram386_run0 : Option (Grid 12) := box19941_25_gram386_run0Rows.map Grid.ofRows
private theorem box19941_25_gram386_run0_eq : (box19941_25_gram385_left.bind (run row19941Orientation.signs 2 0xa1b4b084)) = box19941_25_gram386_run0 := by decide +kernel

private theorem box19941_25_gram386_run : box19941_25_gram385_left.bind (run row19941Orientation.signs 2 0xa1b4b084) = box19941_25_gram386_run0 :=
  box19941_25_gram386_run0_eq

private def box19941_25_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram386_run0 0 0 3 11 (-95180821442664) false).map Grid.toRows)
private def box19941_25_gram386_left : Option (Grid 12) := box19941_25_gram386_leftRows.map Grid.ofRows
private theorem box19941_25_gram386_left_eq : splitChild? row19941Orientation.signs box19941_25_gram386_run0 0 0 3 11 (-95180821442664) false = box19941_25_gram386_left := by decide +kernel

private def box19941_25_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram386_run0 0 0 3 11 (-95180821442664) true).map Grid.toRows)
private def box19941_25_gram386_right : Option (Grid 12) := box19941_25_gram386_rightRows.map Grid.ofRows
private theorem box19941_25_gram386_right_eq : splitChild? row19941Orientation.signs box19941_25_gram386_run0 0 0 3 11 (-95180821442664) true = box19941_25_gram386_right := by decide +kernel

private theorem box19941_25_gram387_run : box19941_25_gram386_left.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram386_left :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram386_left

private def box19941_25_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram386_left 0 0 1 11 (52618995943162) false).map Grid.toRows)
private def box19941_25_gram387_left : Option (Grid 12) := box19941_25_gram387_leftRows.map Grid.ofRows
private theorem box19941_25_gram387_left_eq : splitChild? row19941Orientation.signs box19941_25_gram386_left 0 0 1 11 (52618995943162) false = box19941_25_gram387_left := by decide +kernel

private def box19941_25_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram386_left 0 0 1 11 (52618995943162) true).map Grid.toRows)
private def box19941_25_gram387_right : Option (Grid 12) := box19941_25_gram387_rightRows.map Grid.ofRows
private theorem box19941_25_gram387_right_eq : splitChild? row19941Orientation.signs box19941_25_gram386_left 0 0 1 11 (52618995943162) true = box19941_25_gram387_right := by decide +kernel

private def box19941_25_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram387_left.bind (run row19941Orientation.signs 14 0x105353626532534150413240431043b742b554b140b1b7a1b231b031))).map Grid.toRows)
private def box19941_25_gram388_run0 : Option (Grid 12) := box19941_25_gram388_run0Rows.map Grid.ofRows
private theorem box19941_25_gram388_run0_eq : (box19941_25_gram387_left.bind (run row19941Orientation.signs 14 0x105353626532534150413240431043b742b554b140b1b7a1b231b031)) = box19941_25_gram388_run0 := by decide +kernel

private theorem box19941_25_gram388_run : box19941_25_gram387_left.bind (run row19941Orientation.signs 14 0x105353626532534150413240431043b742b554b140b1b7a1b231b031) = box19941_25_gram388_run0 :=
  box19941_25_gram388_run0_eq

def box19941_25_gram388 : Tree 12 := .close 14 0x105353626532534150413240431043b742b554b140b1b7a1b231b031
private theorem box19941_25_gram388_checked : box19941_25_gram388.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram387_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram388_run (by decide +kernel)

private def box19941_25_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram387_right.bind (run row19941Orientation.signs 8 0x807487b370b3b7a174baa1b4b051b731))).map Grid.toRows)
private def box19941_25_gram389_run0 : Option (Grid 12) := box19941_25_gram389_run0Rows.map Grid.ofRows
private theorem box19941_25_gram389_run0_eq : (box19941_25_gram387_right.bind (run row19941Orientation.signs 8 0x807487b370b3b7a174baa1b4b051b731)) = box19941_25_gram389_run0 := by decide +kernel

private theorem box19941_25_gram389_run : box19941_25_gram387_right.bind (run row19941Orientation.signs 8 0x807487b370b3b7a174baa1b4b051b731) = box19941_25_gram389_run0 :=
  box19941_25_gram389_run0_eq

def box19941_25_gram389 : Tree 12 := .close 8 0x807487b370b3b7a174baa1b4b051b731
private theorem box19941_25_gram389_checked : box19941_25_gram389.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram387_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram389_run (by decide +kernel)

def box19941_25_gram387 : Tree 12 := .split 0 0x0 1 11 (52618995943162) box19941_25_gram388 box19941_25_gram389
private theorem box19941_25_gram387_checked : box19941_25_gram387.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram386_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram387_run box19941_25_gram387_left_eq box19941_25_gram387_right_eq box19941_25_gram388_checked box19941_25_gram389_checked

private def box19941_25_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram386_right.bind (run row19941Orientation.signs 8 0x431040b1b031403143ba43b8b083a3b1))).map Grid.toRows)
private def box19941_25_gram390_run0 : Option (Grid 12) := box19941_25_gram390_run0Rows.map Grid.ofRows
private theorem box19941_25_gram390_run0_eq : (box19941_25_gram386_right.bind (run row19941Orientation.signs 8 0x431040b1b031403143ba43b8b083a3b1)) = box19941_25_gram390_run0 := by decide +kernel

private theorem box19941_25_gram390_run : box19941_25_gram386_right.bind (run row19941Orientation.signs 8 0x431040b1b031403143ba43b8b083a3b1) = box19941_25_gram390_run0 :=
  box19941_25_gram390_run0_eq

def box19941_25_gram390 : Tree 12 := .close 8 0x431040b1b031403143ba43b8b083a3b1
private theorem box19941_25_gram390_checked : box19941_25_gram390.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram386_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram390_run (by decide +kernel)

def box19941_25_gram386 : Tree 12 := .split 2 0xa1b4b084 3 11 (-95180821442664) box19941_25_gram387 box19941_25_gram390
private theorem box19941_25_gram386_checked : box19941_25_gram386.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram385_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram386_run box19941_25_gram386_left_eq box19941_25_gram386_right_eq box19941_25_gram387_checked box19941_25_gram390_checked

private def box19941_25_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram385_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_25_gram391_run0 : Option (Grid 12) := box19941_25_gram391_run0Rows.map Grid.ofRows
private theorem box19941_25_gram391_run0_eq : (box19941_25_gram385_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_25_gram391_run0 := by decide +kernel

private theorem box19941_25_gram391_run : box19941_25_gram385_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_25_gram391_run0 :=
  box19941_25_gram391_run0_eq

def box19941_25_gram391 : Tree 12 := .close 1 0xb084
private theorem box19941_25_gram391_checked : box19941_25_gram391.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram385_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram391_run (by decide +kernel)

def box19941_25_gram385 : Tree 12 := .split 4 0x84b9b94191b4b1a4 4 11 (185908604231444) box19941_25_gram386 box19941_25_gram391
private theorem box19941_25_gram385_checked : box19941_25_gram385.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram369_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram385_run box19941_25_gram385_left_eq box19941_25_gram385_right_eq box19941_25_gram386_checked box19941_25_gram391_checked

def box19941_25_gram369 : Tree 12 := .split 0 0x0 4 11 (163226658534249) box19941_25_gram370 box19941_25_gram385
private theorem box19941_25_gram369_checked : box19941_25_gram369.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram368_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram369_run box19941_25_gram369_left_eq box19941_25_gram369_right_eq box19941_25_gram370_checked box19941_25_gram385_checked

private def box19941_25_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram368_right.bind (run row19941Orientation.signs 3 0x52b3b253b231))).map Grid.toRows)
private def box19941_25_gram392_run0 : Option (Grid 12) := box19941_25_gram392_run0Rows.map Grid.ofRows
private theorem box19941_25_gram392_run0_eq : (box19941_25_gram368_right.bind (run row19941Orientation.signs 3 0x52b3b253b231)) = box19941_25_gram392_run0 := by decide +kernel

private theorem box19941_25_gram392_run : box19941_25_gram368_right.bind (run row19941Orientation.signs 3 0x52b3b253b231) = box19941_25_gram392_run0 :=
  box19941_25_gram392_run0_eq

def box19941_25_gram392 : Tree 12 := .close 3 0x52b3b253b231
private theorem box19941_25_gram392_checked : box19941_25_gram392.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram368_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram392_run (by decide +kernel)

def box19941_25_gram368 : Tree 12 := .split 0 0x0 3 11 (-72498875745469) box19941_25_gram369 box19941_25_gram392
private theorem box19941_25_gram368_checked : box19941_25_gram368.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram367_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram368_run box19941_25_gram368_left_eq box19941_25_gram368_right_eq box19941_25_gram369_checked box19941_25_gram392_checked

private def box19941_25_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram367_right.bind (run row19941Orientation.signs 1 0xb251))).map Grid.toRows)
private def box19941_25_gram393_run0 : Option (Grid 12) := box19941_25_gram393_run0Rows.map Grid.ofRows
private theorem box19941_25_gram393_run0_eq : (box19941_25_gram367_right.bind (run row19941Orientation.signs 1 0xb251)) = box19941_25_gram393_run0 := by decide +kernel

private theorem box19941_25_gram393_run : box19941_25_gram367_right.bind (run row19941Orientation.signs 1 0xb251) = box19941_25_gram393_run0 :=
  box19941_25_gram393_run0_eq

private def box19941_25_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram393_run0 0 0 3 11 (-72498875745469) false).map Grid.toRows)
private def box19941_25_gram393_left : Option (Grid 12) := box19941_25_gram393_leftRows.map Grid.ofRows
private theorem box19941_25_gram393_left_eq : splitChild? row19941Orientation.signs box19941_25_gram393_run0 0 0 3 11 (-72498875745469) false = box19941_25_gram393_left := by decide +kernel

private def box19941_25_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram393_run0 0 0 3 11 (-72498875745469) true).map Grid.toRows)
private def box19941_25_gram393_right : Option (Grid 12) := box19941_25_gram393_rightRows.map Grid.ofRows
private theorem box19941_25_gram393_right_eq : splitChild? row19941Orientation.signs box19941_25_gram393_run0 0 0 3 11 (-72498875745469) true = box19941_25_gram393_right := by decide +kernel

private theorem box19941_25_gram394_run : box19941_25_gram393_left.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram393_left :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram393_left

private def box19941_25_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram393_left 0 0 4 11 (163226658534249) false).map Grid.toRows)
private def box19941_25_gram394_left : Option (Grid 12) := box19941_25_gram394_leftRows.map Grid.ofRows
private theorem box19941_25_gram394_left_eq : splitChild? row19941Orientation.signs box19941_25_gram393_left 0 0 4 11 (163226658534249) false = box19941_25_gram394_left := by decide +kernel

private def box19941_25_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram393_left 0 0 4 11 (163226658534249) true).map Grid.toRows)
private def box19941_25_gram394_right : Option (Grid 12) := box19941_25_gram394_rightRows.map Grid.ofRows
private theorem box19941_25_gram394_right_eq : splitChild? row19941Orientation.signs box19941_25_gram393_left 0 0 4 11 (163226658534249) true = box19941_25_gram394_right := by decide +kernel

private theorem box19941_25_gram395_run : box19941_25_gram394_left.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram394_left :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram394_left

private def box19941_25_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram394_left 0 0 1 11 (95180821442663) false).map Grid.toRows)
private def box19941_25_gram395_left : Option (Grid 12) := box19941_25_gram395_leftRows.map Grid.ofRows
private theorem box19941_25_gram395_left_eq : splitChild? row19941Orientation.signs box19941_25_gram394_left 0 0 1 11 (95180821442663) false = box19941_25_gram395_left := by decide +kernel

private def box19941_25_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram394_left 0 0 1 11 (95180821442663) true).map Grid.toRows)
private def box19941_25_gram395_right : Option (Grid 12) := box19941_25_gram395_rightRows.map Grid.ofRows
private theorem box19941_25_gram395_right_eq : splitChild? row19941Orientation.signs box19941_25_gram394_left 0 0 1 11 (95180821442663) true = box19941_25_gram395_right := by decide +kernel

private def box19941_25_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram395_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_25_gram396_run0 : Option (Grid 12) := box19941_25_gram396_run0Rows.map Grid.ofRows
private theorem box19941_25_gram396_run0_eq : (box19941_25_gram395_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_25_gram396_run0 := by decide +kernel

private theorem box19941_25_gram396_run : box19941_25_gram395_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_25_gram396_run0 :=
  box19941_25_gram396_run0_eq

private def box19941_25_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram396_run0 0 0 3 11 (-95180821442664) false).map Grid.toRows)
private def box19941_25_gram396_left : Option (Grid 12) := box19941_25_gram396_leftRows.map Grid.ofRows
private theorem box19941_25_gram396_left_eq : splitChild? row19941Orientation.signs box19941_25_gram396_run0 0 0 3 11 (-95180821442664) false = box19941_25_gram396_left := by decide +kernel

private def box19941_25_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram396_run0 0 0 3 11 (-95180821442664) true).map Grid.toRows)
private def box19941_25_gram396_right : Option (Grid 12) := box19941_25_gram396_rightRows.map Grid.ofRows
private theorem box19941_25_gram396_right_eq : splitChild? row19941Orientation.signs box19941_25_gram396_run0 0 0 3 11 (-95180821442664) true = box19941_25_gram396_right := by decide +kernel

private def box19941_25_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram396_left.bind (run row19941Orientation.signs 9 0xb47174ba71bab7a474b1b7a1b74174bab731))).map Grid.toRows)
private def box19941_25_gram397_run0 : Option (Grid 12) := box19941_25_gram397_run0Rows.map Grid.ofRows
private theorem box19941_25_gram397_run0_eq : (box19941_25_gram396_left.bind (run row19941Orientation.signs 9 0xb47174ba71bab7a474b1b7a1b74174bab731)) = box19941_25_gram397_run0 := by decide +kernel

private theorem box19941_25_gram397_run : box19941_25_gram396_left.bind (run row19941Orientation.signs 9 0xb47174ba71bab7a474b1b7a1b74174bab731) = box19941_25_gram397_run0 :=
  box19941_25_gram397_run0_eq

def box19941_25_gram397 : Tree 12 := .close 9 0xb47174ba71bab7a474b1b7a1b74174bab731
private theorem box19941_25_gram397_checked : box19941_25_gram397.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram396_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram397_run (by decide +kernel)

private def box19941_25_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram396_right.bind (run row19941Orientation.signs 8 0xb2312130321021b5b253b251215353b1))).map Grid.toRows)
private def box19941_25_gram398_run0 : Option (Grid 12) := box19941_25_gram398_run0Rows.map Grid.ofRows
private theorem box19941_25_gram398_run0_eq : (box19941_25_gram396_right.bind (run row19941Orientation.signs 8 0xb2312130321021b5b253b251215353b1)) = box19941_25_gram398_run0 := by decide +kernel

private theorem box19941_25_gram398_run : box19941_25_gram396_right.bind (run row19941Orientation.signs 8 0xb2312130321021b5b253b251215353b1) = box19941_25_gram398_run0 :=
  box19941_25_gram398_run0_eq

def box19941_25_gram398 : Tree 12 := .close 8 0xb2312130321021b5b253b251215353b1
private theorem box19941_25_gram398_checked : box19941_25_gram398.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram396_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram398_run (by decide +kernel)

def box19941_25_gram396 : Tree 12 := .split 1 0xa1b4 3 11 (-95180821442664) box19941_25_gram397 box19941_25_gram398
private theorem box19941_25_gram396_checked : box19941_25_gram396.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram395_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram396_run box19941_25_gram396_left_eq box19941_25_gram396_right_eq box19941_25_gram397_checked box19941_25_gram398_checked

private def box19941_25_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram395_right.bind (run row19941Orientation.signs 32 0x729197619261726121306120321061b960b9b6a72196a674917490626152653263919081647192719041973181b961b9b6a76194b674a6749174725364b993b864a797b4b974b671b74174bab74174bab74174bab051b731))).map Grid.toRows)
private def box19941_25_gram399_run0 : Option (Grid 12) := box19941_25_gram399_run0Rows.map Grid.ofRows
private theorem box19941_25_gram399_run0_eq : (box19941_25_gram395_right.bind (run row19941Orientation.signs 32 0x729197619261726121306120321061b960b9b6a72196a674917490626152653263919081647192719041973181b961b9b6a76194b674a6749174725364b993b864a797b4b974b671b74174bab74174bab74174bab051b731)) = box19941_25_gram399_run0 := by decide +kernel

private def box19941_25_gram399_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram399_run0.bind (run row19941Orientation.signs 12 0x729197619261726121306120321061b960b9b6a72196a674))).map Grid.toRows)
private def box19941_25_gram399_run32 : Option (Grid 12) := box19941_25_gram399_run32Rows.map Grid.ofRows
private theorem box19941_25_gram399_run32_eq : (box19941_25_gram399_run0.bind (run row19941Orientation.signs 12 0x729197619261726121306120321061b960b9b6a72196a674)) = box19941_25_gram399_run32 := by decide +kernel

private theorem box19941_25_gram399_run : box19941_25_gram395_right.bind (run row19941Orientation.signs 44 0x729197619261726121306120321061b960b9b6a72196a674917490626152653263919081647192719041973181b961b9b6a76194b674a6749174725364b993b864a797b4b974b671b74174bab74174bab74174bab051b731) = box19941_25_gram399_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0x729197619261726121306120321061b960b9b6a72196a674917490626152653263919081647192719041973181b961b9b6a76194b674a6749174725364b993b864a797b4b974b671b74174bab74174bab74174bab051b731 box19941_25_gram399_run0_eq (box19941_25_gram399_run32_eq)

def box19941_25_gram399 : Tree 12 := .close 44 0x729197619261726121306120321061b960b9b6a72196a674917490626152653263919081647192719041973181b961b9b6a76194b674a6749174725364b993b864a797b4b974b671b74174bab74174bab74174bab051b731
private theorem box19941_25_gram399_checked : box19941_25_gram399.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram395_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram399_run (by decide +kernel)

def box19941_25_gram395 : Tree 12 := .split 0 0x0 1 11 (95180821442663) box19941_25_gram396 box19941_25_gram399
private theorem box19941_25_gram395_checked : box19941_25_gram395.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram394_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram395_run box19941_25_gram395_left_eq box19941_25_gram395_right_eq box19941_25_gram396_checked box19941_25_gram399_checked

private theorem box19941_25_gram400_run : box19941_25_gram394_right.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram394_right :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram394_right

private def box19941_25_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram394_right 0 0 1 11 (95180821442663) false).map Grid.toRows)
private def box19941_25_gram400_left : Option (Grid 12) := box19941_25_gram400_leftRows.map Grid.ofRows
private theorem box19941_25_gram400_left_eq : splitChild? row19941Orientation.signs box19941_25_gram394_right 0 0 1 11 (95180821442663) false = box19941_25_gram400_left := by decide +kernel

private def box19941_25_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram394_right 0 0 1 11 (95180821442663) true).map Grid.toRows)
private def box19941_25_gram400_right : Option (Grid 12) := box19941_25_gram400_rightRows.map Grid.ofRows
private theorem box19941_25_gram400_right_eq : splitChild? row19941Orientation.signs box19941_25_gram394_right 0 0 1 11 (95180821442663) true = box19941_25_gram400_right := by decide +kernel

private def box19941_25_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram400_left.bind (run row19941Orientation.signs 8 0xa5b19541a9b4a1b4b48091b454b1b051))).map Grid.toRows)
private def box19941_25_gram401_run0 : Option (Grid 12) := box19941_25_gram401_run0Rows.map Grid.ofRows
private theorem box19941_25_gram401_run0_eq : (box19941_25_gram400_left.bind (run row19941Orientation.signs 8 0xa5b19541a9b4a1b4b48091b454b1b051)) = box19941_25_gram401_run0 := by decide +kernel

private theorem box19941_25_gram401_run : box19941_25_gram400_left.bind (run row19941Orientation.signs 8 0xa5b19541a9b4a1b4b48091b454b1b051) = box19941_25_gram401_run0 :=
  box19941_25_gram401_run0_eq

private def box19941_25_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram401_run0 0 0 3 11 (-95180821442664) false).map Grid.toRows)
private def box19941_25_gram401_left : Option (Grid 12) := box19941_25_gram401_leftRows.map Grid.ofRows
private theorem box19941_25_gram401_left_eq : splitChild? row19941Orientation.signs box19941_25_gram401_run0 0 0 3 11 (-95180821442664) false = box19941_25_gram401_left := by decide +kernel

private def box19941_25_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram401_run0 0 0 3 11 (-95180821442664) true).map Grid.toRows)
private def box19941_25_gram401_right : Option (Grid 12) := box19941_25_gram401_rightRows.map Grid.ofRows
private theorem box19941_25_gram401_right_eq : splitChild? row19941Orientation.signs box19941_25_gram401_run0 0 0 3 11 (-95180821442664) true = box19941_25_gram401_right := by decide +kernel

private def box19941_25_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram401_left.bind (run row19941Orientation.signs 13 0x95b795a7a59797b475a4b794b974a9749741754174ba74b9b731))).map Grid.toRows)
private def box19941_25_gram402_run0 : Option (Grid 12) := box19941_25_gram402_run0Rows.map Grid.ofRows
private theorem box19941_25_gram402_run0_eq : (box19941_25_gram401_left.bind (run row19941Orientation.signs 13 0x95b795a7a59797b475a4b794b974a9749741754174ba74b9b731)) = box19941_25_gram402_run0 := by decide +kernel

private theorem box19941_25_gram402_run : box19941_25_gram401_left.bind (run row19941Orientation.signs 13 0x95b795a7a59797b475a4b794b974a9749741754174ba74b9b731) = box19941_25_gram402_run0 :=
  box19941_25_gram402_run0_eq

def box19941_25_gram402 : Tree 12 := .close 13 0x95b795a7a59797b475a4b794b974a9749741754174ba74b9b731
private theorem box19941_25_gram402_checked : box19941_25_gram402.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram401_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram402_run (by decide +kernel)

private def box19941_25_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram401_right.bind (run row19941Orientation.signs 8 0xb2312130321021b5b253b251215353b1))).map Grid.toRows)
private def box19941_25_gram403_run0 : Option (Grid 12) := box19941_25_gram403_run0Rows.map Grid.ofRows
private theorem box19941_25_gram403_run0_eq : (box19941_25_gram401_right.bind (run row19941Orientation.signs 8 0xb2312130321021b5b253b251215353b1)) = box19941_25_gram403_run0 := by decide +kernel

private theorem box19941_25_gram403_run : box19941_25_gram401_right.bind (run row19941Orientation.signs 8 0xb2312130321021b5b253b251215353b1) = box19941_25_gram403_run0 :=
  box19941_25_gram403_run0_eq

def box19941_25_gram403 : Tree 12 := .close 8 0xb2312130321021b5b253b251215353b1
private theorem box19941_25_gram403_checked : box19941_25_gram403.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram401_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram403_run (by decide +kernel)

def box19941_25_gram401 : Tree 12 := .split 8 0xa5b19541a9b4a1b4b48091b454b1b051 3 11 (-95180821442664) box19941_25_gram402 box19941_25_gram403
private theorem box19941_25_gram401_checked : box19941_25_gram401.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram400_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram401_run box19941_25_gram401_left_eq box19941_25_gram401_right_eq box19941_25_gram402_checked box19941_25_gram403_checked

private def box19941_25_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram400_right.bind (run row19941Orientation.signs 17 0xb974b7a1b741974174bab741b48074baa1b491b4b7a44051b48074ba54b1b051b731))).map Grid.toRows)
private def box19941_25_gram404_run0 : Option (Grid 12) := box19941_25_gram404_run0Rows.map Grid.ofRows
private theorem box19941_25_gram404_run0_eq : (box19941_25_gram400_right.bind (run row19941Orientation.signs 17 0xb974b7a1b741974174bab741b48074baa1b491b4b7a44051b48074ba54b1b051b731)) = box19941_25_gram404_run0 := by decide +kernel

private theorem box19941_25_gram404_run : box19941_25_gram400_right.bind (run row19941Orientation.signs 17 0xb974b7a1b741974174bab741b48074baa1b491b4b7a44051b48074ba54b1b051b731) = box19941_25_gram404_run0 :=
  box19941_25_gram404_run0_eq

def box19941_25_gram404 : Tree 12 := .close 17 0xb974b7a1b741974174bab741b48074baa1b491b4b7a44051b48074ba54b1b051b731
private theorem box19941_25_gram404_checked : box19941_25_gram404.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram400_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram404_run (by decide +kernel)

def box19941_25_gram400 : Tree 12 := .split 0 0x0 1 11 (95180821442663) box19941_25_gram401 box19941_25_gram404
private theorem box19941_25_gram400_checked : box19941_25_gram400.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram394_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram400_run box19941_25_gram400_left_eq box19941_25_gram400_right_eq box19941_25_gram401_checked box19941_25_gram404_checked

def box19941_25_gram394 : Tree 12 := .split 0 0x0 4 11 (163226658534249) box19941_25_gram395 box19941_25_gram400
private theorem box19941_25_gram394_checked : box19941_25_gram394.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram393_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram394_run box19941_25_gram394_left_eq box19941_25_gram394_right_eq box19941_25_gram395_checked box19941_25_gram400_checked

private def box19941_25_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram393_right.bind (run row19941Orientation.signs 6 0xb152b2312130321021b5b253))).map Grid.toRows)
private def box19941_25_gram405_run0 : Option (Grid 12) := box19941_25_gram405_run0Rows.map Grid.ofRows
private theorem box19941_25_gram405_run0_eq : (box19941_25_gram393_right.bind (run row19941Orientation.signs 6 0xb152b2312130321021b5b253)) = box19941_25_gram405_run0 := by decide +kernel

private theorem box19941_25_gram405_run : box19941_25_gram393_right.bind (run row19941Orientation.signs 6 0xb152b2312130321021b5b253) = box19941_25_gram405_run0 :=
  box19941_25_gram405_run0_eq

def box19941_25_gram405 : Tree 12 := .close 6 0xb152b2312130321021b5b253
private theorem box19941_25_gram405_checked : box19941_25_gram405.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram393_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram405_run (by decide +kernel)

def box19941_25_gram393 : Tree 12 := .split 1 0xb251 3 11 (-72498875745469) box19941_25_gram394 box19941_25_gram405
private theorem box19941_25_gram393_checked : box19941_25_gram393.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram367_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram393_run box19941_25_gram393_left_eq box19941_25_gram393_right_eq box19941_25_gram394_checked box19941_25_gram405_checked

def box19941_25_gram367 : Tree 12 := .split 0 0x0 1 11 (72498875745468) box19941_25_gram368 box19941_25_gram393
theorem box19941_25_gram367_checked : box19941_25_gram367.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram213_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram367_run box19941_25_gram367_left_eq box19941_25_gram367_right_eq box19941_25_gram368_checked box19941_25_gram393_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
