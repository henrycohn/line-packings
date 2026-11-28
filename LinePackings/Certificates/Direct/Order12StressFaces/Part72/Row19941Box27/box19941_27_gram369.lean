module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.Bounds

/-! # Gram checks for row 19941 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_27_gram369_run : box19941_27_gram197_right.bind (run row19941Orientation.signs 0 0x0) = box19941_27_gram197_right :=
  run_from_zero row19941Orientation.signs 0 box19941_27_gram197_right

private def box19941_27_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram197_right 0 0 3 11 (-73412560012547) false).map Grid.toRows)
private def box19941_27_gram369_left : Option (Grid 12) := box19941_27_gram369_leftRows.map Grid.ofRows
private theorem box19941_27_gram369_left_eq : splitChild? row19941Orientation.signs box19941_27_gram197_right 0 0 3 11 (-73412560012547) false = box19941_27_gram369_left := by decide +kernel

private def box19941_27_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram197_right 0 0 3 11 (-73412560012547) true).map Grid.toRows)
private def box19941_27_gram369_right : Option (Grid 12) := box19941_27_gram369_rightRows.map Grid.ofRows
private theorem box19941_27_gram369_right_eq : splitChild? row19941Orientation.signs box19941_27_gram197_right 0 0 3 11 (-73412560012547) true = box19941_27_gram369_right := by decide +kernel

private theorem box19941_27_gram370_run : box19941_27_gram369_left.bind (run row19941Orientation.signs 0 0x0) = box19941_27_gram369_left :=
  run_from_zero row19941Orientation.signs 0 box19941_27_gram369_left

private def box19941_27_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram369_left 0 0 4 11 (163777510561230) false).map Grid.toRows)
private def box19941_27_gram370_left : Option (Grid 12) := box19941_27_gram370_leftRows.map Grid.ofRows
private theorem box19941_27_gram370_left_eq : splitChild? row19941Orientation.signs box19941_27_gram369_left 0 0 4 11 (163777510561230) false = box19941_27_gram370_left := by decide +kernel

private def box19941_27_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram369_left 0 0 4 11 (163777510561230) true).map Grid.toRows)
private def box19941_27_gram370_right : Option (Grid 12) := box19941_27_gram370_rightRows.map Grid.ofRows
private theorem box19941_27_gram370_right_eq : splitChild? row19941Orientation.signs box19941_27_gram369_left 0 0 4 11 (163777510561230) true = box19941_27_gram370_right := by decide +kernel

private theorem box19941_27_gram371_run : box19941_27_gram370_left.bind (run row19941Orientation.signs 0 0x0) = box19941_27_gram370_left :=
  run_from_zero row19941Orientation.signs 0 box19941_27_gram370_left

private def box19941_27_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram370_left 0 0 1 11 (73412560012546) false).map Grid.toRows)
private def box19941_27_gram371_left : Option (Grid 12) := box19941_27_gram371_leftRows.map Grid.ofRows
private theorem box19941_27_gram371_left_eq : splitChild? row19941Orientation.signs box19941_27_gram370_left 0 0 1 11 (73412560012546) false = box19941_27_gram371_left := by decide +kernel

private def box19941_27_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram370_left 0 0 1 11 (73412560012546) true).map Grid.toRows)
private def box19941_27_gram371_right : Option (Grid 12) := box19941_27_gram371_rightRows.map Grid.ofRows
private theorem box19941_27_gram371_right_eq : splitChild? row19941Orientation.signs box19941_27_gram370_left 0 0 1 11 (73412560012546) true = box19941_27_gram371_right := by decide +kernel

private theorem box19941_27_gram372_run : box19941_27_gram371_left.bind (run row19941Orientation.signs 0 0x0) = box19941_27_gram371_left :=
  run_from_zero row19941Orientation.signs 0 box19941_27_gram371_left

private def box19941_27_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram371_left 0 0 1 11 (50821322375375) false).map Grid.toRows)
private def box19941_27_gram372_left : Option (Grid 12) := box19941_27_gram372_leftRows.map Grid.ofRows
private theorem box19941_27_gram372_left_eq : splitChild? row19941Orientation.signs box19941_27_gram371_left 0 0 1 11 (50821322375375) false = box19941_27_gram372_left := by decide +kernel

private def box19941_27_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram371_left 0 0 1 11 (50821322375375) true).map Grid.toRows)
private def box19941_27_gram372_right : Option (Grid 12) := box19941_27_gram372_rightRows.map Grid.ofRows
private theorem box19941_27_gram372_right_eq : splitChild? row19941Orientation.signs box19941_27_gram371_left 0 0 1 11 (50821322375375) true = box19941_27_gram372_right := by decide +kernel

private def box19941_27_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram372_left.bind (run row19941Orientation.signs 11 0x432143b0652042b55041b21040b1b031b05254b1b251))).map Grid.toRows)
private def box19941_27_gram373_run0 : Option (Grid 12) := box19941_27_gram373_run0Rows.map Grid.ofRows
private theorem box19941_27_gram373_run0_eq : (box19941_27_gram372_left.bind (run row19941Orientation.signs 11 0x432143b0652042b55041b21040b1b031b05254b1b251)) = box19941_27_gram373_run0 := by decide +kernel

private theorem box19941_27_gram373_run : box19941_27_gram372_left.bind (run row19941Orientation.signs 11 0x432143b0652042b55041b21040b1b031b05254b1b251) = box19941_27_gram373_run0 :=
  box19941_27_gram373_run0_eq

private def box19941_27_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram373_run0 0 0 3 11 (-96003797649718) false).map Grid.toRows)
private def box19941_27_gram373_left : Option (Grid 12) := box19941_27_gram373_leftRows.map Grid.ofRows
private theorem box19941_27_gram373_left_eq : splitChild? row19941Orientation.signs box19941_27_gram373_run0 0 0 3 11 (-96003797649718) false = box19941_27_gram373_left := by decide +kernel

private def box19941_27_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram373_run0 0 0 3 11 (-96003797649718) true).map Grid.toRows)
private def box19941_27_gram373_right : Option (Grid 12) := box19941_27_gram373_rightRows.map Grid.ofRows
private theorem box19941_27_gram373_right_eq : splitChild? row19941Orientation.signs box19941_27_gram373_run0 0 0 3 11 (-96003797649718) true = box19941_27_gram373_right := by decide +kernel

private def box19941_27_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram373_left.bind (run row19941Orientation.signs 1 0x6320))).map Grid.toRows)
private def box19941_27_gram374_run0 : Option (Grid 12) := box19941_27_gram374_run0Rows.map Grid.ofRows
private theorem box19941_27_gram374_run0_eq : (box19941_27_gram373_left.bind (run row19941Orientation.signs 1 0x6320)) = box19941_27_gram374_run0 := by decide +kernel

private theorem box19941_27_gram374_run : box19941_27_gram373_left.bind (run row19941Orientation.signs 1 0x6320) = box19941_27_gram374_run0 :=
  box19941_27_gram374_run0_eq

private def box19941_27_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram374_run0 0 0 4 11 (141186272924059) false).map Grid.toRows)
private def box19941_27_gram374_left : Option (Grid 12) := box19941_27_gram374_leftRows.map Grid.ofRows
private theorem box19941_27_gram374_left_eq : splitChild? row19941Orientation.signs box19941_27_gram374_run0 0 0 4 11 (141186272924059) false = box19941_27_gram374_left := by decide +kernel

private def box19941_27_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram374_run0 0 0 4 11 (141186272924059) true).map Grid.toRows)
private def box19941_27_gram374_right : Option (Grid 12) := box19941_27_gram374_rightRows.map Grid.ofRows
private theorem box19941_27_gram374_right_eq : splitChild? row19941Orientation.signs box19941_27_gram374_run0 0 0 4 11 (141186272924059) true = box19941_27_gram374_right := by decide +kernel

private def box19941_27_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram374_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_27_gram375_run0 : Option (Grid 12) := box19941_27_gram375_run0Rows.map Grid.ofRows
private theorem box19941_27_gram375_run0_eq : (box19941_27_gram374_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_27_gram375_run0 := by decide +kernel

private theorem box19941_27_gram375_run : box19941_27_gram374_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_27_gram375_run0 :=
  box19941_27_gram375_run0_eq

private def box19941_27_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram375_run0 0 0 1 11 (39525703556789) false).map Grid.toRows)
private def box19941_27_gram375_left : Option (Grid 12) := box19941_27_gram375_leftRows.map Grid.ofRows
private theorem box19941_27_gram375_left_eq : splitChild? row19941Orientation.signs box19941_27_gram375_run0 0 0 1 11 (39525703556789) false = box19941_27_gram375_left := by decide +kernel

private def box19941_27_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram375_run0 0 0 1 11 (39525703556789) true).map Grid.toRows)
private def box19941_27_gram375_right : Option (Grid 12) := box19941_27_gram375_rightRows.map Grid.ofRows
private theorem box19941_27_gram375_right_eq : splitChild? row19941Orientation.signs box19941_27_gram375_run0 0 0 1 11 (39525703556789) true = box19941_27_gram375_right := by decide +kernel

private def box19941_27_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram375_left.bind (run row19941Orientation.signs 7 0xb45353626532324042b554b143b1))).map Grid.toRows)
private def box19941_27_gram376_run0 : Option (Grid 12) := box19941_27_gram376_run0Rows.map Grid.ofRows
private theorem box19941_27_gram376_run0_eq : (box19941_27_gram375_left.bind (run row19941Orientation.signs 7 0xb45353626532324042b554b143b1)) = box19941_27_gram376_run0 := by decide +kernel

private theorem box19941_27_gram376_run : box19941_27_gram375_left.bind (run row19941Orientation.signs 7 0xb45353626532324042b554b143b1) = box19941_27_gram376_run0 :=
  box19941_27_gram376_run0_eq

def box19941_27_gram376 : Tree 12 := .close 7 0xb45353626532324042b554b143b1
private theorem box19941_27_gram376_checked : box19941_27_gram376.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram375_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram376_run (by decide +kernel)

private def box19941_27_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram375_right.bind (run row19941Orientation.signs 6 0x73b0b73070b370b1b7a1b051))).map Grid.toRows)
private def box19941_27_gram377_run0 : Option (Grid 12) := box19941_27_gram377_run0Rows.map Grid.ofRows
private theorem box19941_27_gram377_run0_eq : (box19941_27_gram375_right.bind (run row19941Orientation.signs 6 0x73b0b73070b370b1b7a1b051)) = box19941_27_gram377_run0 := by decide +kernel

private theorem box19941_27_gram377_run : box19941_27_gram375_right.bind (run row19941Orientation.signs 6 0x73b0b73070b370b1b7a1b051) = box19941_27_gram377_run0 :=
  box19941_27_gram377_run0_eq

def box19941_27_gram377 : Tree 12 := .close 6 0x73b0b73070b370b1b7a1b051
private theorem box19941_27_gram377_checked : box19941_27_gram377.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram375_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram377_run (by decide +kernel)

def box19941_27_gram375 : Tree 12 := .split 1 0xa1b4 1 11 (39525703556789) box19941_27_gram376 box19941_27_gram377
private theorem box19941_27_gram375_checked : box19941_27_gram375.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram374_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram375_run box19941_27_gram375_left_eq box19941_27_gram375_right_eq box19941_27_gram376_checked box19941_27_gram377_checked

private def box19941_27_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram374_right.bind (run row19941Orientation.signs 17 0xa175a5b475b475a474b354b3b45353626532b7a13240431042b5a5b4a1b454b140b1))).map Grid.toRows)
private def box19941_27_gram378_run0 : Option (Grid 12) := box19941_27_gram378_run0Rows.map Grid.ofRows
private theorem box19941_27_gram378_run0_eq : (box19941_27_gram374_right.bind (run row19941Orientation.signs 17 0xa175a5b475b475a474b354b3b45353626532b7a13240431042b5a5b4a1b454b140b1)) = box19941_27_gram378_run0 := by decide +kernel

private theorem box19941_27_gram378_run : box19941_27_gram374_right.bind (run row19941Orientation.signs 17 0xa175a5b475b475a474b354b3b45353626532b7a13240431042b5a5b4a1b454b140b1) = box19941_27_gram378_run0 :=
  box19941_27_gram378_run0_eq

def box19941_27_gram378 : Tree 12 := .close 17 0xa175a5b475b475a474b354b3b45353626532b7a13240431042b5a5b4a1b454b140b1
private theorem box19941_27_gram378_checked : box19941_27_gram378.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram374_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram378_run (by decide +kernel)

def box19941_27_gram374 : Tree 12 := .split 1 0x6320 4 11 (141186272924059) box19941_27_gram375 box19941_27_gram378
private theorem box19941_27_gram374_checked : box19941_27_gram374.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram373_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram374_run box19941_27_gram374_left_eq box19941_27_gram374_right_eq box19941_27_gram375_checked box19941_27_gram378_checked

private def box19941_27_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram373_right.bind (run row19941Orientation.signs 4 0x43b554b3b45343b1))).map Grid.toRows)
private def box19941_27_gram379_run0 : Option (Grid 12) := box19941_27_gram379_run0Rows.map Grid.ofRows
private theorem box19941_27_gram379_run0_eq : (box19941_27_gram373_right.bind (run row19941Orientation.signs 4 0x43b554b3b45343b1)) = box19941_27_gram379_run0 := by decide +kernel

private theorem box19941_27_gram379_run : box19941_27_gram373_right.bind (run row19941Orientation.signs 4 0x43b554b3b45343b1) = box19941_27_gram379_run0 :=
  box19941_27_gram379_run0_eq

def box19941_27_gram379 : Tree 12 := .close 4 0x43b554b3b45343b1
private theorem box19941_27_gram379_checked : box19941_27_gram379.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram373_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram379_run (by decide +kernel)

def box19941_27_gram373 : Tree 12 := .split 11 0x432143b0652042b55041b21040b1b031b05254b1b251 3 11 (-96003797649718) box19941_27_gram374 box19941_27_gram379
private theorem box19941_27_gram373_checked : box19941_27_gram373.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram372_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram373_run box19941_27_gram373_left_eq box19941_27_gram373_right_eq box19941_27_gram374_checked box19941_27_gram379_checked

private def box19941_27_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram372_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_27_gram380_run0 : Option (Grid 12) := box19941_27_gram380_run0Rows.map Grid.ofRows
private theorem box19941_27_gram380_run0_eq : (box19941_27_gram372_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_27_gram380_run0 := by decide +kernel

private theorem box19941_27_gram380_run : box19941_27_gram372_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_27_gram380_run0 :=
  box19941_27_gram380_run0_eq

private def box19941_27_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram380_run0 0 0 3 11 (-96003797649718) false).map Grid.toRows)
private def box19941_27_gram380_left : Option (Grid 12) := box19941_27_gram380_leftRows.map Grid.ofRows
private theorem box19941_27_gram380_left_eq : splitChild? row19941Orientation.signs box19941_27_gram380_run0 0 0 3 11 (-96003797649718) false = box19941_27_gram380_left := by decide +kernel

private def box19941_27_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram380_run0 0 0 3 11 (-96003797649718) true).map Grid.toRows)
private def box19941_27_gram380_right : Option (Grid 12) := box19941_27_gram380_rightRows.map Grid.ofRows
private theorem box19941_27_gram380_right_eq : splitChild? row19941Orientation.signs box19941_27_gram380_run0 0 0 3 11 (-96003797649718) true = box19941_27_gram380_right := by decide +kernel

private def box19941_27_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram380_left.bind (run row19941Orientation.signs 2 0x74bab731))).map Grid.toRows)
private def box19941_27_gram381_run0 : Option (Grid 12) := box19941_27_gram381_run0Rows.map Grid.ofRows
private theorem box19941_27_gram381_run0_eq : (box19941_27_gram380_left.bind (run row19941Orientation.signs 2 0x74bab731)) = box19941_27_gram381_run0 := by decide +kernel

private theorem box19941_27_gram381_run : box19941_27_gram380_left.bind (run row19941Orientation.signs 2 0x74bab731) = box19941_27_gram381_run0 :=
  box19941_27_gram381_run0_eq

private def box19941_27_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram381_run0 0 0 4 11 (141186272924059) false).map Grid.toRows)
private def box19941_27_gram381_left : Option (Grid 12) := box19941_27_gram381_leftRows.map Grid.ofRows
private theorem box19941_27_gram381_left_eq : splitChild? row19941Orientation.signs box19941_27_gram381_run0 0 0 4 11 (141186272924059) false = box19941_27_gram381_left := by decide +kernel

private def box19941_27_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram381_run0 0 0 4 11 (141186272924059) true).map Grid.toRows)
private def box19941_27_gram381_right : Option (Grid 12) := box19941_27_gram381_rightRows.map Grid.ofRows
private theorem box19941_27_gram381_right_eq : splitChild? row19941Orientation.signs box19941_27_gram381_run0 0 0 4 11 (141186272924059) true = box19941_27_gram381_right := by decide +kernel

private def box19941_27_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram381_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_27_gram382_run0 : Option (Grid 12) := box19941_27_gram382_run0Rows.map Grid.ofRows
private theorem box19941_27_gram382_run0_eq : (box19941_27_gram381_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_27_gram382_run0 := by decide +kernel

private theorem box19941_27_gram382_run : box19941_27_gram381_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_27_gram382_run0 :=
  box19941_27_gram382_run0_eq

private def box19941_27_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram382_run0 0 0 1 11 (62116941193960) false).map Grid.toRows)
private def box19941_27_gram382_left : Option (Grid 12) := box19941_27_gram382_leftRows.map Grid.ofRows
private theorem box19941_27_gram382_left_eq : splitChild? row19941Orientation.signs box19941_27_gram382_run0 0 0 1 11 (62116941193960) false = box19941_27_gram382_left := by decide +kernel

private def box19941_27_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram382_run0 0 0 1 11 (62116941193960) true).map Grid.toRows)
private def box19941_27_gram382_right : Option (Grid 12) := box19941_27_gram382_rightRows.map Grid.ofRows
private theorem box19941_27_gram382_right_eq : splitChild? row19941Orientation.signs box19941_27_gram382_run0 0 0 1 11 (62116941193960) true = box19941_27_gram382_right := by decide +kernel

private def box19941_27_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram382_left.bind (run row19941Orientation.signs 7 0x71b575b471b3753254b172b1b7a1))).map Grid.toRows)
private def box19941_27_gram383_run0 : Option (Grid 12) := box19941_27_gram383_run0Rows.map Grid.ofRows
private theorem box19941_27_gram383_run0_eq : (box19941_27_gram382_left.bind (run row19941Orientation.signs 7 0x71b575b471b3753254b172b1b7a1)) = box19941_27_gram383_run0 := by decide +kernel

private theorem box19941_27_gram383_run : box19941_27_gram382_left.bind (run row19941Orientation.signs 7 0x71b575b471b3753254b172b1b7a1) = box19941_27_gram383_run0 :=
  box19941_27_gram383_run0_eq

def box19941_27_gram383 : Tree 12 := .close 7 0x71b575b471b3753254b172b1b7a1
private theorem box19941_27_gram383_checked : box19941_27_gram383.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram382_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram383_run (by decide +kernel)

private def box19941_27_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram382_right.bind (run row19941Orientation.signs 7 0xb7a1b74174ba71bab7a474b1b731))).map Grid.toRows)
private def box19941_27_gram384_run0 : Option (Grid 12) := box19941_27_gram384_run0Rows.map Grid.ofRows
private theorem box19941_27_gram384_run0_eq : (box19941_27_gram382_right.bind (run row19941Orientation.signs 7 0xb7a1b74174ba71bab7a474b1b731)) = box19941_27_gram384_run0 := by decide +kernel

private theorem box19941_27_gram384_run : box19941_27_gram382_right.bind (run row19941Orientation.signs 7 0xb7a1b74174ba71bab7a474b1b731) = box19941_27_gram384_run0 :=
  box19941_27_gram384_run0_eq

def box19941_27_gram384 : Tree 12 := .close 7 0xb7a1b74174ba71bab7a474b1b731
private theorem box19941_27_gram384_checked : box19941_27_gram384.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram382_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram384_run (by decide +kernel)

def box19941_27_gram382 : Tree 12 := .split 1 0xa1b4 1 11 (62116941193960) box19941_27_gram383 box19941_27_gram384
private theorem box19941_27_gram382_checked : box19941_27_gram382.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram381_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram382_run box19941_27_gram382_left_eq box19941_27_gram382_right_eq box19941_27_gram383_checked box19941_27_gram384_checked

private def box19941_27_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram381_right.bind (run row19941Orientation.signs 2 0x74baa1b4))).map Grid.toRows)
private def box19941_27_gram385_run0 : Option (Grid 12) := box19941_27_gram385_run0Rows.map Grid.ofRows
private theorem box19941_27_gram385_run0_eq : (box19941_27_gram381_right.bind (run row19941Orientation.signs 2 0x74baa1b4)) = box19941_27_gram385_run0 := by decide +kernel

private theorem box19941_27_gram385_run : box19941_27_gram381_right.bind (run row19941Orientation.signs 2 0x74baa1b4) = box19941_27_gram385_run0 :=
  box19941_27_gram385_run0_eq

private def box19941_27_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram385_run0 0 0 1 11 (62116941193960) false).map Grid.toRows)
private def box19941_27_gram385_left : Option (Grid 12) := box19941_27_gram385_leftRows.map Grid.ofRows
private theorem box19941_27_gram385_left_eq : splitChild? row19941Orientation.signs box19941_27_gram385_run0 0 0 1 11 (62116941193960) false = box19941_27_gram385_left := by decide +kernel

private def box19941_27_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram385_run0 0 0 1 11 (62116941193960) true).map Grid.toRows)
private def box19941_27_gram385_right : Option (Grid 12) := box19941_27_gram385_rightRows.map Grid.ofRows
private theorem box19941_27_gram385_right_eq : splitChild? row19941Orientation.signs box19941_27_gram385_run0 0 0 1 11 (62116941193960) true = box19941_27_gram385_right := by decide +kernel

private def box19941_27_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram385_left.bind (run row19941Orientation.signs 4 0x70b370b1b7a1b051))).map Grid.toRows)
private def box19941_27_gram386_run0 : Option (Grid 12) := box19941_27_gram386_run0Rows.map Grid.ofRows
private theorem box19941_27_gram386_run0_eq : (box19941_27_gram385_left.bind (run row19941Orientation.signs 4 0x70b370b1b7a1b051)) = box19941_27_gram386_run0 := by decide +kernel

private theorem box19941_27_gram386_run : box19941_27_gram385_left.bind (run row19941Orientation.signs 4 0x70b370b1b7a1b051) = box19941_27_gram386_run0 :=
  box19941_27_gram386_run0_eq

def box19941_27_gram386 : Tree 12 := .close 4 0x70b370b1b7a1b051
private theorem box19941_27_gram386_checked : box19941_27_gram386.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram385_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram386_run (by decide +kernel)

private def box19941_27_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram385_right.bind (run row19941Orientation.signs 10 0xb751754174ba71bab7a475a4a5b174b154b1b731))).map Grid.toRows)
private def box19941_27_gram387_run0 : Option (Grid 12) := box19941_27_gram387_run0Rows.map Grid.ofRows
private theorem box19941_27_gram387_run0_eq : (box19941_27_gram385_right.bind (run row19941Orientation.signs 10 0xb751754174ba71bab7a475a4a5b174b154b1b731)) = box19941_27_gram387_run0 := by decide +kernel

private theorem box19941_27_gram387_run : box19941_27_gram385_right.bind (run row19941Orientation.signs 10 0xb751754174ba71bab7a475a4a5b174b154b1b731) = box19941_27_gram387_run0 :=
  box19941_27_gram387_run0_eq

def box19941_27_gram387 : Tree 12 := .close 10 0xb751754174ba71bab7a475a4a5b174b154b1b731
private theorem box19941_27_gram387_checked : box19941_27_gram387.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram385_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram387_run (by decide +kernel)

def box19941_27_gram385 : Tree 12 := .split 2 0x74baa1b4 1 11 (62116941193960) box19941_27_gram386 box19941_27_gram387
private theorem box19941_27_gram385_checked : box19941_27_gram385.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram381_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram385_run box19941_27_gram385_left_eq box19941_27_gram385_right_eq box19941_27_gram386_checked box19941_27_gram387_checked

def box19941_27_gram381 : Tree 12 := .split 2 0x74bab731 4 11 (141186272924059) box19941_27_gram382 box19941_27_gram385
private theorem box19941_27_gram381_checked : box19941_27_gram381.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram380_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram381_run box19941_27_gram381_left_eq box19941_27_gram381_right_eq box19941_27_gram382_checked box19941_27_gram385_checked

private def box19941_27_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram380_right.bind (run row19941Orientation.signs 3 0x20b1b231b031))).map Grid.toRows)
private def box19941_27_gram388_run0 : Option (Grid 12) := box19941_27_gram388_run0Rows.map Grid.ofRows
private theorem box19941_27_gram388_run0_eq : (box19941_27_gram380_right.bind (run row19941Orientation.signs 3 0x20b1b231b031)) = box19941_27_gram388_run0 := by decide +kernel

private theorem box19941_27_gram388_run : box19941_27_gram380_right.bind (run row19941Orientation.signs 3 0x20b1b231b031) = box19941_27_gram388_run0 :=
  box19941_27_gram388_run0_eq

def box19941_27_gram388 : Tree 12 := .close 3 0x20b1b231b031
private theorem box19941_27_gram388_checked : box19941_27_gram388.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram380_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram388_run (by decide +kernel)

def box19941_27_gram380 : Tree 12 := .split 1 0xb051 3 11 (-96003797649718) box19941_27_gram381 box19941_27_gram388
private theorem box19941_27_gram380_checked : box19941_27_gram380.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram372_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram380_run box19941_27_gram380_left_eq box19941_27_gram380_right_eq box19941_27_gram381_checked box19941_27_gram388_checked

def box19941_27_gram372 : Tree 12 := .split 0 0x0 1 11 (50821322375375) box19941_27_gram373 box19941_27_gram380
private theorem box19941_27_gram372_checked : box19941_27_gram372.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram371_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram372_run box19941_27_gram372_left_eq box19941_27_gram372_right_eq box19941_27_gram373_checked box19941_27_gram380_checked

private theorem box19941_27_gram389_run : box19941_27_gram371_right.bind (run row19941Orientation.signs 0 0x0) = box19941_27_gram371_right :=
  run_from_zero row19941Orientation.signs 0 box19941_27_gram371_right

private def box19941_27_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram371_right 0 0 1 11 (96003797649717) false).map Grid.toRows)
private def box19941_27_gram389_left : Option (Grid 12) := box19941_27_gram389_leftRows.map Grid.ofRows
private theorem box19941_27_gram389_left_eq : splitChild? row19941Orientation.signs box19941_27_gram371_right 0 0 1 11 (96003797649717) false = box19941_27_gram389_left := by decide +kernel

private def box19941_27_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram371_right 0 0 1 11 (96003797649717) true).map Grid.toRows)
private def box19941_27_gram389_right : Option (Grid 12) := box19941_27_gram389_rightRows.map Grid.ofRows
private theorem box19941_27_gram389_right_eq : splitChild? row19941Orientation.signs box19941_27_gram371_right 0 0 1 11 (96003797649717) true = box19941_27_gram389_right := by decide +kernel

private def box19941_27_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram389_left.bind (run row19941Orientation.signs 2 0xa1b4b051))).map Grid.toRows)
private def box19941_27_gram390_run0 : Option (Grid 12) := box19941_27_gram390_run0Rows.map Grid.ofRows
private theorem box19941_27_gram390_run0_eq : (box19941_27_gram389_left.bind (run row19941Orientation.signs 2 0xa1b4b051)) = box19941_27_gram390_run0 := by decide +kernel

private theorem box19941_27_gram390_run : box19941_27_gram389_left.bind (run row19941Orientation.signs 2 0xa1b4b051) = box19941_27_gram390_run0 :=
  box19941_27_gram390_run0_eq

private def box19941_27_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram390_run0 0 0 3 11 (-96003797649718) false).map Grid.toRows)
private def box19941_27_gram390_left : Option (Grid 12) := box19941_27_gram390_leftRows.map Grid.ofRows
private theorem box19941_27_gram390_left_eq : splitChild? row19941Orientation.signs box19941_27_gram390_run0 0 0 3 11 (-96003797649718) false = box19941_27_gram390_left := by decide +kernel

private def box19941_27_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram390_run0 0 0 3 11 (-96003797649718) true).map Grid.toRows)
private def box19941_27_gram390_right : Option (Grid 12) := box19941_27_gram390_rightRows.map Grid.ofRows
private theorem box19941_27_gram390_right_eq : splitChild? row19941Orientation.signs box19941_27_gram390_run0 0 0 3 11 (-96003797649718) true = box19941_27_gram390_right := by decide +kernel

private def box19941_27_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram390_left.bind (run row19941Orientation.signs 8 0x74b1b47174ba71bab7a1b74174bab731))).map Grid.toRows)
private def box19941_27_gram391_run0 : Option (Grid 12) := box19941_27_gram391_run0Rows.map Grid.ofRows
private theorem box19941_27_gram391_run0_eq : (box19941_27_gram390_left.bind (run row19941Orientation.signs 8 0x74b1b47174ba71bab7a1b74174bab731)) = box19941_27_gram391_run0 := by decide +kernel

private theorem box19941_27_gram391_run : box19941_27_gram390_left.bind (run row19941Orientation.signs 8 0x74b1b47174ba71bab7a1b74174bab731) = box19941_27_gram391_run0 :=
  box19941_27_gram391_run0_eq

def box19941_27_gram391 : Tree 12 := .close 8 0x74b1b47174ba71bab7a1b74174bab731
private theorem box19941_27_gram391_checked : box19941_27_gram391.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram390_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram391_run (by decide +kernel)

private def box19941_27_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram390_right.bind (run row19941Orientation.signs 1 0xb083))).map Grid.toRows)
private def box19941_27_gram392_run0 : Option (Grid 12) := box19941_27_gram392_run0Rows.map Grid.ofRows
private theorem box19941_27_gram392_run0_eq : (box19941_27_gram390_right.bind (run row19941Orientation.signs 1 0xb083)) = box19941_27_gram392_run0 := by decide +kernel

private theorem box19941_27_gram392_run : box19941_27_gram390_right.bind (run row19941Orientation.signs 1 0xb083) = box19941_27_gram392_run0 :=
  box19941_27_gram392_run0_eq

private def box19941_27_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram392_run0 0 0 4 11 (141186272924059) false).map Grid.toRows)
private def box19941_27_gram392_left : Option (Grid 12) := box19941_27_gram392_leftRows.map Grid.ofRows
private theorem box19941_27_gram392_left_eq : splitChild? row19941Orientation.signs box19941_27_gram392_run0 0 0 4 11 (141186272924059) false = box19941_27_gram392_left := by decide +kernel

private def box19941_27_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram392_run0 0 0 4 11 (141186272924059) true).map Grid.toRows)
private def box19941_27_gram392_right : Option (Grid 12) := box19941_27_gram392_rightRows.map Grid.ofRows
private theorem box19941_27_gram392_right_eq : splitChild? row19941Orientation.signs box19941_27_gram392_run0 0 0 4 11 (141186272924059) true = box19941_27_gram392_right := by decide +kernel

private theorem box19941_27_gram393_run : box19941_27_gram392_left.bind (run row19941Orientation.signs 0 0x0) = box19941_27_gram392_left :=
  run_from_zero row19941Orientation.signs 0 box19941_27_gram392_left

private def box19941_27_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram392_left 0 0 1 11 (84708178831131) false).map Grid.toRows)
private def box19941_27_gram393_left : Option (Grid 12) := box19941_27_gram393_leftRows.map Grid.ofRows
private theorem box19941_27_gram393_left_eq : splitChild? row19941Orientation.signs box19941_27_gram392_left 0 0 1 11 (84708178831131) false = box19941_27_gram393_left := by decide +kernel

private def box19941_27_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram392_left 0 0 1 11 (84708178831131) true).map Grid.toRows)
private def box19941_27_gram393_right : Option (Grid 12) := box19941_27_gram393_rightRows.map Grid.ofRows
private theorem box19941_27_gram393_right_eq : splitChild? row19941Orientation.signs box19941_27_gram392_left 0 0 1 11 (84708178831131) true = box19941_27_gram393_right := by decide +kernel

private def box19941_27_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram393_left.bind (run row19941Orientation.signs 2 0x30b1b031))).map Grid.toRows)
private def box19941_27_gram394_run0 : Option (Grid 12) := box19941_27_gram394_run0Rows.map Grid.ofRows
private theorem box19941_27_gram394_run0_eq : (box19941_27_gram393_left.bind (run row19941Orientation.signs 2 0x30b1b031)) = box19941_27_gram394_run0 := by decide +kernel

private theorem box19941_27_gram394_run : box19941_27_gram393_left.bind (run row19941Orientation.signs 2 0x30b1b031) = box19941_27_gram394_run0 :=
  box19941_27_gram394_run0_eq

def box19941_27_gram394 : Tree 12 := .close 2 0x30b1b031
private theorem box19941_27_gram394_checked : box19941_27_gram394.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram393_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram394_run (by decide +kernel)

private def box19941_27_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram393_right.bind (run row19941Orientation.signs 7 0xb2312130321021b5b25353b1b251))).map Grid.toRows)
private def box19941_27_gram395_run0 : Option (Grid 12) := box19941_27_gram395_run0Rows.map Grid.ofRows
private theorem box19941_27_gram395_run0_eq : (box19941_27_gram393_right.bind (run row19941Orientation.signs 7 0xb2312130321021b5b25353b1b251)) = box19941_27_gram395_run0 := by decide +kernel

private theorem box19941_27_gram395_run : box19941_27_gram393_right.bind (run row19941Orientation.signs 7 0xb2312130321021b5b25353b1b251) = box19941_27_gram395_run0 :=
  box19941_27_gram395_run0_eq

def box19941_27_gram395 : Tree 12 := .close 7 0xb2312130321021b5b25353b1b251
private theorem box19941_27_gram395_checked : box19941_27_gram395.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram393_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram395_run (by decide +kernel)

def box19941_27_gram393 : Tree 12 := .split 0 0x0 1 11 (84708178831131) box19941_27_gram394 box19941_27_gram395
private theorem box19941_27_gram393_checked : box19941_27_gram393.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram392_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram393_run box19941_27_gram393_left_eq box19941_27_gram393_right_eq box19941_27_gram394_checked box19941_27_gram395_checked

private theorem box19941_27_gram396_run : box19941_27_gram392_right.bind (run row19941Orientation.signs 0 0x0) = box19941_27_gram392_right :=
  run_from_zero row19941Orientation.signs 0 box19941_27_gram392_right

private def box19941_27_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram392_right 0 0 1 11 (84708178831131) false).map Grid.toRows)
private def box19941_27_gram396_left : Option (Grid 12) := box19941_27_gram396_leftRows.map Grid.ofRows
private theorem box19941_27_gram396_left_eq : splitChild? row19941Orientation.signs box19941_27_gram392_right 0 0 1 11 (84708178831131) false = box19941_27_gram396_left := by decide +kernel

private def box19941_27_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram392_right 0 0 1 11 (84708178831131) true).map Grid.toRows)
private def box19941_27_gram396_right : Option (Grid 12) := box19941_27_gram396_rightRows.map Grid.ofRows
private theorem box19941_27_gram396_right_eq : splitChild? row19941Orientation.signs box19941_27_gram392_right 0 0 1 11 (84708178831131) true = box19941_27_gram396_right := by decide +kernel

private def box19941_27_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram396_left.bind (run row19941Orientation.signs 2 0x30b1b031))).map Grid.toRows)
private def box19941_27_gram397_run0 : Option (Grid 12) := box19941_27_gram397_run0Rows.map Grid.ofRows
private theorem box19941_27_gram397_run0_eq : (box19941_27_gram396_left.bind (run row19941Orientation.signs 2 0x30b1b031)) = box19941_27_gram397_run0 := by decide +kernel

private theorem box19941_27_gram397_run : box19941_27_gram396_left.bind (run row19941Orientation.signs 2 0x30b1b031) = box19941_27_gram397_run0 :=
  box19941_27_gram397_run0_eq

def box19941_27_gram397 : Tree 12 := .close 2 0x30b1b031
private theorem box19941_27_gram397_checked : box19941_27_gram397.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram396_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram397_run (by decide +kernel)

private def box19941_27_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram396_right.bind (run row19941Orientation.signs 7 0xb2312130321021b5b25353b1b251))).map Grid.toRows)
private def box19941_27_gram398_run0 : Option (Grid 12) := box19941_27_gram398_run0Rows.map Grid.ofRows
private theorem box19941_27_gram398_run0_eq : (box19941_27_gram396_right.bind (run row19941Orientation.signs 7 0xb2312130321021b5b25353b1b251)) = box19941_27_gram398_run0 := by decide +kernel

private theorem box19941_27_gram398_run : box19941_27_gram396_right.bind (run row19941Orientation.signs 7 0xb2312130321021b5b25353b1b251) = box19941_27_gram398_run0 :=
  box19941_27_gram398_run0_eq

def box19941_27_gram398 : Tree 12 := .close 7 0xb2312130321021b5b25353b1b251
private theorem box19941_27_gram398_checked : box19941_27_gram398.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram396_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram398_run (by decide +kernel)

def box19941_27_gram396 : Tree 12 := .split 0 0x0 1 11 (84708178831131) box19941_27_gram397 box19941_27_gram398
private theorem box19941_27_gram396_checked : box19941_27_gram396.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram392_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram396_run box19941_27_gram396_left_eq box19941_27_gram396_right_eq box19941_27_gram397_checked box19941_27_gram398_checked

def box19941_27_gram392 : Tree 12 := .split 1 0xb083 4 11 (141186272924059) box19941_27_gram393 box19941_27_gram396
private theorem box19941_27_gram392_checked : box19941_27_gram392.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram390_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram392_run box19941_27_gram392_left_eq box19941_27_gram392_right_eq box19941_27_gram393_checked box19941_27_gram396_checked

def box19941_27_gram390 : Tree 12 := .split 2 0xa1b4b051 3 11 (-96003797649718) box19941_27_gram391 box19941_27_gram392
private theorem box19941_27_gram390_checked : box19941_27_gram390.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram389_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram390_run box19941_27_gram390_left_eq box19941_27_gram390_right_eq box19941_27_gram391_checked box19941_27_gram392_checked

private def box19941_27_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram389_right.bind (run row19941Orientation.signs 32 0x9721723071302130321021967094917490626152653263916081976192617261403181b961b9b6a7a67491746152653264b192b1b691869163914391973181b9b6a76194a674917443ba86b964b993b864a797b4b9747253b671b74174bab74174bab74174bab251b731))).map Grid.toRows)
private def box19941_27_gram399_run0 : Option (Grid 12) := box19941_27_gram399_run0Rows.map Grid.ofRows
private theorem box19941_27_gram399_run0_eq : (box19941_27_gram389_right.bind (run row19941Orientation.signs 32 0x9721723071302130321021967094917490626152653263916081976192617261403181b961b9b6a7a67491746152653264b192b1b691869163914391973181b9b6a76194a674917443ba86b964b993b864a797b4b9747253b671b74174bab74174bab74174bab251b731)) = box19941_27_gram399_run0 := by decide +kernel

private def box19941_27_gram399_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram399_run0.bind (run row19941Orientation.signs 21 0x9721723071302130321021967094917490626152653263916081976192617261403181b961b9b6a7a674))).map Grid.toRows)
private def box19941_27_gram399_run32 : Option (Grid 12) := box19941_27_gram399_run32Rows.map Grid.ofRows
private theorem box19941_27_gram399_run32_eq : (box19941_27_gram399_run0.bind (run row19941Orientation.signs 21 0x9721723071302130321021967094917490626152653263916081976192617261403181b961b9b6a7a674)) = box19941_27_gram399_run32 := by decide +kernel

private theorem box19941_27_gram399_run : box19941_27_gram389_right.bind (run row19941Orientation.signs 53 0x9721723071302130321021967094917490626152653263916081976192617261403181b961b9b6a7a67491746152653264b192b1b691869163914391973181b9b6a76194a674917443ba86b964b993b864a797b4b9747253b671b74174bab74174bab74174bab251b731) = box19941_27_gram399_run32 :=
  run_from_eq row19941Orientation.signs 32 21 0x9721723071302130321021967094917490626152653263916081976192617261403181b961b9b6a7a67491746152653264b192b1b691869163914391973181b9b6a76194a674917443ba86b964b993b864a797b4b9747253b671b74174bab74174bab74174bab251b731 box19941_27_gram399_run0_eq (box19941_27_gram399_run32_eq)

def box19941_27_gram399 : Tree 12 := .close 53 0x9721723071302130321021967094917490626152653263916081976192617261403181b961b9b6a7a67491746152653264b192b1b691869163914391973181b9b6a76194a674917443ba86b964b993b864a797b4b9747253b671b74174bab74174bab74174bab251b731
private theorem box19941_27_gram399_checked : box19941_27_gram399.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram389_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram399_run (by decide +kernel)

def box19941_27_gram389 : Tree 12 := .split 0 0x0 1 11 (96003797649717) box19941_27_gram390 box19941_27_gram399
private theorem box19941_27_gram389_checked : box19941_27_gram389.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram371_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram389_run box19941_27_gram389_left_eq box19941_27_gram389_right_eq box19941_27_gram390_checked box19941_27_gram399_checked

def box19941_27_gram371 : Tree 12 := .split 0 0x0 1 11 (73412560012546) box19941_27_gram372 box19941_27_gram389
private theorem box19941_27_gram371_checked : box19941_27_gram371.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram370_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram371_run box19941_27_gram371_left_eq box19941_27_gram371_right_eq box19941_27_gram372_checked box19941_27_gram389_checked

private def box19941_27_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram370_right.bind (run row19941Orientation.signs 2 0x43b8b1a4))).map Grid.toRows)
private def box19941_27_gram400_run0 : Option (Grid 12) := box19941_27_gram400_run0Rows.map Grid.ofRows
private theorem box19941_27_gram400_run0_eq : (box19941_27_gram370_right.bind (run row19941Orientation.signs 2 0x43b8b1a4)) = box19941_27_gram400_run0 := by decide +kernel

private theorem box19941_27_gram400_run : box19941_27_gram370_right.bind (run row19941Orientation.signs 2 0x43b8b1a4) = box19941_27_gram400_run0 :=
  box19941_27_gram400_run0_eq

private def box19941_27_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram400_run0 0 0 1 11 (76104562398039) false).map Grid.toRows)
private def box19941_27_gram400_left : Option (Grid 12) := box19941_27_gram400_leftRows.map Grid.ofRows
private theorem box19941_27_gram400_left_eq : splitChild? row19941Orientation.signs box19941_27_gram400_run0 0 0 1 11 (76104562398039) false = box19941_27_gram400_left := by decide +kernel

private def box19941_27_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram400_run0 0 0 1 11 (76104562398039) true).map Grid.toRows)
private def box19941_27_gram400_right : Option (Grid 12) := box19941_27_gram400_rightRows.map Grid.ofRows
private theorem box19941_27_gram400_right_eq : splitChild? row19941Orientation.signs box19941_27_gram400_run0 0 0 1 11 (76104562398039) true = box19941_27_gram400_right := by decide +kernel

private def box19941_27_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram400_left.bind (run row19941Orientation.signs 3 0x4391934191b4))).map Grid.toRows)
private def box19941_27_gram401_run0 : Option (Grid 12) := box19941_27_gram401_run0Rows.map Grid.ofRows
private theorem box19941_27_gram401_run0_eq : (box19941_27_gram400_left.bind (run row19941Orientation.signs 3 0x4391934191b4)) = box19941_27_gram401_run0 := by decide +kernel

private theorem box19941_27_gram401_run : box19941_27_gram400_left.bind (run row19941Orientation.signs 3 0x4391934191b4) = box19941_27_gram401_run0 :=
  box19941_27_gram401_run0_eq

private def box19941_27_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram401_run0 0 0 4 11 (186368748198401) false).map Grid.toRows)
private def box19941_27_gram401_left : Option (Grid 12) := box19941_27_gram401_leftRows.map Grid.ofRows
private theorem box19941_27_gram401_left_eq : splitChild? row19941Orientation.signs box19941_27_gram401_run0 0 0 4 11 (186368748198401) false = box19941_27_gram401_left := by decide +kernel

private def box19941_27_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram401_run0 0 0 4 11 (186368748198401) true).map Grid.toRows)
private def box19941_27_gram401_right : Option (Grid 12) := box19941_27_gram401_rightRows.map Grid.ofRows
private theorem box19941_27_gram401_right_eq : splitChild? row19941Orientation.signs box19941_27_gram401_run0 0 0 4 11 (186368748198401) true = box19941_27_gram401_right := by decide +kernel

private def box19941_27_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram401_left.bind (run row19941Orientation.signs 10 0x84b9b98484b9b98484b9b98484b9b98484b9a9b4))).map Grid.toRows)
private def box19941_27_gram402_run0 : Option (Grid 12) := box19941_27_gram402_run0Rows.map Grid.ofRows
private theorem box19941_27_gram402_run0_eq : (box19941_27_gram401_left.bind (run row19941Orientation.signs 10 0x84b9b98484b9b98484b9b98484b9b98484b9a9b4)) = box19941_27_gram402_run0 := by decide +kernel

private theorem box19941_27_gram402_run : box19941_27_gram401_left.bind (run row19941Orientation.signs 10 0x84b9b98484b9b98484b9b98484b9b98484b9a9b4) = box19941_27_gram402_run0 :=
  box19941_27_gram402_run0_eq

private def box19941_27_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram402_run0 0 0 3 11 (-96003797649718) false).map Grid.toRows)
private def box19941_27_gram402_left : Option (Grid 12) := box19941_27_gram402_leftRows.map Grid.ofRows
private theorem box19941_27_gram402_left_eq : splitChild? row19941Orientation.signs box19941_27_gram402_run0 0 0 3 11 (-96003797649718) false = box19941_27_gram402_left := by decide +kernel

private def box19941_27_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram402_run0 0 0 3 11 (-96003797649718) true).map Grid.toRows)
private def box19941_27_gram402_right : Option (Grid 12) := box19941_27_gram402_rightRows.map Grid.ofRows
private theorem box19941_27_gram402_right_eq : splitChild? row19941Orientation.signs box19941_27_gram402_run0 0 0 3 11 (-96003797649718) true = box19941_27_gram402_right := by decide +kernel

private def box19941_27_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram402_left.bind (run row19941Orientation.signs 3 0x84b9b984b084))).map Grid.toRows)
private def box19941_27_gram403_run0 : Option (Grid 12) := box19941_27_gram403_run0Rows.map Grid.ofRows
private theorem box19941_27_gram403_run0_eq : (box19941_27_gram402_left.bind (run row19941Orientation.signs 3 0x84b9b984b084)) = box19941_27_gram403_run0 := by decide +kernel

private theorem box19941_27_gram403_run : box19941_27_gram402_left.bind (run row19941Orientation.signs 3 0x84b9b984b084) = box19941_27_gram403_run0 :=
  box19941_27_gram403_run0_eq

private def box19941_27_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram403_run0 0 0 1 11 (54859325953614) false).map Grid.toRows)
private def box19941_27_gram403_left : Option (Grid 12) := box19941_27_gram403_leftRows.map Grid.ofRows
private theorem box19941_27_gram403_left_eq : splitChild? row19941Orientation.signs box19941_27_gram403_run0 0 0 1 11 (54859325953614) false = box19941_27_gram403_left := by decide +kernel

private def box19941_27_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram403_run0 0 0 1 11 (54859325953614) true).map Grid.toRows)
private def box19941_27_gram403_right : Option (Grid 12) := box19941_27_gram403_rightRows.map Grid.ofRows
private theorem box19941_27_gram403_right_eq : splitChild? row19941Orientation.signs box19941_27_gram403_run0 0 0 1 11 (54859325953614) true = box19941_27_gram403_right := by decide +kernel

private def box19941_27_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram403_left.bind (run row19941Orientation.signs 4 0x3041431040b1b031))).map Grid.toRows)
private def box19941_27_gram404_run0 : Option (Grid 12) := box19941_27_gram404_run0Rows.map Grid.ofRows
private theorem box19941_27_gram404_run0_eq : (box19941_27_gram403_left.bind (run row19941Orientation.signs 4 0x3041431040b1b031)) = box19941_27_gram404_run0 := by decide +kernel

private theorem box19941_27_gram404_run : box19941_27_gram403_left.bind (run row19941Orientation.signs 4 0x3041431040b1b031) = box19941_27_gram404_run0 :=
  box19941_27_gram404_run0_eq

def box19941_27_gram404 : Tree 12 := .close 4 0x3041431040b1b031
private theorem box19941_27_gram404_checked : box19941_27_gram404.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram403_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram404_run (by decide +kernel)

private def box19941_27_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram403_right.bind (run row19941Orientation.signs 14 0x95a797a575a49784a5b195417541874074ba84b9a1b4b98454b1b731))).map Grid.toRows)
private def box19941_27_gram405_run0 : Option (Grid 12) := box19941_27_gram405_run0Rows.map Grid.ofRows
private theorem box19941_27_gram405_run0_eq : (box19941_27_gram403_right.bind (run row19941Orientation.signs 14 0x95a797a575a49784a5b195417541874074ba84b9a1b4b98454b1b731)) = box19941_27_gram405_run0 := by decide +kernel

private theorem box19941_27_gram405_run : box19941_27_gram403_right.bind (run row19941Orientation.signs 14 0x95a797a575a49784a5b195417541874074ba84b9a1b4b98454b1b731) = box19941_27_gram405_run0 :=
  box19941_27_gram405_run0_eq

def box19941_27_gram405 : Tree 12 := .close 14 0x95a797a575a49784a5b195417541874074ba84b9a1b4b98454b1b731
private theorem box19941_27_gram405_checked : box19941_27_gram405.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram403_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram405_run (by decide +kernel)

def box19941_27_gram403 : Tree 12 := .split 3 0x84b9b984b084 1 11 (54859325953614) box19941_27_gram404 box19941_27_gram405
private theorem box19941_27_gram403_checked : box19941_27_gram403.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram402_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram403_run box19941_27_gram403_left_eq box19941_27_gram403_right_eq box19941_27_gram404_checked box19941_27_gram405_checked

private def box19941_27_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram402_right.bind (run row19941Orientation.signs 4 0x10b3b031b084b083))).map Grid.toRows)
private def box19941_27_gram406_run0 : Option (Grid 12) := box19941_27_gram406_run0Rows.map Grid.ofRows
private theorem box19941_27_gram406_run0_eq : (box19941_27_gram402_right.bind (run row19941Orientation.signs 4 0x10b3b031b084b083)) = box19941_27_gram406_run0 := by decide +kernel

private theorem box19941_27_gram406_run : box19941_27_gram402_right.bind (run row19941Orientation.signs 4 0x10b3b031b084b083) = box19941_27_gram406_run0 :=
  box19941_27_gram406_run0_eq

def box19941_27_gram406 : Tree 12 := .close 4 0x10b3b031b084b083
private theorem box19941_27_gram406_checked : box19941_27_gram406.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram402_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram406_run (by decide +kernel)

def box19941_27_gram402 : Tree 12 := .split 10 0x84b9b98484b9b98484b9b98484b9b98484b9a9b4 3 11 (-96003797649718) box19941_27_gram403 box19941_27_gram406
private theorem box19941_27_gram402_checked : box19941_27_gram402.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram401_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram402_run box19941_27_gram402_left_eq box19941_27_gram402_right_eq box19941_27_gram403_checked box19941_27_gram406_checked

private def box19941_27_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram401_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_27_gram407_run0 : Option (Grid 12) := box19941_27_gram407_run0Rows.map Grid.ofRows
private theorem box19941_27_gram407_run0_eq : (box19941_27_gram401_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_27_gram407_run0 := by decide +kernel

private theorem box19941_27_gram407_run : box19941_27_gram401_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_27_gram407_run0 :=
  box19941_27_gram407_run0_eq

def box19941_27_gram407 : Tree 12 := .close 1 0xb084
private theorem box19941_27_gram407_checked : box19941_27_gram407.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram401_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram407_run (by decide +kernel)

def box19941_27_gram401 : Tree 12 := .split 3 0x4391934191b4 4 11 (186368748198401) box19941_27_gram402 box19941_27_gram407
private theorem box19941_27_gram401_checked : box19941_27_gram401.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram400_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram401_run box19941_27_gram401_left_eq box19941_27_gram401_right_eq box19941_27_gram402_checked box19941_27_gram407_checked

private theorem box19941_27_gram408_run : box19941_27_gram400_right.bind (run row19941Orientation.signs 0 0x0) = box19941_27_gram400_right :=
  run_from_zero row19941Orientation.signs 0 box19941_27_gram400_right

private def box19941_27_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram400_right 0 0 4 11 (186368748198401) false).map Grid.toRows)
private def box19941_27_gram408_left : Option (Grid 12) := box19941_27_gram408_leftRows.map Grid.ofRows
private theorem box19941_27_gram408_left_eq : splitChild? row19941Orientation.signs box19941_27_gram400_right 0 0 4 11 (186368748198401) false = box19941_27_gram408_left := by decide +kernel

private def box19941_27_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram400_right 0 0 4 11 (186368748198401) true).map Grid.toRows)
private def box19941_27_gram408_right : Option (Grid 12) := box19941_27_gram408_rightRows.map Grid.ofRows
private theorem box19941_27_gram408_right_eq : splitChild? row19941Orientation.signs box19941_27_gram400_right 0 0 4 11 (186368748198401) true = box19941_27_gram408_right := by decide +kernel

private def box19941_27_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram408_left.bind (run row19941Orientation.signs 18 0x84b9b98484b9b98484b9b98484b9b98484b9b98484b9b98484b9b98484b9a9b491b4b694))).map Grid.toRows)
private def box19941_27_gram409_run0 : Option (Grid 12) := box19941_27_gram409_run0Rows.map Grid.ofRows
private theorem box19941_27_gram409_run0_eq : (box19941_27_gram408_left.bind (run row19941Orientation.signs 18 0x84b9b98484b9b98484b9b98484b9b98484b9b98484b9b98484b9b98484b9a9b491b4b694)) = box19941_27_gram409_run0 := by decide +kernel

private theorem box19941_27_gram409_run : box19941_27_gram408_left.bind (run row19941Orientation.signs 18 0x84b9b98484b9b98484b9b98484b9b98484b9b98484b9b98484b9b98484b9a9b491b4b694) = box19941_27_gram409_run0 :=
  box19941_27_gram409_run0_eq

private def box19941_27_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram409_run0 0 0 3 11 (-96003797649718) false).map Grid.toRows)
private def box19941_27_gram409_left : Option (Grid 12) := box19941_27_gram409_leftRows.map Grid.ofRows
private theorem box19941_27_gram409_left_eq : splitChild? row19941Orientation.signs box19941_27_gram409_run0 0 0 3 11 (-96003797649718) false = box19941_27_gram409_left := by decide +kernel

private def box19941_27_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram409_run0 0 0 3 11 (-96003797649718) true).map Grid.toRows)
private def box19941_27_gram409_right : Option (Grid 12) := box19941_27_gram409_rightRows.map Grid.ofRows
private theorem box19941_27_gram409_right_eq : splitChild? row19941Orientation.signs box19941_27_gram409_run0 0 0 3 11 (-96003797649718) true = box19941_27_gram409_right := by decide +kernel

private def box19941_27_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram409_left.bind (run row19941Orientation.signs 9 0x98749741874174ba84b974b9b98481b3b731))).map Grid.toRows)
private def box19941_27_gram410_run0 : Option (Grid 12) := box19941_27_gram410_run0Rows.map Grid.ofRows
private theorem box19941_27_gram410_run0_eq : (box19941_27_gram409_left.bind (run row19941Orientation.signs 9 0x98749741874174ba84b974b9b98481b3b731)) = box19941_27_gram410_run0 := by decide +kernel

private theorem box19941_27_gram410_run : box19941_27_gram409_left.bind (run row19941Orientation.signs 9 0x98749741874174ba84b974b9b98481b3b731) = box19941_27_gram410_run0 :=
  box19941_27_gram410_run0_eq

def box19941_27_gram410 : Tree 12 := .close 9 0x98749741874174ba84b974b9b98481b3b731
private theorem box19941_27_gram410_checked : box19941_27_gram410.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram409_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram410_run (by decide +kernel)

private def box19941_27_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram409_right.bind (run row19941Orientation.signs 4 0x63b993b843b8b984))).map Grid.toRows)
private def box19941_27_gram411_run0 : Option (Grid 12) := box19941_27_gram411_run0Rows.map Grid.ofRows
private theorem box19941_27_gram411_run0_eq : (box19941_27_gram409_right.bind (run row19941Orientation.signs 4 0x63b993b843b8b984)) = box19941_27_gram411_run0 := by decide +kernel

private theorem box19941_27_gram411_run : box19941_27_gram409_right.bind (run row19941Orientation.signs 4 0x63b993b843b8b984) = box19941_27_gram411_run0 :=
  box19941_27_gram411_run0_eq

private def box19941_27_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram411_run0 0 0 1 11 (97349798842463) false).map Grid.toRows)
private def box19941_27_gram411_left : Option (Grid 12) := box19941_27_gram411_leftRows.map Grid.ofRows
private theorem box19941_27_gram411_left_eq : splitChild? row19941Orientation.signs box19941_27_gram411_run0 0 0 1 11 (97349798842463) false = box19941_27_gram411_left := by decide +kernel

private def box19941_27_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram411_run0 0 0 1 11 (97349798842463) true).map Grid.toRows)
private def box19941_27_gram411_right : Option (Grid 12) := box19941_27_gram411_rightRows.map Grid.ofRows
private theorem box19941_27_gram411_right_eq : splitChild? row19941Orientation.signs box19941_27_gram411_run0 0 0 1 11 (97349798842463) true = box19941_27_gram411_right := by decide +kernel

private def box19941_27_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram411_left.bind (run row19941Orientation.signs 20 0xba74b7a1b751745175a995a7a59797b3a5b175619541934174baa1b491b461536152653254b1b731))).map Grid.toRows)
private def box19941_27_gram412_run0 : Option (Grid 12) := box19941_27_gram412_run0Rows.map Grid.ofRows
private theorem box19941_27_gram412_run0_eq : (box19941_27_gram411_left.bind (run row19941Orientation.signs 20 0xba74b7a1b751745175a995a7a59797b3a5b175619541934174baa1b491b461536152653254b1b731)) = box19941_27_gram412_run0 := by decide +kernel

private theorem box19941_27_gram412_run : box19941_27_gram411_left.bind (run row19941Orientation.signs 20 0xba74b7a1b751745175a995a7a59797b3a5b175619541934174baa1b491b461536152653254b1b731) = box19941_27_gram412_run0 :=
  box19941_27_gram412_run0_eq

def box19941_27_gram412 : Tree 12 := .close 20 0xba74b7a1b751745175a995a7a59797b3a5b175619541934174baa1b491b461536152653254b1b731
private theorem box19941_27_gram412_checked : box19941_27_gram412.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram411_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram412_run (by decide +kernel)

private def box19941_27_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram411_right.bind (run row19941Orientation.signs 7 0xb973b7a1b741974174baa1b4b731))).map Grid.toRows)
private def box19941_27_gram413_run0 : Option (Grid 12) := box19941_27_gram413_run0Rows.map Grid.ofRows
private theorem box19941_27_gram413_run0_eq : (box19941_27_gram411_right.bind (run row19941Orientation.signs 7 0xb973b7a1b741974174baa1b4b731)) = box19941_27_gram413_run0 := by decide +kernel

private theorem box19941_27_gram413_run : box19941_27_gram411_right.bind (run row19941Orientation.signs 7 0xb973b7a1b741974174baa1b4b731) = box19941_27_gram413_run0 :=
  box19941_27_gram413_run0_eq

def box19941_27_gram413 : Tree 12 := .close 7 0xb973b7a1b741974174baa1b4b731
private theorem box19941_27_gram413_checked : box19941_27_gram413.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram411_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram413_run (by decide +kernel)

def box19941_27_gram411 : Tree 12 := .split 4 0x63b993b843b8b984 1 11 (97349798842463) box19941_27_gram412 box19941_27_gram413
private theorem box19941_27_gram411_checked : box19941_27_gram411.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram409_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram411_run box19941_27_gram411_left_eq box19941_27_gram411_right_eq box19941_27_gram412_checked box19941_27_gram413_checked

def box19941_27_gram409 : Tree 12 := .split 18 0x84b9b98484b9b98484b9b98484b9b98484b9b98484b9b98484b9b98484b9a9b491b4b694 3 11 (-96003797649718) box19941_27_gram410 box19941_27_gram411
private theorem box19941_27_gram409_checked : box19941_27_gram409.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram408_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram409_run box19941_27_gram409_left_eq box19941_27_gram409_right_eq box19941_27_gram410_checked box19941_27_gram411_checked

private def box19941_27_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram408_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_27_gram414_run0 : Option (Grid 12) := box19941_27_gram414_run0Rows.map Grid.ofRows
private theorem box19941_27_gram414_run0_eq : (box19941_27_gram408_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_27_gram414_run0 := by decide +kernel

private theorem box19941_27_gram414_run : box19941_27_gram408_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_27_gram414_run0 :=
  box19941_27_gram414_run0_eq

def box19941_27_gram414 : Tree 12 := .close 1 0xb084
private theorem box19941_27_gram414_checked : box19941_27_gram414.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram408_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram414_run (by decide +kernel)

def box19941_27_gram408 : Tree 12 := .split 0 0x0 4 11 (186368748198401) box19941_27_gram409 box19941_27_gram414
private theorem box19941_27_gram408_checked : box19941_27_gram408.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram400_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram408_run box19941_27_gram408_left_eq box19941_27_gram408_right_eq box19941_27_gram409_checked box19941_27_gram414_checked

def box19941_27_gram400 : Tree 12 := .split 2 0x43b8b1a4 1 11 (76104562398039) box19941_27_gram401 box19941_27_gram408
private theorem box19941_27_gram400_checked : box19941_27_gram400.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram370_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram400_run box19941_27_gram400_left_eq box19941_27_gram400_right_eq box19941_27_gram401_checked box19941_27_gram408_checked

def box19941_27_gram370 : Tree 12 := .split 0 0x0 4 11 (163777510561230) box19941_27_gram371 box19941_27_gram400
private theorem box19941_27_gram370_checked : box19941_27_gram370.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram369_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram370_run box19941_27_gram370_left_eq box19941_27_gram370_right_eq box19941_27_gram371_checked box19941_27_gram400_checked

private def box19941_27_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram369_right.bind (run row19941Orientation.signs 1 0xb083))).map Grid.toRows)
private def box19941_27_gram415_run0 : Option (Grid 12) := box19941_27_gram415_run0Rows.map Grid.ofRows
private theorem box19941_27_gram415_run0_eq : (box19941_27_gram369_right.bind (run row19941Orientation.signs 1 0xb083)) = box19941_27_gram415_run0 := by decide +kernel

private theorem box19941_27_gram415_run : box19941_27_gram369_right.bind (run row19941Orientation.signs 1 0xb083) = box19941_27_gram415_run0 :=
  box19941_27_gram415_run0_eq

private def box19941_27_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram415_run0 0 0 4 11 (163777510561230) false).map Grid.toRows)
private def box19941_27_gram415_left : Option (Grid 12) := box19941_27_gram415_leftRows.map Grid.ofRows
private theorem box19941_27_gram415_left_eq : splitChild? row19941Orientation.signs box19941_27_gram415_run0 0 0 4 11 (163777510561230) false = box19941_27_gram415_left := by decide +kernel

private def box19941_27_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram415_run0 0 0 4 11 (163777510561230) true).map Grid.toRows)
private def box19941_27_gram415_right : Option (Grid 12) := box19941_27_gram415_rightRows.map Grid.ofRows
private theorem box19941_27_gram415_right_eq : splitChild? row19941Orientation.signs box19941_27_gram415_run0 0 0 4 11 (163777510561230) true = box19941_27_gram415_right := by decide +kernel

private theorem box19941_27_gram416_run : box19941_27_gram415_left.bind (run row19941Orientation.signs 0 0x0) = box19941_27_gram415_left :=
  run_from_zero row19941Orientation.signs 0 box19941_27_gram415_left

private def box19941_27_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram415_left 0 0 1 11 (73412560012546) false).map Grid.toRows)
private def box19941_27_gram416_left : Option (Grid 12) := box19941_27_gram416_leftRows.map Grid.ofRows
private theorem box19941_27_gram416_left_eq : splitChild? row19941Orientation.signs box19941_27_gram415_left 0 0 1 11 (73412560012546) false = box19941_27_gram416_left := by decide +kernel

private def box19941_27_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram415_left 0 0 1 11 (73412560012546) true).map Grid.toRows)
private def box19941_27_gram416_right : Option (Grid 12) := box19941_27_gram416_rightRows.map Grid.ofRows
private theorem box19941_27_gram416_right_eq : splitChild? row19941Orientation.signs box19941_27_gram415_left 0 0 1 11 (73412560012546) true = box19941_27_gram416_right := by decide +kernel

private def box19941_27_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram416_left.bind (run row19941Orientation.signs 4 0x10b3b052b231b031))).map Grid.toRows)
private def box19941_27_gram417_run0 : Option (Grid 12) := box19941_27_gram417_run0Rows.map Grid.ofRows
private theorem box19941_27_gram417_run0_eq : (box19941_27_gram416_left.bind (run row19941Orientation.signs 4 0x10b3b052b231b031)) = box19941_27_gram417_run0 := by decide +kernel

private theorem box19941_27_gram417_run : box19941_27_gram416_left.bind (run row19941Orientation.signs 4 0x10b3b052b231b031) = box19941_27_gram417_run0 :=
  box19941_27_gram417_run0_eq

def box19941_27_gram417 : Tree 12 := .close 4 0x10b3b052b231b031
private theorem box19941_27_gram417_checked : box19941_27_gram417.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram416_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram417_run (by decide +kernel)

private def box19941_27_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram416_right.bind (run row19941Orientation.signs 2 0xb251b051))).map Grid.toRows)
private def box19941_27_gram418_run0 : Option (Grid 12) := box19941_27_gram418_run0Rows.map Grid.ofRows
private theorem box19941_27_gram418_run0_eq : (box19941_27_gram416_right.bind (run row19941Orientation.signs 2 0xb251b051)) = box19941_27_gram418_run0 := by decide +kernel

private theorem box19941_27_gram418_run : box19941_27_gram416_right.bind (run row19941Orientation.signs 2 0xb251b051) = box19941_27_gram418_run0 :=
  box19941_27_gram418_run0_eq

private def box19941_27_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram418_run0 0 0 3 11 (-50821322375376) false).map Grid.toRows)
private def box19941_27_gram418_left : Option (Grid 12) := box19941_27_gram418_leftRows.map Grid.ofRows
private theorem box19941_27_gram418_left_eq : splitChild? row19941Orientation.signs box19941_27_gram418_run0 0 0 3 11 (-50821322375376) false = box19941_27_gram418_left := by decide +kernel

private def box19941_27_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram418_run0 0 0 3 11 (-50821322375376) true).map Grid.toRows)
private def box19941_27_gram418_right : Option (Grid 12) := box19941_27_gram418_rightRows.map Grid.ofRows
private theorem box19941_27_gram418_right_eq : splitChild? row19941Orientation.signs box19941_27_gram418_run0 0 0 3 11 (-50821322375376) true = box19941_27_gram418_right := by decide +kernel

private def box19941_27_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram418_left.bind (run row19941Orientation.signs 14 0xb251b2312130321021b5b25353626532b13221306320321021b5b253))).map Grid.toRows)
private def box19941_27_gram419_run0 : Option (Grid 12) := box19941_27_gram419_run0Rows.map Grid.ofRows
private theorem box19941_27_gram419_run0_eq : (box19941_27_gram418_left.bind (run row19941Orientation.signs 14 0xb251b2312130321021b5b25353626532b13221306320321021b5b253)) = box19941_27_gram419_run0 := by decide +kernel

private theorem box19941_27_gram419_run : box19941_27_gram418_left.bind (run row19941Orientation.signs 14 0xb251b2312130321021b5b25353626532b13221306320321021b5b253) = box19941_27_gram419_run0 :=
  box19941_27_gram419_run0_eq

def box19941_27_gram419 : Tree 12 := .close 14 0xb251b2312130321021b5b25353626532b13221306320321021b5b253
private theorem box19941_27_gram419_checked : box19941_27_gram419.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram418_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram419_run (by decide +kernel)

private def box19941_27_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram418_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_27_gram420_run0 : Option (Grid 12) := box19941_27_gram420_run0Rows.map Grid.ofRows
private theorem box19941_27_gram420_run0_eq : (box19941_27_gram418_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_27_gram420_run0 := by decide +kernel

private theorem box19941_27_gram420_run : box19941_27_gram418_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_27_gram420_run0 :=
  box19941_27_gram420_run0_eq

def box19941_27_gram420 : Tree 12 := .close 1 0xb031
private theorem box19941_27_gram420_checked : box19941_27_gram420.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram418_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram420_run (by decide +kernel)

def box19941_27_gram418 : Tree 12 := .split 2 0xb251b051 3 11 (-50821322375376) box19941_27_gram419 box19941_27_gram420
private theorem box19941_27_gram418_checked : box19941_27_gram418.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram416_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram418_run box19941_27_gram418_left_eq box19941_27_gram418_right_eq box19941_27_gram419_checked box19941_27_gram420_checked

def box19941_27_gram416 : Tree 12 := .split 0 0x0 1 11 (73412560012546) box19941_27_gram417 box19941_27_gram418
private theorem box19941_27_gram416_checked : box19941_27_gram416.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram415_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram416_run box19941_27_gram416_left_eq box19941_27_gram416_right_eq box19941_27_gram417_checked box19941_27_gram418_checked

private def box19941_27_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram415_right.bind (run row19941Orientation.signs 6 0x906393419173934143b891b4))).map Grid.toRows)
private def box19941_27_gram421_run0 : Option (Grid 12) := box19941_27_gram421_run0Rows.map Grid.ofRows
private theorem box19941_27_gram421_run0_eq : (box19941_27_gram415_right.bind (run row19941Orientation.signs 6 0x906393419173934143b891b4)) = box19941_27_gram421_run0 := by decide +kernel

private theorem box19941_27_gram421_run : box19941_27_gram415_right.bind (run row19941Orientation.signs 6 0x906393419173934143b891b4) = box19941_27_gram421_run0 :=
  box19941_27_gram421_run0_eq

def box19941_27_gram421 : Tree 12 := .close 6 0x906393419173934143b891b4
private theorem box19941_27_gram421_checked : box19941_27_gram421.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram415_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram421_run (by decide +kernel)

def box19941_27_gram415 : Tree 12 := .split 1 0xb083 4 11 (163777510561230) box19941_27_gram416 box19941_27_gram421
private theorem box19941_27_gram415_checked : box19941_27_gram415.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram369_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram415_run box19941_27_gram415_left_eq box19941_27_gram415_right_eq box19941_27_gram416_checked box19941_27_gram421_checked

def box19941_27_gram369 : Tree 12 := .split 0 0x0 3 11 (-73412560012547) box19941_27_gram370 box19941_27_gram415
theorem box19941_27_gram369_checked : box19941_27_gram369.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram197_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram369_run box19941_27_gram369_left_eq box19941_27_gram369_right_eq box19941_27_gram370_checked box19941_27_gram415_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
