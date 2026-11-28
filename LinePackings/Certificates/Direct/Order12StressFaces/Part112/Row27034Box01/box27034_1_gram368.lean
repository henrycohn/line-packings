module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box01.Bounds

/-! # Gram checks for row 27034 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27034_1_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram298_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_1_gram368_run0 : Option (Grid 12) := box27034_1_gram368_run0Rows.map Grid.ofRows
private theorem box27034_1_gram368_run0_eq : (box27034_1_gram298_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_1_gram368_run0 := by decide +kernel

private theorem box27034_1_gram368_run : box27034_1_gram298_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_1_gram368_run0 :=
  box27034_1_gram368_run0_eq

private def box27034_1_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram368_run0 0 0 4 6 (-109603744591010) false).map Grid.toRows)
private def box27034_1_gram368_left : Option (Grid 12) := box27034_1_gram368_leftRows.map Grid.ofRows
private theorem box27034_1_gram368_left_eq : splitChild? row27034Orientation.signs box27034_1_gram368_run0 0 0 4 6 (-109603744591010) false = box27034_1_gram368_left := by decide +kernel

private def box27034_1_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram368_run0 0 0 4 6 (-109603744591010) true).map Grid.toRows)
private def box27034_1_gram368_right : Option (Grid 12) := box27034_1_gram368_rightRows.map Grid.ofRows
private theorem box27034_1_gram368_right_eq : splitChild? row27034Orientation.signs box27034_1_gram368_run0 0 0 4 6 (-109603744591010) true = box27034_1_gram368_right := by decide +kernel

private def box27034_1_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram368_left.bind (run row27034Orientation.signs 1 0x6394))).map Grid.toRows)
private def box27034_1_gram369_run0 : Option (Grid 12) := box27034_1_gram369_run0Rows.map Grid.ofRows
private theorem box27034_1_gram369_run0_eq : (box27034_1_gram368_left.bind (run row27034Orientation.signs 1 0x6394)) = box27034_1_gram369_run0 := by decide +kernel

private theorem box27034_1_gram369_run : box27034_1_gram368_left.bind (run row27034Orientation.signs 1 0x6394) = box27034_1_gram369_run0 :=
  box27034_1_gram369_run0_eq

private def box27034_1_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram369_run0 0 0 0 11 (156737484685073) false).map Grid.toRows)
private def box27034_1_gram369_left : Option (Grid 12) := box27034_1_gram369_leftRows.map Grid.ofRows
private theorem box27034_1_gram369_left_eq : splitChild? row27034Orientation.signs box27034_1_gram369_run0 0 0 0 11 (156737484685073) false = box27034_1_gram369_left := by decide +kernel

private def box27034_1_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram369_run0 0 0 0 11 (156737484685073) true).map Grid.toRows)
private def box27034_1_gram369_right : Option (Grid 12) := box27034_1_gram369_rightRows.map Grid.ofRows
private theorem box27034_1_gram369_right_eq : splitChild? row27034Orientation.signs box27034_1_gram369_run0 0 0 0 11 (156737484685073) true = box27034_1_gram369_right := by decide +kernel

private theorem box27034_1_gram370_run : box27034_1_gram369_left.bind (run row27034Orientation.signs 0 0x0) = box27034_1_gram369_left :=
  run_from_zero row27034Orientation.signs 0 box27034_1_gram369_left

private def box27034_1_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram369_left 0 0 0 6 (157065249771694) false).map Grid.toRows)
private def box27034_1_gram370_left : Option (Grid 12) := box27034_1_gram370_leftRows.map Grid.ofRows
private theorem box27034_1_gram370_left_eq : splitChild? row27034Orientation.signs box27034_1_gram369_left 0 0 0 6 (157065249771694) false = box27034_1_gram370_left := by decide +kernel

private def box27034_1_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram369_left 0 0 0 6 (157065249771694) true).map Grid.toRows)
private def box27034_1_gram370_right : Option (Grid 12) := box27034_1_gram370_rightRows.map Grid.ofRows
private theorem box27034_1_gram370_right_eq : splitChild? row27034Orientation.signs box27034_1_gram369_left 0 0 0 6 (157065249771694) true = box27034_1_gram370_right := by decide +kernel

private theorem box27034_1_gram371_run : box27034_1_gram370_left.bind (run row27034Orientation.signs 0 0x0) = box27034_1_gram370_left :=
  run_from_zero row27034Orientation.signs 0 box27034_1_gram370_left

private def box27034_1_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram370_left 0 0 4 6 (-157065249771695) false).map Grid.toRows)
private def box27034_1_gram371_left : Option (Grid 12) := box27034_1_gram371_leftRows.map Grid.ofRows
private theorem box27034_1_gram371_left_eq : splitChild? row27034Orientation.signs box27034_1_gram370_left 0 0 4 6 (-157065249771695) false = box27034_1_gram371_left := by decide +kernel

private def box27034_1_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram370_left 0 0 4 6 (-157065249771695) true).map Grid.toRows)
private def box27034_1_gram371_right : Option (Grid 12) := box27034_1_gram371_rightRows.map Grid.ofRows
private theorem box27034_1_gram371_right_eq : splitChild? row27034Orientation.signs box27034_1_gram370_left 0 0 4 6 (-157065249771695) true = box27034_1_gram371_right := by decide +kernel

private def box27034_1_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram371_left.bind (run row27034Orientation.signs 5 0x9364b496429663946340))).map Grid.toRows)
private def box27034_1_gram372_run0 : Option (Grid 12) := box27034_1_gram372_run0Rows.map Grid.ofRows
private theorem box27034_1_gram372_run0_eq : (box27034_1_gram371_left.bind (run row27034Orientation.signs 5 0x9364b496429663946340)) = box27034_1_gram372_run0 := by decide +kernel

private theorem box27034_1_gram372_run : box27034_1_gram371_left.bind (run row27034Orientation.signs 5 0x9364b496429663946340) = box27034_1_gram372_run0 :=
  box27034_1_gram372_run0_eq

private def box27034_1_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram372_run0 0 0 0 11 (132842849551420) false).map Grid.toRows)
private def box27034_1_gram372_left : Option (Grid 12) := box27034_1_gram372_leftRows.map Grid.ofRows
private theorem box27034_1_gram372_left_eq : splitChild? row27034Orientation.signs box27034_1_gram372_run0 0 0 0 11 (132842849551420) false = box27034_1_gram372_left := by decide +kernel

private def box27034_1_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram372_run0 0 0 0 11 (132842849551420) true).map Grid.toRows)
private def box27034_1_gram372_right : Option (Grid 12) := box27034_1_gram372_rightRows.map Grid.ofRows
private theorem box27034_1_gram372_right_eq : splitChild? row27034Orientation.signs box27034_1_gram372_run0 0 0 0 11 (132842849551420) true = box27034_1_gram372_right := by decide +kernel

private def box27034_1_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram372_left.bind (run row27034Orientation.signs 6 0xb310321021b0b120b260b140))).map Grid.toRows)
private def box27034_1_gram373_run0 : Option (Grid 12) := box27034_1_gram373_run0Rows.map Grid.ofRows
private theorem box27034_1_gram373_run0_eq : (box27034_1_gram372_left.bind (run row27034Orientation.signs 6 0xb310321021b0b120b260b140)) = box27034_1_gram373_run0 := by decide +kernel

private theorem box27034_1_gram373_run : box27034_1_gram372_left.bind (run row27034Orientation.signs 6 0xb310321021b0b120b260b140) = box27034_1_gram373_run0 :=
  box27034_1_gram373_run0_eq

private def box27034_1_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram373_run0 0 0 0 6 (133334497181351) false).map Grid.toRows)
private def box27034_1_gram373_left : Option (Grid 12) := box27034_1_gram373_leftRows.map Grid.ofRows
private theorem box27034_1_gram373_left_eq : splitChild? row27034Orientation.signs box27034_1_gram373_run0 0 0 0 6 (133334497181351) false = box27034_1_gram373_left := by decide +kernel

private def box27034_1_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram373_run0 0 0 0 6 (133334497181351) true).map Grid.toRows)
private def box27034_1_gram373_right : Option (Grid 12) := box27034_1_gram373_rightRows.map Grid.ofRows
private theorem box27034_1_gram373_right_eq : splitChild? row27034Orientation.signs box27034_1_gram373_run0 0 0 0 6 (133334497181351) true = box27034_1_gram373_right := by decide +kernel

private def box27034_1_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram373_left.bind (run row27034Orientation.signs 31 0x32403210429692b3b96342606340214064203210429692b3b963324142312140b3103210429692b3b963423121b0b120b3103210936421b0b260b1606340))).map Grid.toRows)
private def box27034_1_gram374_run0 : Option (Grid 12) := box27034_1_gram374_run0Rows.map Grid.ofRows
private theorem box27034_1_gram374_run0_eq : (box27034_1_gram373_left.bind (run row27034Orientation.signs 31 0x32403210429692b3b96342606340214064203210429692b3b963324142312140b3103210429692b3b963423121b0b120b3103210936421b0b260b1606340)) = box27034_1_gram374_run0 := by decide +kernel

private theorem box27034_1_gram374_run : box27034_1_gram373_left.bind (run row27034Orientation.signs 31 0x32403210429692b3b96342606340214064203210429692b3b963324142312140b3103210429692b3b963423121b0b120b3103210936421b0b260b1606340) = box27034_1_gram374_run0 :=
  box27034_1_gram374_run0_eq

def box27034_1_gram374 : Tree 12 := .close 31 0x32403210429692b3b96342606340214064203210429692b3b963324142312140b3103210429692b3b963423121b0b120b3103210936421b0b260b1606340
private theorem box27034_1_gram374_checked : box27034_1_gram374.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram373_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram374_run (by decide +kernel)

private def box27034_1_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram373_right.bind (run row27034Orientation.signs 14 0x32403210429692b3b963324121404296936492b3b9634231b2606340))).map Grid.toRows)
private def box27034_1_gram375_run0 : Option (Grid 12) := box27034_1_gram375_run0Rows.map Grid.ofRows
private theorem box27034_1_gram375_run0_eq : (box27034_1_gram373_right.bind (run row27034Orientation.signs 14 0x32403210429692b3b963324121404296936492b3b9634231b2606340)) = box27034_1_gram375_run0 := by decide +kernel

private theorem box27034_1_gram375_run : box27034_1_gram373_right.bind (run row27034Orientation.signs 14 0x32403210429692b3b963324121404296936492b3b9634231b2606340) = box27034_1_gram375_run0 :=
  box27034_1_gram375_run0_eq

def box27034_1_gram375 : Tree 12 := .close 14 0x32403210429692b3b963324121404296936492b3b9634231b2606340
private theorem box27034_1_gram375_checked : box27034_1_gram375.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram373_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram375_run (by decide +kernel)

def box27034_1_gram373 : Tree 12 := .split 6 0xb310321021b0b120b260b140 0 6 (133334497181351) box27034_1_gram374 box27034_1_gram375
private theorem box27034_1_gram373_checked : box27034_1_gram373.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram372_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram373_run box27034_1_gram373_left_eq box27034_1_gram373_right_eq box27034_1_gram374_checked box27034_1_gram375_checked

private def box27034_1_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram372_right.bind (run row27034Orientation.signs 6 0xb310321021b0b120b260b140))).map Grid.toRows)
private def box27034_1_gram376_run0 : Option (Grid 12) := box27034_1_gram376_run0Rows.map Grid.ofRows
private theorem box27034_1_gram376_run0_eq : (box27034_1_gram372_right.bind (run row27034Orientation.signs 6 0xb310321021b0b120b260b140)) = box27034_1_gram376_run0 := by decide +kernel

private theorem box27034_1_gram376_run : box27034_1_gram372_right.bind (run row27034Orientation.signs 6 0xb310321021b0b120b260b140) = box27034_1_gram376_run0 :=
  box27034_1_gram376_run0_eq

private def box27034_1_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram376_run0 0 0 0 6 (133334497181351) false).map Grid.toRows)
private def box27034_1_gram376_left : Option (Grid 12) := box27034_1_gram376_leftRows.map Grid.ofRows
private theorem box27034_1_gram376_left_eq : splitChild? row27034Orientation.signs box27034_1_gram376_run0 0 0 0 6 (133334497181351) false = box27034_1_gram376_left := by decide +kernel

private def box27034_1_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram376_run0 0 0 0 6 (133334497181351) true).map Grid.toRows)
private def box27034_1_gram376_right : Option (Grid 12) := box27034_1_gram376_rightRows.map Grid.ofRows
private theorem box27034_1_gram376_right_eq : splitChild? row27034Orientation.signs box27034_1_gram376_run0 0 0 0 6 (133334497181351) true = box27034_1_gram376_right := by decide +kernel

private def box27034_1_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram376_left.bind (run row27034Orientation.signs 28 0x43203210429692b4b96332414231634021406420b4103210429692b342312140b120b31032104296936492b3b963423121b0b260b1606340))).map Grid.toRows)
private def box27034_1_gram377_run0 : Option (Grid 12) := box27034_1_gram377_run0Rows.map Grid.ofRows
private theorem box27034_1_gram377_run0_eq : (box27034_1_gram376_left.bind (run row27034Orientation.signs 28 0x43203210429692b4b96332414231634021406420b4103210429692b342312140b120b31032104296936492b3b963423121b0b260b1606340)) = box27034_1_gram377_run0 := by decide +kernel

private theorem box27034_1_gram377_run : box27034_1_gram376_left.bind (run row27034Orientation.signs 28 0x43203210429692b4b96332414231634021406420b4103210429692b342312140b120b31032104296936492b3b963423121b0b260b1606340) = box27034_1_gram377_run0 :=
  box27034_1_gram377_run0_eq

def box27034_1_gram377 : Tree 12 := .close 28 0x43203210429692b4b96332414231634021406420b4103210429692b342312140b120b31032104296936492b3b963423121b0b260b1606340
private theorem box27034_1_gram377_checked : box27034_1_gram377.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram376_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram377_run (by decide +kernel)

private def box27034_1_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram376_right.bind (run row27034Orientation.signs 16 0x42303210429692b432412140b410429692b3b963423121b0b260b16063406120))).map Grid.toRows)
private def box27034_1_gram378_run0 : Option (Grid 12) := box27034_1_gram378_run0Rows.map Grid.ofRows
private theorem box27034_1_gram378_run0_eq : (box27034_1_gram376_right.bind (run row27034Orientation.signs 16 0x42303210429692b432412140b410429692b3b963423121b0b260b16063406120)) = box27034_1_gram378_run0 := by decide +kernel

private theorem box27034_1_gram378_run : box27034_1_gram376_right.bind (run row27034Orientation.signs 16 0x42303210429692b432412140b410429692b3b963423121b0b260b16063406120) = box27034_1_gram378_run0 :=
  box27034_1_gram378_run0_eq

def box27034_1_gram378 : Tree 12 := .close 16 0x42303210429692b432412140b410429692b3b963423121b0b260b16063406120
private theorem box27034_1_gram378_checked : box27034_1_gram378.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram376_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram378_run (by decide +kernel)

def box27034_1_gram376 : Tree 12 := .split 6 0xb310321021b0b120b260b140 0 6 (133334497181351) box27034_1_gram377 box27034_1_gram378
private theorem box27034_1_gram376_checked : box27034_1_gram376.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram372_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram376_run box27034_1_gram376_left_eq box27034_1_gram376_right_eq box27034_1_gram377_checked box27034_1_gram378_checked

def box27034_1_gram372 : Tree 12 := .split 5 0x9364b496429663946340 0 11 (132842849551420) box27034_1_gram373 box27034_1_gram376
private theorem box27034_1_gram372_checked : box27034_1_gram372.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram371_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram372_run box27034_1_gram372_left_eq box27034_1_gram372_right_eq box27034_1_gram373_checked box27034_1_gram376_checked

private theorem box27034_1_gram379_run : box27034_1_gram371_right.bind (run row27034Orientation.signs 0 0x0) = box27034_1_gram371_right :=
  run_from_zero row27034Orientation.signs 0 box27034_1_gram371_right

private def box27034_1_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram371_right 0 0 0 11 (132842849551420) false).map Grid.toRows)
private def box27034_1_gram379_left : Option (Grid 12) := box27034_1_gram379_leftRows.map Grid.ofRows
private theorem box27034_1_gram379_left_eq : splitChild? row27034Orientation.signs box27034_1_gram371_right 0 0 0 11 (132842849551420) false = box27034_1_gram379_left := by decide +kernel

private def box27034_1_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram371_right 0 0 0 11 (132842849551420) true).map Grid.toRows)
private def box27034_1_gram379_right : Option (Grid 12) := box27034_1_gram379_rightRows.map Grid.ofRows
private theorem box27034_1_gram379_right_eq : splitChild? row27034Orientation.signs box27034_1_gram371_right 0 0 0 11 (132842849551420) true = box27034_1_gram379_right := by decide +kernel

private def box27034_1_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram379_left.bind (run row27034Orientation.signs 5 0x4231421061b021b0b260))).map Grid.toRows)
private def box27034_1_gram380_run0 : Option (Grid 12) := box27034_1_gram380_run0Rows.map Grid.ofRows
private theorem box27034_1_gram380_run0_eq : (box27034_1_gram379_left.bind (run row27034Orientation.signs 5 0x4231421061b021b0b260)) = box27034_1_gram380_run0 := by decide +kernel

private theorem box27034_1_gram380_run : box27034_1_gram379_left.bind (run row27034Orientation.signs 5 0x4231421061b021b0b260) = box27034_1_gram380_run0 :=
  box27034_1_gram380_run0_eq

private def box27034_1_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram380_run0 0 0 0 6 (133334497181351) false).map Grid.toRows)
private def box27034_1_gram380_left : Option (Grid 12) := box27034_1_gram380_leftRows.map Grid.ofRows
private theorem box27034_1_gram380_left_eq : splitChild? row27034Orientation.signs box27034_1_gram380_run0 0 0 0 6 (133334497181351) false = box27034_1_gram380_left := by decide +kernel

private def box27034_1_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram380_run0 0 0 0 6 (133334497181351) true).map Grid.toRows)
private def box27034_1_gram380_right : Option (Grid 12) := box27034_1_gram380_rightRows.map Grid.ofRows
private theorem box27034_1_gram380_right_eq : splitChild? row27034Orientation.signs box27034_1_gram380_run0 0 0 0 6 (133334497181351) true = box27034_1_gram380_right := by decide +kernel

private def box27034_1_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram380_left.bind (run row27034Orientation.signs 15 0x6420429692b3b96363403240b31063109364b2604260b160634061406310))).map Grid.toRows)
private def box27034_1_gram381_run0 : Option (Grid 12) := box27034_1_gram381_run0Rows.map Grid.ofRows
private theorem box27034_1_gram381_run0_eq : (box27034_1_gram380_left.bind (run row27034Orientation.signs 15 0x6420429692b3b96363403240b31063109364b2604260b160634061406310)) = box27034_1_gram381_run0 := by decide +kernel

private theorem box27034_1_gram381_run : box27034_1_gram380_left.bind (run row27034Orientation.signs 15 0x6420429692b3b96363403240b31063109364b2604260b160634061406310) = box27034_1_gram381_run0 :=
  box27034_1_gram381_run0_eq

def box27034_1_gram381 : Tree 12 := .close 15 0x6420429692b3b96363403240b31063109364b2604260b160634061406310
private theorem box27034_1_gram381_checked : box27034_1_gram381.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram380_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram381_run (by decide +kernel)

private def box27034_1_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram380_right.bind (run row27034Orientation.signs 17 0x429692b3b96342b0b4606340b410b31063103210936421b0b260b160634061406120))).map Grid.toRows)
private def box27034_1_gram382_run0 : Option (Grid 12) := box27034_1_gram382_run0Rows.map Grid.ofRows
private theorem box27034_1_gram382_run0_eq : (box27034_1_gram380_right.bind (run row27034Orientation.signs 17 0x429692b3b96342b0b4606340b410b31063103210936421b0b260b160634061406120)) = box27034_1_gram382_run0 := by decide +kernel

private theorem box27034_1_gram382_run : box27034_1_gram380_right.bind (run row27034Orientation.signs 17 0x429692b3b96342b0b4606340b410b31063103210936421b0b260b160634061406120) = box27034_1_gram382_run0 :=
  box27034_1_gram382_run0_eq

def box27034_1_gram382 : Tree 12 := .close 17 0x429692b3b96342b0b4606340b410b31063103210936421b0b260b160634061406120
private theorem box27034_1_gram382_checked : box27034_1_gram382.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram380_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram382_run (by decide +kernel)

def box27034_1_gram380 : Tree 12 := .split 5 0x4231421061b021b0b260 0 6 (133334497181351) box27034_1_gram381 box27034_1_gram382
private theorem box27034_1_gram380_checked : box27034_1_gram380.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram379_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram380_run box27034_1_gram380_left_eq box27034_1_gram380_right_eq box27034_1_gram381_checked box27034_1_gram382_checked

private def box27034_1_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram379_right.bind (run row27034Orientation.signs 4 0xb31061b0b430b130))).map Grid.toRows)
private def box27034_1_gram383_run0 : Option (Grid 12) := box27034_1_gram383_run0Rows.map Grid.ofRows
private theorem box27034_1_gram383_run0_eq : (box27034_1_gram379_right.bind (run row27034Orientation.signs 4 0xb31061b0b430b130)) = box27034_1_gram383_run0 := by decide +kernel

private theorem box27034_1_gram383_run : box27034_1_gram379_right.bind (run row27034Orientation.signs 4 0xb31061b0b430b130) = box27034_1_gram383_run0 :=
  box27034_1_gram383_run0_eq

private def box27034_1_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram383_run0 0 0 0 6 (133334497181351) false).map Grid.toRows)
private def box27034_1_gram383_left : Option (Grid 12) := box27034_1_gram383_leftRows.map Grid.ofRows
private theorem box27034_1_gram383_left_eq : splitChild? row27034Orientation.signs box27034_1_gram383_run0 0 0 0 6 (133334497181351) false = box27034_1_gram383_left := by decide +kernel

private def box27034_1_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram383_run0 0 0 0 6 (133334497181351) true).map Grid.toRows)
private def box27034_1_gram383_right : Option (Grid 12) := box27034_1_gram383_rightRows.map Grid.ofRows
private theorem box27034_1_gram383_right_eq : splitChild? row27034Orientation.signs box27034_1_gram383_run0 0 0 0 6 (133334497181351) true = box27034_1_gram383_right := by decide +kernel

private def box27034_1_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram383_left.bind (run row27034Orientation.signs 4 0xb463b46063406310))).map Grid.toRows)
private def box27034_1_gram384_run0 : Option (Grid 12) := box27034_1_gram384_run0Rows.map Grid.ofRows
private theorem box27034_1_gram384_run0_eq : (box27034_1_gram383_left.bind (run row27034Orientation.signs 4 0xb463b46063406310)) = box27034_1_gram384_run0 := by decide +kernel

private theorem box27034_1_gram384_run : box27034_1_gram383_left.bind (run row27034Orientation.signs 4 0xb463b46063406310) = box27034_1_gram384_run0 :=
  box27034_1_gram384_run0_eq

def box27034_1_gram384 : Tree 12 := .close 4 0xb463b46063406310
private theorem box27034_1_gram384_checked : box27034_1_gram384.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram383_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram384_run (by decide +kernel)

private def box27034_1_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram383_right.bind (run row27034Orientation.signs 19 0x209690b4b964b06492b3b963b460b410b3106310321090b6936421b0b260b160634061406120))).map Grid.toRows)
private def box27034_1_gram385_run0 : Option (Grid 12) := box27034_1_gram385_run0Rows.map Grid.ofRows
private theorem box27034_1_gram385_run0_eq : (box27034_1_gram383_right.bind (run row27034Orientation.signs 19 0x209690b4b964b06492b3b963b460b410b3106310321090b6936421b0b260b160634061406120)) = box27034_1_gram385_run0 := by decide +kernel

private theorem box27034_1_gram385_run : box27034_1_gram383_right.bind (run row27034Orientation.signs 19 0x209690b4b964b06492b3b963b460b410b3106310321090b6936421b0b260b160634061406120) = box27034_1_gram385_run0 :=
  box27034_1_gram385_run0_eq

def box27034_1_gram385 : Tree 12 := .close 19 0x209690b4b964b06492b3b963b460b410b3106310321090b6936421b0b260b160634061406120
private theorem box27034_1_gram385_checked : box27034_1_gram385.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram383_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram385_run (by decide +kernel)

def box27034_1_gram383 : Tree 12 := .split 4 0xb31061b0b430b130 0 6 (133334497181351) box27034_1_gram384 box27034_1_gram385
private theorem box27034_1_gram383_checked : box27034_1_gram383.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram379_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram383_run box27034_1_gram383_left_eq box27034_1_gram383_right_eq box27034_1_gram384_checked box27034_1_gram385_checked

def box27034_1_gram379 : Tree 12 := .split 0 0x0 0 11 (132842849551420) box27034_1_gram380 box27034_1_gram383
private theorem box27034_1_gram379_checked : box27034_1_gram379.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram371_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram379_run box27034_1_gram379_left_eq box27034_1_gram379_right_eq box27034_1_gram380_checked box27034_1_gram383_checked

def box27034_1_gram371 : Tree 12 := .split 0 0x0 4 6 (-157065249771695) box27034_1_gram372 box27034_1_gram379
private theorem box27034_1_gram371_checked : box27034_1_gram371.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram370_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram371_run box27034_1_gram371_left_eq box27034_1_gram371_right_eq box27034_1_gram372_checked box27034_1_gram379_checked

private def box27034_1_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram370_right.bind (run row27034Orientation.signs 3 0xb120b2606120))).map Grid.toRows)
private def box27034_1_gram386_run0 : Option (Grid 12) := box27034_1_gram386_run0Rows.map Grid.ofRows
private theorem box27034_1_gram386_run0_eq : (box27034_1_gram370_right.bind (run row27034Orientation.signs 3 0xb120b2606120)) = box27034_1_gram386_run0 := by decide +kernel

private theorem box27034_1_gram386_run : box27034_1_gram370_right.bind (run row27034Orientation.signs 3 0xb120b2606120) = box27034_1_gram386_run0 :=
  box27034_1_gram386_run0_eq

private def box27034_1_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram386_run0 0 0 4 6 (-157065249771695) false).map Grid.toRows)
private def box27034_1_gram386_left : Option (Grid 12) := box27034_1_gram386_leftRows.map Grid.ofRows
private theorem box27034_1_gram386_left_eq : splitChild? row27034Orientation.signs box27034_1_gram386_run0 0 0 4 6 (-157065249771695) false = box27034_1_gram386_left := by decide +kernel

private def box27034_1_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram386_run0 0 0 4 6 (-157065249771695) true).map Grid.toRows)
private def box27034_1_gram386_right : Option (Grid 12) := box27034_1_gram386_rightRows.map Grid.ofRows
private theorem box27034_1_gram386_right_eq : splitChild? row27034Orientation.signs box27034_1_gram386_run0 0 0 4 6 (-157065249771695) true = box27034_1_gram386_right := by decide +kernel

private def box27034_1_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram386_left.bind (run row27034Orientation.signs 8 0x3210936421b0b140b496429663946340))).map Grid.toRows)
private def box27034_1_gram387_run0 : Option (Grid 12) := box27034_1_gram387_run0Rows.map Grid.ofRows
private theorem box27034_1_gram387_run0_eq : (box27034_1_gram386_left.bind (run row27034Orientation.signs 8 0x3210936421b0b140b496429663946340)) = box27034_1_gram387_run0 := by decide +kernel

private theorem box27034_1_gram387_run : box27034_1_gram386_left.bind (run row27034Orientation.signs 8 0x3210936421b0b140b496429663946340) = box27034_1_gram387_run0 :=
  box27034_1_gram387_run0_eq

private def box27034_1_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram387_run0 0 0 0 11 (132842849551420) false).map Grid.toRows)
private def box27034_1_gram387_left : Option (Grid 12) := box27034_1_gram387_leftRows.map Grid.ofRows
private theorem box27034_1_gram387_left_eq : splitChild? row27034Orientation.signs box27034_1_gram387_run0 0 0 0 11 (132842849551420) false = box27034_1_gram387_left := by decide +kernel

private def box27034_1_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram387_run0 0 0 0 11 (132842849551420) true).map Grid.toRows)
private def box27034_1_gram387_right : Option (Grid 12) := box27034_1_gram387_rightRows.map Grid.ofRows
private theorem box27034_1_gram387_right_eq : splitChild? row27034Orientation.signs box27034_1_gram387_run0 0 0 0 11 (132842849551420) true = box27034_1_gram387_right := by decide +kernel

private def box27034_1_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram387_left.bind (run row27034Orientation.signs 16 0x324042303210429692b3324121403210429692b3b963423121b0b260b140b310))).map Grid.toRows)
private def box27034_1_gram388_run0 : Option (Grid 12) := box27034_1_gram388_run0Rows.map Grid.ofRows
private theorem box27034_1_gram388_run0_eq : (box27034_1_gram387_left.bind (run row27034Orientation.signs 16 0x324042303210429692b3324121403210429692b3b963423121b0b260b140b310)) = box27034_1_gram388_run0 := by decide +kernel

private theorem box27034_1_gram388_run : box27034_1_gram387_left.bind (run row27034Orientation.signs 16 0x324042303210429692b3324121403210429692b3b963423121b0b260b140b310) = box27034_1_gram388_run0 :=
  box27034_1_gram388_run0_eq

def box27034_1_gram388 : Tree 12 := .close 16 0x324042303210429692b3324121403210429692b3b963423121b0b260b140b310
private theorem box27034_1_gram388_checked : box27034_1_gram388.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram387_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram388_run (by decide +kernel)

private def box27034_1_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram387_right.bind (run row27034Orientation.signs 16 0x324042303210429692b3324121403210429692b3b963423121b0b260b140b310))).map Grid.toRows)
private def box27034_1_gram389_run0 : Option (Grid 12) := box27034_1_gram389_run0Rows.map Grid.ofRows
private theorem box27034_1_gram389_run0_eq : (box27034_1_gram387_right.bind (run row27034Orientation.signs 16 0x324042303210429692b3324121403210429692b3b963423121b0b260b140b310)) = box27034_1_gram389_run0 := by decide +kernel

private theorem box27034_1_gram389_run : box27034_1_gram387_right.bind (run row27034Orientation.signs 16 0x324042303210429692b3324121403210429692b3b963423121b0b260b140b310) = box27034_1_gram389_run0 :=
  box27034_1_gram389_run0_eq

def box27034_1_gram389 : Tree 12 := .close 16 0x324042303210429692b3324121403210429692b3b963423121b0b260b140b310
private theorem box27034_1_gram389_checked : box27034_1_gram389.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram387_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram389_run (by decide +kernel)

def box27034_1_gram387 : Tree 12 := .split 8 0x3210936421b0b140b496429663946340 0 11 (132842849551420) box27034_1_gram388 box27034_1_gram389
private theorem box27034_1_gram387_checked : box27034_1_gram387.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram386_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram387_run box27034_1_gram387_left_eq box27034_1_gram387_right_eq box27034_1_gram388_checked box27034_1_gram389_checked

private def box27034_1_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram386_right.bind (run row27034Orientation.signs 2 0x93646340))).map Grid.toRows)
private def box27034_1_gram390_run0 : Option (Grid 12) := box27034_1_gram390_run0Rows.map Grid.ofRows
private theorem box27034_1_gram390_run0_eq : (box27034_1_gram386_right.bind (run row27034Orientation.signs 2 0x93646340)) = box27034_1_gram390_run0 := by decide +kernel

private theorem box27034_1_gram390_run : box27034_1_gram386_right.bind (run row27034Orientation.signs 2 0x93646340) = box27034_1_gram390_run0 :=
  box27034_1_gram390_run0_eq

private def box27034_1_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram390_run0 0 0 0 11 (132842849551420) false).map Grid.toRows)
private def box27034_1_gram390_left : Option (Grid 12) := box27034_1_gram390_leftRows.map Grid.ofRows
private theorem box27034_1_gram390_left_eq : splitChild? row27034Orientation.signs box27034_1_gram390_run0 0 0 0 11 (132842849551420) false = box27034_1_gram390_left := by decide +kernel

private def box27034_1_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram390_run0 0 0 0 11 (132842849551420) true).map Grid.toRows)
private def box27034_1_gram390_right : Option (Grid 12) := box27034_1_gram390_rightRows.map Grid.ofRows
private theorem box27034_1_gram390_right_eq : splitChild? row27034Orientation.signs box27034_1_gram390_run0 0 0 0 11 (132842849551420) true = box27034_1_gram390_right := by decide +kernel

private def box27034_1_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram390_left.bind (run row27034Orientation.signs 5 0x42314210321021b0b130))).map Grid.toRows)
private def box27034_1_gram391_run0 : Option (Grid 12) := box27034_1_gram391_run0Rows.map Grid.ofRows
private theorem box27034_1_gram391_run0_eq : (box27034_1_gram390_left.bind (run row27034Orientation.signs 5 0x42314210321021b0b130)) = box27034_1_gram391_run0 := by decide +kernel

private theorem box27034_1_gram391_run : box27034_1_gram390_left.bind (run row27034Orientation.signs 5 0x42314210321021b0b130) = box27034_1_gram391_run0 :=
  box27034_1_gram391_run0_eq

private def box27034_1_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram391_run0 0 0 0 6 (180796002362036) false).map Grid.toRows)
private def box27034_1_gram391_left : Option (Grid 12) := box27034_1_gram391_leftRows.map Grid.ofRows
private theorem box27034_1_gram391_left_eq : splitChild? row27034Orientation.signs box27034_1_gram391_run0 0 0 0 6 (180796002362036) false = box27034_1_gram391_left := by decide +kernel

private def box27034_1_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram391_run0 0 0 0 6 (180796002362036) true).map Grid.toRows)
private def box27034_1_gram391_right : Option (Grid 12) := box27034_1_gram391_rightRows.map Grid.ofRows
private theorem box27034_1_gram391_right_eq : splitChild? row27034Orientation.signs box27034_1_gram391_run0 0 0 0 6 (180796002362036) true = box27034_1_gram391_right := by decide +kernel

private def box27034_1_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram391_left.bind (run row27034Orientation.signs 14 0x6420429692b3b963b3103210936421b0b1206310b260426063406140))).map Grid.toRows)
private def box27034_1_gram392_run0 : Option (Grid 12) := box27034_1_gram392_run0Rows.map Grid.ofRows
private theorem box27034_1_gram392_run0_eq : (box27034_1_gram391_left.bind (run row27034Orientation.signs 14 0x6420429692b3b963b3103210936421b0b1206310b260426063406140)) = box27034_1_gram392_run0 := by decide +kernel

private theorem box27034_1_gram392_run : box27034_1_gram391_left.bind (run row27034Orientation.signs 14 0x6420429692b3b963b3103210936421b0b1206310b260426063406140) = box27034_1_gram392_run0 :=
  box27034_1_gram392_run0_eq

def box27034_1_gram392 : Tree 12 := .close 14 0x6420429692b3b963b3103210936421b0b1206310b260426063406140
private theorem box27034_1_gram392_checked : box27034_1_gram392.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram391_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram392_run (by decide +kernel)

private def box27034_1_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram391_right.bind (run row27034Orientation.signs 14 0x432132402140429692b3b963b3103210936421b0b260b16063406120))).map Grid.toRows)
private def box27034_1_gram393_run0 : Option (Grid 12) := box27034_1_gram393_run0Rows.map Grid.ofRows
private theorem box27034_1_gram393_run0_eq : (box27034_1_gram391_right.bind (run row27034Orientation.signs 14 0x432132402140429692b3b963b3103210936421b0b260b16063406120)) = box27034_1_gram393_run0 := by decide +kernel

private theorem box27034_1_gram393_run : box27034_1_gram391_right.bind (run row27034Orientation.signs 14 0x432132402140429692b3b963b3103210936421b0b260b16063406120) = box27034_1_gram393_run0 :=
  box27034_1_gram393_run0_eq

def box27034_1_gram393 : Tree 12 := .close 14 0x432132402140429692b3b963b3103210936421b0b260b16063406120
private theorem box27034_1_gram393_checked : box27034_1_gram393.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram391_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram393_run (by decide +kernel)

def box27034_1_gram391 : Tree 12 := .split 5 0x42314210321021b0b130 0 6 (180796002362036) box27034_1_gram392 box27034_1_gram393
private theorem box27034_1_gram391_checked : box27034_1_gram391.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram390_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram391_run box27034_1_gram391_left_eq box27034_1_gram391_right_eq box27034_1_gram392_checked box27034_1_gram393_checked

private def box27034_1_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram390_right.bind (run row27034Orientation.signs 25 0x3210324021404230429692b332412140321042312140429692b3b9644231b410b310321021b0b120421021b0b260b430b130))).map Grid.toRows)
private def box27034_1_gram394_run0 : Option (Grid 12) := box27034_1_gram394_run0Rows.map Grid.ofRows
private theorem box27034_1_gram394_run0_eq : (box27034_1_gram390_right.bind (run row27034Orientation.signs 25 0x3210324021404230429692b332412140321042312140429692b3b9644231b410b310321021b0b120421021b0b260b430b130)) = box27034_1_gram394_run0 := by decide +kernel

private theorem box27034_1_gram394_run : box27034_1_gram390_right.bind (run row27034Orientation.signs 25 0x3210324021404230429692b332412140321042312140429692b3b9644231b410b310321021b0b120421021b0b260b430b130) = box27034_1_gram394_run0 :=
  box27034_1_gram394_run0_eq

def box27034_1_gram394 : Tree 12 := .close 25 0x3210324021404230429692b332412140321042312140429692b3b9644231b410b310321021b0b120421021b0b260b430b130
private theorem box27034_1_gram394_checked : box27034_1_gram394.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram390_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram394_run (by decide +kernel)

def box27034_1_gram390 : Tree 12 := .split 2 0x93646340 0 11 (132842849551420) box27034_1_gram391 box27034_1_gram394
private theorem box27034_1_gram390_checked : box27034_1_gram390.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram386_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram390_run box27034_1_gram390_left_eq box27034_1_gram390_right_eq box27034_1_gram391_checked box27034_1_gram394_checked

def box27034_1_gram386 : Tree 12 := .split 3 0xb120b2606120 4 6 (-157065249771695) box27034_1_gram387 box27034_1_gram390
private theorem box27034_1_gram386_checked : box27034_1_gram386.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram370_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram386_run box27034_1_gram386_left_eq box27034_1_gram386_right_eq box27034_1_gram387_checked box27034_1_gram390_checked

def box27034_1_gram370 : Tree 12 := .split 0 0x0 0 6 (157065249771694) box27034_1_gram371 box27034_1_gram386
private theorem box27034_1_gram370_checked : box27034_1_gram370.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram369_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram370_run box27034_1_gram370_left_eq box27034_1_gram370_right_eq box27034_1_gram371_checked box27034_1_gram386_checked

private def box27034_1_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram369_right.bind (run row27034Orientation.signs 1 0xb430))).map Grid.toRows)
private def box27034_1_gram395_run0 : Option (Grid 12) := box27034_1_gram395_run0Rows.map Grid.ofRows
private theorem box27034_1_gram395_run0_eq : (box27034_1_gram369_right.bind (run row27034Orientation.signs 1 0xb430)) = box27034_1_gram395_run0 := by decide +kernel

private theorem box27034_1_gram395_run : box27034_1_gram369_right.bind (run row27034Orientation.signs 1 0xb430) = box27034_1_gram395_run0 :=
  box27034_1_gram395_run0_eq

private def box27034_1_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram395_run0 0 0 0 6 (157065249771694) false).map Grid.toRows)
private def box27034_1_gram395_left : Option (Grid 12) := box27034_1_gram395_leftRows.map Grid.ofRows
private theorem box27034_1_gram395_left_eq : splitChild? row27034Orientation.signs box27034_1_gram395_run0 0 0 0 6 (157065249771694) false = box27034_1_gram395_left := by decide +kernel

private def box27034_1_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram395_run0 0 0 0 6 (157065249771694) true).map Grid.toRows)
private def box27034_1_gram395_right : Option (Grid 12) := box27034_1_gram395_rightRows.map Grid.ofRows
private theorem box27034_1_gram395_right_eq : splitChild? row27034Orientation.signs box27034_1_gram395_run0 0 0 0 6 (157065249771694) true = box27034_1_gram395_right := by decide +kernel

private def box27034_1_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram395_left.bind (run row27034Orientation.signs 5 0xb210b143b310b120b260))).map Grid.toRows)
private def box27034_1_gram396_run0 : Option (Grid 12) := box27034_1_gram396_run0Rows.map Grid.ofRows
private theorem box27034_1_gram396_run0_eq : (box27034_1_gram395_left.bind (run row27034Orientation.signs 5 0xb210b143b310b120b260)) = box27034_1_gram396_run0 := by decide +kernel

private theorem box27034_1_gram396_run : box27034_1_gram395_left.bind (run row27034Orientation.signs 5 0xb210b143b310b120b260) = box27034_1_gram396_run0 :=
  box27034_1_gram396_run0_eq

private def box27034_1_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram396_run0 0 0 4 6 (-157065249771695) false).map Grid.toRows)
private def box27034_1_gram396_left : Option (Grid 12) := box27034_1_gram396_leftRows.map Grid.ofRows
private theorem box27034_1_gram396_left_eq : splitChild? row27034Orientation.signs box27034_1_gram396_run0 0 0 4 6 (-157065249771695) false = box27034_1_gram396_left := by decide +kernel

private def box27034_1_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram396_run0 0 0 4 6 (-157065249771695) true).map Grid.toRows)
private def box27034_1_gram396_right : Option (Grid 12) := box27034_1_gram396_rightRows.map Grid.ofRows
private theorem box27034_1_gram396_right_eq : splitChild? row27034Orientation.signs box27034_1_gram396_run0 0 0 4 6 (-157065249771695) true = box27034_1_gram396_right := by decide +kernel

private def box27034_1_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram396_left.bind (run row27034Orientation.signs 3 0x936463946340))).map Grid.toRows)
private def box27034_1_gram397_run0 : Option (Grid 12) := box27034_1_gram397_run0Rows.map Grid.ofRows
private theorem box27034_1_gram397_run0_eq : (box27034_1_gram396_left.bind (run row27034Orientation.signs 3 0x936463946340)) = box27034_1_gram397_run0 := by decide +kernel

private theorem box27034_1_gram397_run : box27034_1_gram396_left.bind (run row27034Orientation.signs 3 0x936463946340) = box27034_1_gram397_run0 :=
  box27034_1_gram397_run0_eq

private def box27034_1_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram397_run0 0 0 0 11 (180632119818726) false).map Grid.toRows)
private def box27034_1_gram397_left : Option (Grid 12) := box27034_1_gram397_leftRows.map Grid.ofRows
private theorem box27034_1_gram397_left_eq : splitChild? row27034Orientation.signs box27034_1_gram397_run0 0 0 0 11 (180632119818726) false = box27034_1_gram397_left := by decide +kernel

private def box27034_1_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram397_run0 0 0 0 11 (180632119818726) true).map Grid.toRows)
private def box27034_1_gram397_right : Option (Grid 12) := box27034_1_gram397_rightRows.map Grid.ofRows
private theorem box27034_1_gram397_right_eq : splitChild? row27034Orientation.signs box27034_1_gram397_run0 0 0 0 11 (180632119818726) true = box27034_1_gram397_right := by decide +kernel

private def box27034_1_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram397_left.bind (run row27034Orientation.signs 17 0x31203240324142312140429692b3b9634231b310321042b621b0b120b210b260b130))).map Grid.toRows)
private def box27034_1_gram398_run0 : Option (Grid 12) := box27034_1_gram398_run0Rows.map Grid.ofRows
private theorem box27034_1_gram398_run0_eq : (box27034_1_gram397_left.bind (run row27034Orientation.signs 17 0x31203240324142312140429692b3b9634231b310321042b621b0b120b210b260b130)) = box27034_1_gram398_run0 := by decide +kernel

private theorem box27034_1_gram398_run : box27034_1_gram397_left.bind (run row27034Orientation.signs 17 0x31203240324142312140429692b3b9634231b310321042b621b0b120b210b260b130) = box27034_1_gram398_run0 :=
  box27034_1_gram398_run0_eq

def box27034_1_gram398 : Tree 12 := .close 17 0x31203240324142312140429692b3b9634231b310321042b621b0b120b210b260b130
private theorem box27034_1_gram398_checked : box27034_1_gram398.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram397_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram398_run (by decide +kernel)

private def box27034_1_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram397_right.bind (run row27034Orientation.signs 1 0xb180))).map Grid.toRows)
private def box27034_1_gram399_run0 : Option (Grid 12) := box27034_1_gram399_run0Rows.map Grid.ofRows
private theorem box27034_1_gram399_run0_eq : (box27034_1_gram397_right.bind (run row27034Orientation.signs 1 0xb180)) = box27034_1_gram399_run0 := by decide +kernel

private theorem box27034_1_gram399_run : box27034_1_gram397_right.bind (run row27034Orientation.signs 1 0xb180) = box27034_1_gram399_run0 :=
  box27034_1_gram399_run0_eq

def box27034_1_gram399 : Tree 12 := .close 1 0xb180
private theorem box27034_1_gram399_checked : box27034_1_gram399.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram397_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram399_run (by decide +kernel)

def box27034_1_gram397 : Tree 12 := .split 3 0x936463946340 0 11 (180632119818726) box27034_1_gram398 box27034_1_gram399
private theorem box27034_1_gram397_checked : box27034_1_gram397.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram396_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram397_run box27034_1_gram397_left_eq box27034_1_gram397_right_eq box27034_1_gram398_checked box27034_1_gram399_checked

private theorem box27034_1_gram400_run : box27034_1_gram396_right.bind (run row27034Orientation.signs 0 0x0) = box27034_1_gram396_right :=
  run_from_zero row27034Orientation.signs 0 box27034_1_gram396_right

private def box27034_1_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram396_right 0 0 0 11 (180632119818726) false).map Grid.toRows)
private def box27034_1_gram400_left : Option (Grid 12) := box27034_1_gram400_leftRows.map Grid.ofRows
private theorem box27034_1_gram400_left_eq : splitChild? row27034Orientation.signs box27034_1_gram396_right 0 0 0 11 (180632119818726) false = box27034_1_gram400_left := by decide +kernel

private def box27034_1_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram396_right 0 0 0 11 (180632119818726) true).map Grid.toRows)
private def box27034_1_gram400_right : Option (Grid 12) := box27034_1_gram400_rightRows.map Grid.ofRows
private theorem box27034_1_gram400_right_eq : splitChild? row27034Orientation.signs box27034_1_gram396_right 0 0 0 11 (180632119818726) true = box27034_1_gram400_right := by decide +kernel

private def box27034_1_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram400_left.bind (run row27034Orientation.signs 12 0x6042423121b0b120b2104210321042b6b14321b0b460b260))).map Grid.toRows)
private def box27034_1_gram401_run0 : Option (Grid 12) := box27034_1_gram401_run0Rows.map Grid.ofRows
private theorem box27034_1_gram401_run0_eq : (box27034_1_gram400_left.bind (run row27034Orientation.signs 12 0x6042423121b0b120b2104210321042b6b14321b0b460b260)) = box27034_1_gram401_run0 := by decide +kernel

private theorem box27034_1_gram401_run : box27034_1_gram400_left.bind (run row27034Orientation.signs 12 0x6042423121b0b120b2104210321042b6b14321b0b460b260) = box27034_1_gram401_run0 :=
  box27034_1_gram401_run0_eq

def box27034_1_gram401 : Tree 12 := .close 12 0x6042423121b0b120b2104210321042b6b14321b0b460b260
private theorem box27034_1_gram401_checked : box27034_1_gram401.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram400_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram401_run (by decide +kernel)

private def box27034_1_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram400_right.bind (run row27034Orientation.signs 1 0xb180))).map Grid.toRows)
private def box27034_1_gram402_run0 : Option (Grid 12) := box27034_1_gram402_run0Rows.map Grid.ofRows
private theorem box27034_1_gram402_run0_eq : (box27034_1_gram400_right.bind (run row27034Orientation.signs 1 0xb180)) = box27034_1_gram402_run0 := by decide +kernel

private theorem box27034_1_gram402_run : box27034_1_gram400_right.bind (run row27034Orientation.signs 1 0xb180) = box27034_1_gram402_run0 :=
  box27034_1_gram402_run0_eq

def box27034_1_gram402 : Tree 12 := .close 1 0xb180
private theorem box27034_1_gram402_checked : box27034_1_gram402.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram400_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram402_run (by decide +kernel)

def box27034_1_gram400 : Tree 12 := .split 0 0x0 0 11 (180632119818726) box27034_1_gram401 box27034_1_gram402
private theorem box27034_1_gram400_checked : box27034_1_gram400.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram396_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram400_run box27034_1_gram400_left_eq box27034_1_gram400_right_eq box27034_1_gram401_checked box27034_1_gram402_checked

def box27034_1_gram396 : Tree 12 := .split 5 0xb210b143b310b120b260 4 6 (-157065249771695) box27034_1_gram397 box27034_1_gram400
private theorem box27034_1_gram396_checked : box27034_1_gram396.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram395_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram396_run box27034_1_gram396_left_eq box27034_1_gram396_right_eq box27034_1_gram397_checked box27034_1_gram400_checked

private def box27034_1_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram395_right.bind (run row27034Orientation.signs 9 0xb210b143b410b310b120b260216061406120))).map Grid.toRows)
private def box27034_1_gram403_run0 : Option (Grid 12) := box27034_1_gram403_run0Rows.map Grid.ofRows
private theorem box27034_1_gram403_run0_eq : (box27034_1_gram395_right.bind (run row27034Orientation.signs 9 0xb210b143b410b310b120b260216061406120)) = box27034_1_gram403_run0 := by decide +kernel

private theorem box27034_1_gram403_run : box27034_1_gram395_right.bind (run row27034Orientation.signs 9 0xb210b143b410b310b120b260216061406120) = box27034_1_gram403_run0 :=
  box27034_1_gram403_run0_eq

private def box27034_1_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram403_run0 0 0 4 6 (-157065249771695) false).map Grid.toRows)
private def box27034_1_gram403_left : Option (Grid 12) := box27034_1_gram403_leftRows.map Grid.ofRows
private theorem box27034_1_gram403_left_eq : splitChild? row27034Orientation.signs box27034_1_gram403_run0 0 0 4 6 (-157065249771695) false = box27034_1_gram403_left := by decide +kernel

private def box27034_1_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram403_run0 0 0 4 6 (-157065249771695) true).map Grid.toRows)
private def box27034_1_gram403_right : Option (Grid 12) := box27034_1_gram403_rightRows.map Grid.ofRows
private theorem box27034_1_gram403_right_eq : splitChild? row27034Orientation.signs box27034_1_gram403_run0 0 0 4 6 (-157065249771695) true = box27034_1_gram403_right := by decide +kernel

private def box27034_1_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram403_left.bind (run row27034Orientation.signs 25 0x3240423032104296329692b3b2614231214032104296936492b3b963b26142312130321032b6639493644261216063406140))).map Grid.toRows)
private def box27034_1_gram404_run0 : Option (Grid 12) := box27034_1_gram404_run0Rows.map Grid.ofRows
private theorem box27034_1_gram404_run0_eq : (box27034_1_gram403_left.bind (run row27034Orientation.signs 25 0x3240423032104296329692b3b2614231214032104296936492b3b963b26142312130321032b6639493644261216063406140)) = box27034_1_gram404_run0 := by decide +kernel

private theorem box27034_1_gram404_run : box27034_1_gram403_left.bind (run row27034Orientation.signs 25 0x3240423032104296329692b3b2614231214032104296936492b3b963b26142312130321032b6639493644261216063406140) = box27034_1_gram404_run0 :=
  box27034_1_gram404_run0_eq

def box27034_1_gram404 : Tree 12 := .close 25 0x3240423032104296329692b3b2614231214032104296936492b3b963b26142312130321032b6639493644261216063406140
private theorem box27034_1_gram404_checked : box27034_1_gram404.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram403_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram404_run (by decide +kernel)

private def box27034_1_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram403_right.bind (run row27034Orientation.signs 12 0x32403210324142312130321032412130421042b632b66340))).map Grid.toRows)
private def box27034_1_gram405_run0 : Option (Grid 12) := box27034_1_gram405_run0Rows.map Grid.ofRows
private theorem box27034_1_gram405_run0_eq : (box27034_1_gram403_right.bind (run row27034Orientation.signs 12 0x32403210324142312130321032412130421042b632b66340)) = box27034_1_gram405_run0 := by decide +kernel

private theorem box27034_1_gram405_run : box27034_1_gram403_right.bind (run row27034Orientation.signs 12 0x32403210324142312130321032412130421042b632b66340) = box27034_1_gram405_run0 :=
  box27034_1_gram405_run0_eq

def box27034_1_gram405 : Tree 12 := .close 12 0x32403210324142312130321032412130421042b632b66340
private theorem box27034_1_gram405_checked : box27034_1_gram405.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram403_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram405_run (by decide +kernel)

def box27034_1_gram403 : Tree 12 := .split 9 0xb210b143b410b310b120b260216061406120 4 6 (-157065249771695) box27034_1_gram404 box27034_1_gram405
private theorem box27034_1_gram403_checked : box27034_1_gram403.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram395_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram403_run box27034_1_gram403_left_eq box27034_1_gram403_right_eq box27034_1_gram404_checked box27034_1_gram405_checked

def box27034_1_gram395 : Tree 12 := .split 1 0xb430 0 6 (157065249771694) box27034_1_gram396 box27034_1_gram403
private theorem box27034_1_gram395_checked : box27034_1_gram395.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram369_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram395_run box27034_1_gram395_left_eq box27034_1_gram395_right_eq box27034_1_gram396_checked box27034_1_gram403_checked

def box27034_1_gram369 : Tree 12 := .split 1 0x6394 0 11 (156737484685073) box27034_1_gram370 box27034_1_gram395
private theorem box27034_1_gram369_checked : box27034_1_gram369.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram368_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram369_run box27034_1_gram369_left_eq box27034_1_gram369_right_eq box27034_1_gram370_checked box27034_1_gram395_checked

private theorem box27034_1_gram406_run : box27034_1_gram368_right.bind (run row27034Orientation.signs 0 0x0) = box27034_1_gram368_right :=
  run_from_zero row27034Orientation.signs 0 box27034_1_gram368_right

private def box27034_1_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram368_right 0 0 0 11 (156737484685073) false).map Grid.toRows)
private def box27034_1_gram406_left : Option (Grid 12) := box27034_1_gram406_leftRows.map Grid.ofRows
private theorem box27034_1_gram406_left_eq : splitChild? row27034Orientation.signs box27034_1_gram368_right 0 0 0 11 (156737484685073) false = box27034_1_gram406_left := by decide +kernel

private def box27034_1_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram368_right 0 0 0 11 (156737484685073) true).map Grid.toRows)
private def box27034_1_gram406_right : Option (Grid 12) := box27034_1_gram406_rightRows.map Grid.ofRows
private theorem box27034_1_gram406_right_eq : splitChild? row27034Orientation.signs box27034_1_gram368_right 0 0 0 11 (156737484685073) true = box27034_1_gram406_right := by decide +kernel

private def box27034_1_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram406_left.bind (run row27034Orientation.signs 1 0xb430))).map Grid.toRows)
private def box27034_1_gram407_run0 : Option (Grid 12) := box27034_1_gram407_run0Rows.map Grid.ofRows
private theorem box27034_1_gram407_run0_eq : (box27034_1_gram406_left.bind (run row27034Orientation.signs 1 0xb430)) = box27034_1_gram407_run0 := by decide +kernel

private theorem box27034_1_gram407_run : box27034_1_gram406_left.bind (run row27034Orientation.signs 1 0xb430) = box27034_1_gram407_run0 :=
  box27034_1_gram407_run0_eq

private def box27034_1_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram407_run0 0 0 0 6 (157065249771694) false).map Grid.toRows)
private def box27034_1_gram407_left : Option (Grid 12) := box27034_1_gram407_leftRows.map Grid.ofRows
private theorem box27034_1_gram407_left_eq : splitChild? row27034Orientation.signs box27034_1_gram407_run0 0 0 0 6 (157065249771694) false = box27034_1_gram407_left := by decide +kernel

private def box27034_1_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram407_run0 0 0 0 6 (157065249771694) true).map Grid.toRows)
private def box27034_1_gram407_right : Option (Grid 12) := box27034_1_gram407_rightRows.map Grid.ofRows
private theorem box27034_1_gram407_right_eq : splitChild? row27034Orientation.signs box27034_1_gram407_run0 0 0 0 6 (157065249771694) true = box27034_1_gram407_right := by decide +kernel

private def box27034_1_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram407_left.bind (run row27034Orientation.signs 2 0x632061b0))).map Grid.toRows)
private def box27034_1_gram408_run0 : Option (Grid 12) := box27034_1_gram408_run0Rows.map Grid.ofRows
private theorem box27034_1_gram408_run0_eq : (box27034_1_gram407_left.bind (run row27034Orientation.signs 2 0x632061b0)) = box27034_1_gram408_run0 := by decide +kernel

private theorem box27034_1_gram408_run : box27034_1_gram407_left.bind (run row27034Orientation.signs 2 0x632061b0) = box27034_1_gram408_run0 :=
  box27034_1_gram408_run0_eq

private def box27034_1_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram408_run0 0 0 4 6 (-62142239410325) false).map Grid.toRows)
private def box27034_1_gram408_left : Option (Grid 12) := box27034_1_gram408_leftRows.map Grid.ofRows
private theorem box27034_1_gram408_left_eq : splitChild? row27034Orientation.signs box27034_1_gram408_run0 0 0 4 6 (-62142239410325) false = box27034_1_gram408_left := by decide +kernel

private def box27034_1_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram408_run0 0 0 4 6 (-62142239410325) true).map Grid.toRows)
private def box27034_1_gram408_right : Option (Grid 12) := box27034_1_gram408_rightRows.map Grid.ofRows
private theorem box27034_1_gram408_right_eq : splitChild? row27034Orientation.signs box27034_1_gram408_run0 0 0 4 6 (-62142239410325) true = box27034_1_gram408_right := by decide +kernel

private def box27034_1_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram408_left.bind (run row27034Orientation.signs 1 0x6340))).map Grid.toRows)
private def box27034_1_gram409_run0 : Option (Grid 12) := box27034_1_gram409_run0Rows.map Grid.ofRows
private theorem box27034_1_gram409_run0_eq : (box27034_1_gram408_left.bind (run row27034Orientation.signs 1 0x6340)) = box27034_1_gram409_run0 := by decide +kernel

private theorem box27034_1_gram409_run : box27034_1_gram408_left.bind (run row27034Orientation.signs 1 0x6340) = box27034_1_gram409_run0 :=
  box27034_1_gram409_run0_eq

private def box27034_1_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram409_run0 0 0 0 11 (132842849551420) false).map Grid.toRows)
private def box27034_1_gram409_left : Option (Grid 12) := box27034_1_gram409_leftRows.map Grid.ofRows
private theorem box27034_1_gram409_left_eq : splitChild? row27034Orientation.signs box27034_1_gram409_run0 0 0 0 11 (132842849551420) false = box27034_1_gram409_left := by decide +kernel

private def box27034_1_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram409_run0 0 0 0 11 (132842849551420) true).map Grid.toRows)
private def box27034_1_gram409_right : Option (Grid 12) := box27034_1_gram409_rightRows.map Grid.ofRows
private theorem box27034_1_gram409_right_eq : splitChild? row27034Orientation.signs box27034_1_gram409_run0 0 0 0 11 (132842849551420) true = box27034_1_gram409_right := by decide +kernel

private def box27034_1_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram409_left.bind (run row27034Orientation.signs 20 0x32616341324161b021b03240b1406320b120b2104210321042b6b14321b0b460b260b430b130b310))).map Grid.toRows)
private def box27034_1_gram410_run0 : Option (Grid 12) := box27034_1_gram410_run0Rows.map Grid.ofRows
private theorem box27034_1_gram410_run0_eq : (box27034_1_gram409_left.bind (run row27034Orientation.signs 20 0x32616341324161b021b03240b1406320b120b2104210321042b6b14321b0b460b260b430b130b310)) = box27034_1_gram410_run0 := by decide +kernel

private theorem box27034_1_gram410_run : box27034_1_gram409_left.bind (run row27034Orientation.signs 20 0x32616341324161b021b03240b1406320b120b2104210321042b6b14321b0b460b260b430b130b310) = box27034_1_gram410_run0 :=
  box27034_1_gram410_run0_eq

def box27034_1_gram410 : Tree 12 := .close 20 0x32616341324161b021b03240b1406320b120b2104210321042b6b14321b0b460b260b430b130b310
private theorem box27034_1_gram410_checked : box27034_1_gram410.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram409_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram410_run (by decide +kernel)

private def box27034_1_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram409_right.bind (run row27034Orientation.signs 19 0x603232616341324161b021b0b1406320b120b2104210321042b6b14321b0b460b260b430b310))).map Grid.toRows)
private def box27034_1_gram411_run0 : Option (Grid 12) := box27034_1_gram411_run0Rows.map Grid.ofRows
private theorem box27034_1_gram411_run0_eq : (box27034_1_gram409_right.bind (run row27034Orientation.signs 19 0x603232616341324161b021b0b1406320b120b2104210321042b6b14321b0b460b260b430b310)) = box27034_1_gram411_run0 := by decide +kernel

private theorem box27034_1_gram411_run : box27034_1_gram409_right.bind (run row27034Orientation.signs 19 0x603232616341324161b021b0b1406320b120b2104210321042b6b14321b0b460b260b430b310) = box27034_1_gram411_run0 :=
  box27034_1_gram411_run0_eq

def box27034_1_gram411 : Tree 12 := .close 19 0x603232616341324161b021b0b1406320b120b2104210321042b6b14321b0b460b260b430b310
private theorem box27034_1_gram411_checked : box27034_1_gram411.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram409_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram411_run (by decide +kernel)

def box27034_1_gram409 : Tree 12 := .split 1 0x6340 0 11 (132842849551420) box27034_1_gram410 box27034_1_gram411
private theorem box27034_1_gram409_checked : box27034_1_gram409.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram408_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram409_run box27034_1_gram409_left_eq box27034_1_gram409_right_eq box27034_1_gram410_checked box27034_1_gram411_checked

private def box27034_1_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram408_right.bind (run row27034Orientation.signs 9 0x643161b0b1606340b14063106143b4606340))).map Grid.toRows)
private def box27034_1_gram412_run0 : Option (Grid 12) := box27034_1_gram412_run0Rows.map Grid.ofRows
private theorem box27034_1_gram412_run0_eq : (box27034_1_gram408_right.bind (run row27034Orientation.signs 9 0x643161b0b1606340b14063106143b4606340)) = box27034_1_gram412_run0 := by decide +kernel

private theorem box27034_1_gram412_run : box27034_1_gram408_right.bind (run row27034Orientation.signs 9 0x643161b0b1606340b14063106143b4606340) = box27034_1_gram412_run0 :=
  box27034_1_gram412_run0_eq

def box27034_1_gram412 : Tree 12 := .close 9 0x643161b0b1606340b14063106143b4606340
private theorem box27034_1_gram412_checked : box27034_1_gram412.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram408_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram412_run (by decide +kernel)

def box27034_1_gram408 : Tree 12 := .split 2 0x632061b0 4 6 (-62142239410325) box27034_1_gram409 box27034_1_gram412
private theorem box27034_1_gram408_checked : box27034_1_gram408.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram407_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram408_run box27034_1_gram408_left_eq box27034_1_gram408_right_eq box27034_1_gram409_checked box27034_1_gram412_checked

private def box27034_1_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram407_right.bind (run row27034Orientation.signs 5 0x421021b0b120b2606120))).map Grid.toRows)
private def box27034_1_gram413_run0 : Option (Grid 12) := box27034_1_gram413_run0Rows.map Grid.ofRows
private theorem box27034_1_gram413_run0_eq : (box27034_1_gram407_right.bind (run row27034Orientation.signs 5 0x421021b0b120b2606120)) = box27034_1_gram413_run0 := by decide +kernel

private theorem box27034_1_gram413_run : box27034_1_gram407_right.bind (run row27034Orientation.signs 5 0x421021b0b120b2606120) = box27034_1_gram413_run0 :=
  box27034_1_gram413_run0_eq

private def box27034_1_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram413_run0 0 0 4 6 (-62142239410325) false).map Grid.toRows)
private def box27034_1_gram413_left : Option (Grid 12) := box27034_1_gram413_leftRows.map Grid.ofRows
private theorem box27034_1_gram413_left_eq : splitChild? row27034Orientation.signs box27034_1_gram413_run0 0 0 4 6 (-62142239410325) false = box27034_1_gram413_left := by decide +kernel

private def box27034_1_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram413_run0 0 0 4 6 (-62142239410325) true).map Grid.toRows)
private def box27034_1_gram413_right : Option (Grid 12) := box27034_1_gram413_rightRows.map Grid.ofRows
private theorem box27034_1_gram413_right_eq : splitChild? row27034Orientation.signs box27034_1_gram413_run0 0 0 4 6 (-62142239410325) true = box27034_1_gram413_right := by decide +kernel

private def box27034_1_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram413_left.bind (run row27034Orientation.signs 2 0x93646340))).map Grid.toRows)
private def box27034_1_gram414_run0 : Option (Grid 12) := box27034_1_gram414_run0Rows.map Grid.ofRows
private theorem box27034_1_gram414_run0_eq : (box27034_1_gram413_left.bind (run row27034Orientation.signs 2 0x93646340)) = box27034_1_gram414_run0 := by decide +kernel

private theorem box27034_1_gram414_run : box27034_1_gram413_left.bind (run row27034Orientation.signs 2 0x93646340) = box27034_1_gram414_run0 :=
  box27034_1_gram414_run0_eq

private def box27034_1_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram414_run0 0 0 0 11 (132842849551420) false).map Grid.toRows)
private def box27034_1_gram414_left : Option (Grid 12) := box27034_1_gram414_leftRows.map Grid.ofRows
private theorem box27034_1_gram414_left_eq : splitChild? row27034Orientation.signs box27034_1_gram414_run0 0 0 0 11 (132842849551420) false = box27034_1_gram414_left := by decide +kernel

private def box27034_1_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram414_run0 0 0 0 11 (132842849551420) true).map Grid.toRows)
private def box27034_1_gram414_right : Option (Grid 12) := box27034_1_gram414_rightRows.map Grid.ofRows
private theorem box27034_1_gram414_right_eq : splitChild? row27034Orientation.signs box27034_1_gram414_run0 0 0 0 11 (132842849551420) true = box27034_1_gram414_right := by decide +kernel

private def box27034_1_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram414_left.bind (run row27034Orientation.signs 7 0x3210423121b0b120421021b0b260))).map Grid.toRows)
private def box27034_1_gram415_run0 : Option (Grid 12) := box27034_1_gram415_run0Rows.map Grid.ofRows
private theorem box27034_1_gram415_run0_eq : (box27034_1_gram414_left.bind (run row27034Orientation.signs 7 0x3210423121b0b120421021b0b260)) = box27034_1_gram415_run0 := by decide +kernel

private theorem box27034_1_gram415_run : box27034_1_gram414_left.bind (run row27034Orientation.signs 7 0x3210423121b0b120421021b0b260) = box27034_1_gram415_run0 :=
  box27034_1_gram415_run0_eq

private def box27034_1_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram415_run0 0 0 0 6 (180796002362036) false).map Grid.toRows)
private def box27034_1_gram415_left : Option (Grid 12) := box27034_1_gram415_leftRows.map Grid.ofRows
private theorem box27034_1_gram415_left_eq : splitChild? row27034Orientation.signs box27034_1_gram415_run0 0 0 0 6 (180796002362036) false = box27034_1_gram415_left := by decide +kernel

private def box27034_1_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram415_run0 0 0 0 6 (180796002362036) true).map Grid.toRows)
private def box27034_1_gram415_right : Option (Grid 12) := box27034_1_gram415_rightRows.map Grid.ofRows
private theorem box27034_1_gram415_right_eq : splitChild? row27034Orientation.signs box27034_1_gram415_run0 0 0 0 6 (180796002362036) true = box27034_1_gram415_right := by decide +kernel

private def box27034_1_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram415_left.bind (run row27034Orientation.signs 12 0x6420429692b3b963b32121b0b2604260b160634061406310))).map Grid.toRows)
private def box27034_1_gram416_run0 : Option (Grid 12) := box27034_1_gram416_run0Rows.map Grid.ofRows
private theorem box27034_1_gram416_run0_eq : (box27034_1_gram415_left.bind (run row27034Orientation.signs 12 0x6420429692b3b963b32121b0b2604260b160634061406310)) = box27034_1_gram416_run0 := by decide +kernel

private theorem box27034_1_gram416_run : box27034_1_gram415_left.bind (run row27034Orientation.signs 12 0x6420429692b3b963b32121b0b2604260b160634061406310) = box27034_1_gram416_run0 :=
  box27034_1_gram416_run0_eq

def box27034_1_gram416 : Tree 12 := .close 12 0x6420429692b3b963b32121b0b2604260b160634061406310
private theorem box27034_1_gram416_checked : box27034_1_gram416.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram415_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram416_run (by decide +kernel)

private def box27034_1_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram415_right.bind (run row27034Orientation.signs 15 0x6420429692b3b96342b0b4606340b410b31063109364b160634061406120))).map Grid.toRows)
private def box27034_1_gram417_run0 : Option (Grid 12) := box27034_1_gram417_run0Rows.map Grid.ofRows
private theorem box27034_1_gram417_run0_eq : (box27034_1_gram415_right.bind (run row27034Orientation.signs 15 0x6420429692b3b96342b0b4606340b410b31063109364b160634061406120)) = box27034_1_gram417_run0 := by decide +kernel

private theorem box27034_1_gram417_run : box27034_1_gram415_right.bind (run row27034Orientation.signs 15 0x6420429692b3b96342b0b4606340b410b31063109364b160634061406120) = box27034_1_gram417_run0 :=
  box27034_1_gram417_run0_eq

def box27034_1_gram417 : Tree 12 := .close 15 0x6420429692b3b96342b0b4606340b410b31063109364b160634061406120
private theorem box27034_1_gram417_checked : box27034_1_gram417.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram415_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram417_run (by decide +kernel)

def box27034_1_gram415 : Tree 12 := .split 7 0x3210423121b0b120421021b0b260 0 6 (180796002362036) box27034_1_gram416 box27034_1_gram417
private theorem box27034_1_gram415_checked : box27034_1_gram415.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram414_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram415_run box27034_1_gram415_left_eq box27034_1_gram415_right_eq box27034_1_gram416_checked box27034_1_gram417_checked

private def box27034_1_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram414_right.bind (run row27034Orientation.signs 5 0xb310b120b260b430b130))).map Grid.toRows)
private def box27034_1_gram418_run0 : Option (Grid 12) := box27034_1_gram418_run0Rows.map Grid.ofRows
private theorem box27034_1_gram418_run0_eq : (box27034_1_gram414_right.bind (run row27034Orientation.signs 5 0xb310b120b260b430b130)) = box27034_1_gram418_run0 := by decide +kernel

private theorem box27034_1_gram418_run : box27034_1_gram414_right.bind (run row27034Orientation.signs 5 0xb310b120b260b430b130) = box27034_1_gram418_run0 :=
  box27034_1_gram418_run0_eq

private def box27034_1_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram418_run0 0 0 0 6 (180796002362036) false).map Grid.toRows)
private def box27034_1_gram418_left : Option (Grid 12) := box27034_1_gram418_leftRows.map Grid.ofRows
private theorem box27034_1_gram418_left_eq : splitChild? row27034Orientation.signs box27034_1_gram418_run0 0 0 0 6 (180796002362036) false = box27034_1_gram418_left := by decide +kernel

private def box27034_1_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram418_run0 0 0 0 6 (180796002362036) true).map Grid.toRows)
private def box27034_1_gram418_right : Option (Grid 12) := box27034_1_gram418_rightRows.map Grid.ofRows
private theorem box27034_1_gram418_right_eq : splitChild? row27034Orientation.signs box27034_1_gram418_run0 0 0 0 6 (180796002362036) true = box27034_1_gram418_right := by decide +kernel

private def box27034_1_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram418_left.bind (run row27034Orientation.signs 4 0x41b0b460b1606140))).map Grid.toRows)
private def box27034_1_gram419_run0 : Option (Grid 12) := box27034_1_gram419_run0Rows.map Grid.ofRows
private theorem box27034_1_gram419_run0_eq : (box27034_1_gram418_left.bind (run row27034Orientation.signs 4 0x41b0b460b1606140)) = box27034_1_gram419_run0 := by decide +kernel

private theorem box27034_1_gram419_run : box27034_1_gram418_left.bind (run row27034Orientation.signs 4 0x41b0b460b1606140) = box27034_1_gram419_run0 :=
  box27034_1_gram419_run0_eq

def box27034_1_gram419 : Tree 12 := .close 4 0x41b0b460b1606140
private theorem box27034_1_gram419_checked : box27034_1_gram419.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram418_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram419_run (by decide +kernel)

private def box27034_1_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram418_right.bind (run row27034Orientation.signs 5 0xb064b431b16061406120))).map Grid.toRows)
private def box27034_1_gram420_run0 : Option (Grid 12) := box27034_1_gram420_run0Rows.map Grid.ofRows
private theorem box27034_1_gram420_run0_eq : (box27034_1_gram418_right.bind (run row27034Orientation.signs 5 0xb064b431b16061406120)) = box27034_1_gram420_run0 := by decide +kernel

private theorem box27034_1_gram420_run : box27034_1_gram418_right.bind (run row27034Orientation.signs 5 0xb064b431b16061406120) = box27034_1_gram420_run0 :=
  box27034_1_gram420_run0_eq

def box27034_1_gram420 : Tree 12 := .close 5 0xb064b431b16061406120
private theorem box27034_1_gram420_checked : box27034_1_gram420.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram418_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram420_run (by decide +kernel)

def box27034_1_gram418 : Tree 12 := .split 5 0xb310b120b260b430b130 0 6 (180796002362036) box27034_1_gram419 box27034_1_gram420
private theorem box27034_1_gram418_checked : box27034_1_gram418.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram414_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram418_run box27034_1_gram418_left_eq box27034_1_gram418_right_eq box27034_1_gram419_checked box27034_1_gram420_checked

def box27034_1_gram414 : Tree 12 := .split 2 0x93646340 0 11 (132842849551420) box27034_1_gram415 box27034_1_gram418
private theorem box27034_1_gram414_checked : box27034_1_gram414.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram413_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram414_run box27034_1_gram414_left_eq box27034_1_gram414_right_eq box27034_1_gram415_checked box27034_1_gram418_checked

private def box27034_1_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram413_right.bind (run row27034Orientation.signs 7 0x423121b042603240b14042b6b460))).map Grid.toRows)
private def box27034_1_gram421_run0 : Option (Grid 12) := box27034_1_gram421_run0Rows.map Grid.ofRows
private theorem box27034_1_gram421_run0_eq : (box27034_1_gram413_right.bind (run row27034Orientation.signs 7 0x423121b042603240b14042b6b460)) = box27034_1_gram421_run0 := by decide +kernel

private theorem box27034_1_gram421_run : box27034_1_gram413_right.bind (run row27034Orientation.signs 7 0x423121b042603240b14042b6b460) = box27034_1_gram421_run0 :=
  box27034_1_gram421_run0_eq

def box27034_1_gram421 : Tree 12 := .close 7 0x423121b042603240b14042b6b460
private theorem box27034_1_gram421_checked : box27034_1_gram421.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram413_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram421_run (by decide +kernel)

def box27034_1_gram413 : Tree 12 := .split 5 0x421021b0b120b2606120 4 6 (-62142239410325) box27034_1_gram414 box27034_1_gram421
private theorem box27034_1_gram413_checked : box27034_1_gram413.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram407_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram413_run box27034_1_gram413_left_eq box27034_1_gram413_right_eq box27034_1_gram414_checked box27034_1_gram421_checked

def box27034_1_gram407 : Tree 12 := .split 1 0xb430 0 6 (157065249771694) box27034_1_gram408 box27034_1_gram413
private theorem box27034_1_gram407_checked : box27034_1_gram407.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram406_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram407_run box27034_1_gram407_left_eq box27034_1_gram407_right_eq box27034_1_gram408_checked box27034_1_gram413_checked

private def box27034_1_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram406_right.bind (run row27034Orientation.signs 1 0xb430))).map Grid.toRows)
private def box27034_1_gram422_run0 : Option (Grid 12) := box27034_1_gram422_run0Rows.map Grid.ofRows
private theorem box27034_1_gram422_run0_eq : (box27034_1_gram406_right.bind (run row27034Orientation.signs 1 0xb430)) = box27034_1_gram422_run0 := by decide +kernel

private theorem box27034_1_gram422_run : box27034_1_gram406_right.bind (run row27034Orientation.signs 1 0xb430) = box27034_1_gram422_run0 :=
  box27034_1_gram422_run0_eq

private def box27034_1_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram422_run0 0 0 0 6 (157065249771694) false).map Grid.toRows)
private def box27034_1_gram422_left : Option (Grid 12) := box27034_1_gram422_leftRows.map Grid.ofRows
private theorem box27034_1_gram422_left_eq : splitChild? row27034Orientation.signs box27034_1_gram422_run0 0 0 0 6 (157065249771694) false = box27034_1_gram422_left := by decide +kernel

private def box27034_1_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram422_run0 0 0 0 6 (157065249771694) true).map Grid.toRows)
private def box27034_1_gram422_right : Option (Grid 12) := box27034_1_gram422_rightRows.map Grid.ofRows
private theorem box27034_1_gram422_right_eq : splitChild? row27034Orientation.signs box27034_1_gram422_run0 0 0 0 6 (157065249771694) true = box27034_1_gram422_right := by decide +kernel

private def box27034_1_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram422_left.bind (run row27034Orientation.signs 8 0x61b0b210b143b310b120b460b2606320))).map Grid.toRows)
private def box27034_1_gram423_run0 : Option (Grid 12) := box27034_1_gram423_run0Rows.map Grid.ofRows
private theorem box27034_1_gram423_run0_eq : (box27034_1_gram422_left.bind (run row27034Orientation.signs 8 0x61b0b210b143b310b120b460b2606320)) = box27034_1_gram423_run0 := by decide +kernel

private theorem box27034_1_gram423_run : box27034_1_gram422_left.bind (run row27034Orientation.signs 8 0x61b0b210b143b310b120b460b2606320) = box27034_1_gram423_run0 :=
  box27034_1_gram423_run0_eq

private def box27034_1_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram423_run0 0 0 4 6 (-62142239410325) false).map Grid.toRows)
private def box27034_1_gram423_left : Option (Grid 12) := box27034_1_gram423_leftRows.map Grid.ofRows
private theorem box27034_1_gram423_left_eq : splitChild? row27034Orientation.signs box27034_1_gram423_run0 0 0 4 6 (-62142239410325) false = box27034_1_gram423_left := by decide +kernel

private def box27034_1_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram423_run0 0 0 4 6 (-62142239410325) true).map Grid.toRows)
private def box27034_1_gram423_right : Option (Grid 12) := box27034_1_gram423_rightRows.map Grid.ofRows
private theorem box27034_1_gram423_right_eq : splitChild? row27034Orientation.signs box27034_1_gram423_run0 0 0 4 6 (-62142239410325) true = box27034_1_gram423_right := by decide +kernel

private def box27034_1_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram423_left.bind (run row27034Orientation.signs 5 0x423132402140426042b6))).map Grid.toRows)
private def box27034_1_gram424_run0 : Option (Grid 12) := box27034_1_gram424_run0Rows.map Grid.ofRows
private theorem box27034_1_gram424_run0_eq : (box27034_1_gram423_left.bind (run row27034Orientation.signs 5 0x423132402140426042b6)) = box27034_1_gram424_run0 := by decide +kernel

private theorem box27034_1_gram424_run : box27034_1_gram423_left.bind (run row27034Orientation.signs 5 0x423132402140426042b6) = box27034_1_gram424_run0 :=
  box27034_1_gram424_run0_eq

def box27034_1_gram424 : Tree 12 := .close 5 0x423132402140426042b6
private theorem box27034_1_gram424_checked : box27034_1_gram424.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram423_left = true :=
  Tree.checkToFrom_close_eq box27034_1_gram424_run (by decide +kernel)

private def box27034_1_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram423_right.bind (run row27034Orientation.signs 10 0x32414231426021603240214042b6b46361436340))).map Grid.toRows)
private def box27034_1_gram425_run0 : Option (Grid 12) := box27034_1_gram425_run0Rows.map Grid.ofRows
private theorem box27034_1_gram425_run0_eq : (box27034_1_gram423_right.bind (run row27034Orientation.signs 10 0x32414231426021603240214042b6b46361436340)) = box27034_1_gram425_run0 := by decide +kernel

private theorem box27034_1_gram425_run : box27034_1_gram423_right.bind (run row27034Orientation.signs 10 0x32414231426021603240214042b6b46361436340) = box27034_1_gram425_run0 :=
  box27034_1_gram425_run0_eq

def box27034_1_gram425 : Tree 12 := .close 10 0x32414231426021603240214042b6b46361436340
private theorem box27034_1_gram425_checked : box27034_1_gram425.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram423_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram425_run (by decide +kernel)

def box27034_1_gram423 : Tree 12 := .split 8 0x61b0b210b143b310b120b460b2606320 4 6 (-62142239410325) box27034_1_gram424 box27034_1_gram425
private theorem box27034_1_gram423_checked : box27034_1_gram423.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram422_left = true :=
  Tree.checkToFrom_split_eq box27034_1_gram423_run box27034_1_gram423_left_eq box27034_1_gram423_right_eq box27034_1_gram424_checked box27034_1_gram425_checked

private def box27034_1_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram422_right.bind (run row27034Orientation.signs 28 0x432121b021404230b120b210321042b621406420421042b621b06420b210421042b6b1432160b410b310b210b14361b0b120b310b2606120))).map Grid.toRows)
private def box27034_1_gram426_run0 : Option (Grid 12) := box27034_1_gram426_run0Rows.map Grid.ofRows
private theorem box27034_1_gram426_run0_eq : (box27034_1_gram422_right.bind (run row27034Orientation.signs 28 0x432121b021404230b120b210321042b621406420421042b621b06420b210421042b6b1432160b410b310b210b14361b0b120b310b2606120)) = box27034_1_gram426_run0 := by decide +kernel

private theorem box27034_1_gram426_run : box27034_1_gram422_right.bind (run row27034Orientation.signs 28 0x432121b021404230b120b210321042b621406420421042b621b06420b210421042b6b1432160b410b310b210b14361b0b120b310b2606120) = box27034_1_gram426_run0 :=
  box27034_1_gram426_run0_eq

def box27034_1_gram426 : Tree 12 := .close 28 0x432121b021404230b120b210321042b621406420421042b621b06420b210421042b6b1432160b410b310b210b14361b0b120b310b2606120
private theorem box27034_1_gram426_checked : box27034_1_gram426.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram422_right = true :=
  Tree.checkToFrom_close_eq box27034_1_gram426_run (by decide +kernel)

def box27034_1_gram422 : Tree 12 := .split 1 0xb430 0 6 (157065249771694) box27034_1_gram423 box27034_1_gram426
private theorem box27034_1_gram422_checked : box27034_1_gram422.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram406_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram422_run box27034_1_gram422_left_eq box27034_1_gram422_right_eq box27034_1_gram423_checked box27034_1_gram426_checked

def box27034_1_gram406 : Tree 12 := .split 0 0x0 0 11 (156737484685073) box27034_1_gram407 box27034_1_gram422
private theorem box27034_1_gram406_checked : box27034_1_gram406.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram368_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram406_run box27034_1_gram406_left_eq box27034_1_gram406_right_eq box27034_1_gram407_checked box27034_1_gram422_checked

def box27034_1_gram368 : Tree 12 := .split 1 0x6120 4 6 (-109603744591010) box27034_1_gram369 box27034_1_gram406
theorem box27034_1_gram368_checked : box27034_1_gram368.checkToFrom row27034Orientation.signs (fun _ => false) box27034_1_gram298_right = true :=
  Tree.checkToFrom_split_eq box27034_1_gram368_run box27034_1_gram368_left_eq box27034_1_gram368_right_eq box27034_1_gram369_checked box27034_1_gram406_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
