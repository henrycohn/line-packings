module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box05.Bounds

/-! # Gram checks for row 5674 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5674_5_gram3_run : box5674_5_gram2_left.bind (run row5674Orientation.signs 0 0x0) = box5674_5_gram2_left :=
  run_from_zero row5674Orientation.signs 0 box5674_5_gram2_left

private def box5674_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram2_left 0 0 7 9 (-159249262494504) false).map Grid.toRows)
private def box5674_5_gram3_left : Option (Grid 12) := box5674_5_gram3_leftRows.map Grid.ofRows
private theorem box5674_5_gram3_left_eq : splitChild? row5674Orientation.signs box5674_5_gram2_left 0 0 7 9 (-159249262494504) false = box5674_5_gram3_left := by decide +kernel

private def box5674_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram2_left 0 0 7 9 (-159249262494504) true).map Grid.toRows)
private def box5674_5_gram3_right : Option (Grid 12) := box5674_5_gram3_rightRows.map Grid.ofRows
private theorem box5674_5_gram3_right_eq : splitChild? row5674Orientation.signs box5674_5_gram2_left 0 0 7 9 (-159249262494504) true = box5674_5_gram3_right := by decide +kernel

private def box5674_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram3_left.bind (run row5674Orientation.signs 1 0x98a7))).map Grid.toRows)
private def box5674_5_gram4_run0 : Option (Grid 12) := box5674_5_gram4_run0Rows.map Grid.ofRows
private theorem box5674_5_gram4_run0_eq : (box5674_5_gram3_left.bind (run row5674Orientation.signs 1 0x98a7)) = box5674_5_gram4_run0 := by decide +kernel

private theorem box5674_5_gram4_run : box5674_5_gram3_left.bind (run row5674Orientation.signs 1 0x98a7) = box5674_5_gram4_run0 :=
  box5674_5_gram4_run0_eq

private def box5674_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram4_run0 0 0 1 9 (62497395918159) false).map Grid.toRows)
private def box5674_5_gram4_left : Option (Grid 12) := box5674_5_gram4_leftRows.map Grid.ofRows
private theorem box5674_5_gram4_left_eq : splitChild? row5674Orientation.signs box5674_5_gram4_run0 0 0 1 9 (62497395918159) false = box5674_5_gram4_left := by decide +kernel

private def box5674_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram4_run0 0 0 1 9 (62497395918159) true).map Grid.toRows)
private def box5674_5_gram4_right : Option (Grid 12) := box5674_5_gram4_rightRows.map Grid.ofRows
private theorem box5674_5_gram4_right_eq : splitChild? row5674Orientation.signs box5674_5_gram4_run0 0 0 1 9 (62497395918159) true = box5674_5_gram4_right := by decide +kernel

private def box5674_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram4_left.bind (run row5674Orientation.signs 3 0x403181944391))).map Grid.toRows)
private def box5674_5_gram5_run0 : Option (Grid 12) := box5674_5_gram5_run0Rows.map Grid.ofRows
private theorem box5674_5_gram5_run0_eq : (box5674_5_gram4_left.bind (run row5674Orientation.signs 3 0x403181944391)) = box5674_5_gram5_run0 := by decide +kernel

private theorem box5674_5_gram5_run : box5674_5_gram4_left.bind (run row5674Orientation.signs 3 0x403181944391) = box5674_5_gram5_run0 :=
  box5674_5_gram5_run0_eq

private def box5674_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram5_run0 0 0 3 9 (-167206537760848) false).map Grid.toRows)
private def box5674_5_gram5_left : Option (Grid 12) := box5674_5_gram5_leftRows.map Grid.ofRows
private theorem box5674_5_gram5_left_eq : splitChild? row5674Orientation.signs box5674_5_gram5_run0 0 0 3 9 (-167206537760848) false = box5674_5_gram5_left := by decide +kernel

private def box5674_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram5_run0 0 0 3 9 (-167206537760848) true).map Grid.toRows)
private def box5674_5_gram5_right : Option (Grid 12) := box5674_5_gram5_rightRows.map Grid.ofRows
private theorem box5674_5_gram5_right_eq : splitChild? row5674Orientation.signs box5674_5_gram5_run0 0 0 3 9 (-167206537760848) true = box5674_5_gram5_right := by decide +kernel

private theorem box5674_5_gram6_run : box5674_5_gram5_left.bind (run row5674Orientation.signs 0 0x0) = box5674_5_gram5_left :=
  run_from_zero row5674Orientation.signs 0 box5674_5_gram5_left

private def box5674_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram5_left 0 0 7 9 (-182626880537307) false).map Grid.toRows)
private def box5674_5_gram6_left : Option (Grid 12) := box5674_5_gram6_leftRows.map Grid.ofRows
private theorem box5674_5_gram6_left_eq : splitChild? row5674Orientation.signs box5674_5_gram5_left 0 0 7 9 (-182626880537307) false = box5674_5_gram6_left := by decide +kernel

private def box5674_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram5_left 0 0 7 9 (-182626880537307) true).map Grid.toRows)
private def box5674_5_gram6_right : Option (Grid 12) := box5674_5_gram6_rightRows.map Grid.ofRows
private theorem box5674_5_gram6_right_eq : splitChild? row5674Orientation.signs box5674_5_gram5_left 0 0 7 9 (-182626880537307) true = box5674_5_gram6_right := by decide +kernel

private def box5674_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram6_left.bind (run row5674Orientation.signs 1 0x9074))).map Grid.toRows)
private def box5674_5_gram7_run0 : Option (Grid 12) := box5674_5_gram7_run0Rows.map Grid.ofRows
private theorem box5674_5_gram7_run0_eq : (box5674_5_gram6_left.bind (run row5674Orientation.signs 1 0x9074)) = box5674_5_gram7_run0 := by decide +kernel

private theorem box5674_5_gram7_run : box5674_5_gram6_left.bind (run row5674Orientation.signs 1 0x9074) = box5674_5_gram7_run0 :=
  box5674_5_gram7_run0_eq

def box5674_5_gram7 : Tree 12 := .close 1 0x9074
private theorem box5674_5_gram7_checked : box5674_5_gram7.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box5674_5_gram7_run (by decide +kernel)

private def box5674_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram6_right.bind (run row5674Orientation.signs 3 0x74a9a493a397))).map Grid.toRows)
private def box5674_5_gram8_run0 : Option (Grid 12) := box5674_5_gram8_run0Rows.map Grid.ofRows
private theorem box5674_5_gram8_run0_eq : (box5674_5_gram6_right.bind (run row5674Orientation.signs 3 0x74a9a493a397)) = box5674_5_gram8_run0 := by decide +kernel

private theorem box5674_5_gram8_run : box5674_5_gram6_right.bind (run row5674Orientation.signs 3 0x74a9a493a397) = box5674_5_gram8_run0 :=
  box5674_5_gram8_run0_eq

private def box5674_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram8_run0 0 0 1 9 (40740475077922) false).map Grid.toRows)
private def box5674_5_gram8_left : Option (Grid 12) := box5674_5_gram8_leftRows.map Grid.ofRows
private theorem box5674_5_gram8_left_eq : splitChild? row5674Orientation.signs box5674_5_gram8_run0 0 0 1 9 (40740475077922) false = box5674_5_gram8_left := by decide +kernel

private def box5674_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram8_run0 0 0 1 9 (40740475077922) true).map Grid.toRows)
private def box5674_5_gram8_right : Option (Grid 12) := box5674_5_gram8_rightRows.map Grid.ofRows
private theorem box5674_5_gram8_right_eq : splitChild? row5674Orientation.signs box5674_5_gram8_run0 0 0 1 9 (40740475077922) true = box5674_5_gram8_right := by decide +kernel

private def box5674_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram8_left.bind (run row5674Orientation.signs 8 0x321021b6b1843274b243b432427074a972a94297a4937243439142919261))).map Grid.toRows)
private def box5674_5_gram9_run0 : Option (Grid 12) := box5674_5_gram9_run0Rows.map Grid.ofRows
private theorem box5674_5_gram9_run0_eq : (box5674_5_gram8_left.bind (run row5674Orientation.signs 8 0x321021b6b1843274b243b432427074a972a94297a4937243439142919261)) = box5674_5_gram9_run0 := by decide +kernel

private def box5674_5_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram9_run0.bind (run row5674Orientation.signs 7 0x321021b6b1843274b243b4324270))).map Grid.toRows)
private def box5674_5_gram9_run8 : Option (Grid 12) := box5674_5_gram9_run8Rows.map Grid.ofRows
private theorem box5674_5_gram9_run8_eq : (box5674_5_gram9_run0.bind (run row5674Orientation.signs 7 0x321021b6b1843274b243b4324270)) = box5674_5_gram9_run8 := by decide +kernel

private theorem box5674_5_gram9_run : box5674_5_gram8_left.bind (run row5674Orientation.signs 15 0x321021b6b1843274b243b432427074a972a94297a4937243439142919261) = box5674_5_gram9_run8 :=
  run_from_eq row5674Orientation.signs 8 7 0x321021b6b1843274b243b432427074a972a94297a4937243439142919261 box5674_5_gram9_run0_eq (box5674_5_gram9_run8_eq)

def box5674_5_gram9 : Tree 12 := .close 15 0x321021b6b1843274b243b432427074a972a94297a4937243439142919261
private theorem box5674_5_gram9_checked : box5674_5_gram9.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box5674_5_gram9_run (by decide +kernel)

private def box5674_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram8_right.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_5_gram10_run0 : Option (Grid 12) := box5674_5_gram10_run0Rows.map Grid.ofRows
private theorem box5674_5_gram10_run0_eq : (box5674_5_gram8_right.bind (run row5674Orientation.signs 1 0x9031)) = box5674_5_gram10_run0 := by decide +kernel

private theorem box5674_5_gram10_run : box5674_5_gram8_right.bind (run row5674Orientation.signs 1 0x9031) = box5674_5_gram10_run0 :=
  box5674_5_gram10_run0_eq

def box5674_5_gram10 : Tree 12 := .close 1 0x9031
private theorem box5674_5_gram10_checked : box5674_5_gram10.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box5674_5_gram10_run (by decide +kernel)

def box5674_5_gram8 : Tree 12 := .split 3 0x74a9a493a397 1 9 (40740475077922) box5674_5_gram9 box5674_5_gram10
private theorem box5674_5_gram8_checked : box5674_5_gram8.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram6_right = true :=
  Tree.checkToFrom_split_eq box5674_5_gram8_run box5674_5_gram8_left_eq box5674_5_gram8_right_eq box5674_5_gram9_checked box5674_5_gram10_checked

def box5674_5_gram6 : Tree 12 := .split 0 0x0 7 9 (-182626880537307) box5674_5_gram7 box5674_5_gram8
private theorem box5674_5_gram6_checked : box5674_5_gram6.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram5_left = true :=
  Tree.checkToFrom_split_eq box5674_5_gram6_run box5674_5_gram6_left_eq box5674_5_gram6_right_eq box5674_5_gram7_checked box5674_5_gram8_checked

private theorem box5674_5_gram11_run : box5674_5_gram5_right.bind (run row5674Orientation.signs 0 0x0) = box5674_5_gram5_right :=
  run_from_zero row5674Orientation.signs 0 box5674_5_gram5_right

private def box5674_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram5_right 0 0 7 9 (-182626880537307) false).map Grid.toRows)
private def box5674_5_gram11_left : Option (Grid 12) := box5674_5_gram11_leftRows.map Grid.ofRows
private theorem box5674_5_gram11_left_eq : splitChild? row5674Orientation.signs box5674_5_gram5_right 0 0 7 9 (-182626880537307) false = box5674_5_gram11_left := by decide +kernel

private def box5674_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram5_right 0 0 7 9 (-182626880537307) true).map Grid.toRows)
private def box5674_5_gram11_right : Option (Grid 12) := box5674_5_gram11_rightRows.map Grid.ofRows
private theorem box5674_5_gram11_right_eq : splitChild? row5674Orientation.signs box5674_5_gram5_right 0 0 7 9 (-182626880537307) true = box5674_5_gram11_right := by decide +kernel

private def box5674_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram11_left.bind (run row5674Orientation.signs 1 0x9074))).map Grid.toRows)
private def box5674_5_gram12_run0 : Option (Grid 12) := box5674_5_gram12_run0Rows.map Grid.ofRows
private theorem box5674_5_gram12_run0_eq : (box5674_5_gram11_left.bind (run row5674Orientation.signs 1 0x9074)) = box5674_5_gram12_run0 := by decide +kernel

private theorem box5674_5_gram12_run : box5674_5_gram11_left.bind (run row5674Orientation.signs 1 0x9074) = box5674_5_gram12_run0 :=
  box5674_5_gram12_run0_eq

def box5674_5_gram12 : Tree 12 := .close 1 0x9074
private theorem box5674_5_gram12_checked : box5674_5_gram12.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box5674_5_gram12_run (by decide +kernel)

private def box5674_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram11_right.bind (run row5674Orientation.signs 8 0xa29572a995b8ba93b498b932b263a397b3967293b932))).map Grid.toRows)
private def box5674_5_gram13_run0 : Option (Grid 12) := box5674_5_gram13_run0Rows.map Grid.ofRows
private theorem box5674_5_gram13_run0_eq : (box5674_5_gram11_right.bind (run row5674Orientation.signs 8 0xa29572a995b8ba93b498b932b263a397b3967293b932)) = box5674_5_gram13_run0 := by decide +kernel

private def box5674_5_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram13_run0.bind (run row5674Orientation.signs 3 0xa29572a995b8))).map Grid.toRows)
private def box5674_5_gram13_run8 : Option (Grid 12) := box5674_5_gram13_run8Rows.map Grid.ofRows
private theorem box5674_5_gram13_run8_eq : (box5674_5_gram13_run0.bind (run row5674Orientation.signs 3 0xa29572a995b8)) = box5674_5_gram13_run8 := by decide +kernel

private theorem box5674_5_gram13_run : box5674_5_gram11_right.bind (run row5674Orientation.signs 11 0xa29572a995b8ba93b498b932b263a397b3967293b932) = box5674_5_gram13_run8 :=
  run_from_eq row5674Orientation.signs 8 3 0xa29572a995b8ba93b498b932b263a397b3967293b932 box5674_5_gram13_run0_eq (box5674_5_gram13_run8_eq)

private def box5674_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram13_run8 0 0 1 9 (40740475077922) false).map Grid.toRows)
private def box5674_5_gram13_left : Option (Grid 12) := box5674_5_gram13_leftRows.map Grid.ofRows
private theorem box5674_5_gram13_left_eq : splitChild? row5674Orientation.signs box5674_5_gram13_run8 0 0 1 9 (40740475077922) false = box5674_5_gram13_left := by decide +kernel

private def box5674_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram13_run8 0 0 1 9 (40740475077922) true).map Grid.toRows)
private def box5674_5_gram13_right : Option (Grid 12) := box5674_5_gram13_rightRows.map Grid.ofRows
private theorem box5674_5_gram13_right_eq : splitChild? row5674Orientation.signs box5674_5_gram13_run8 0 0 1 9 (40740475077922) true = box5674_5_gram13_right := by decide +kernel

private def box5674_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram13_left.bind (run row5674Orientation.signs 8 0x21b6b184b2a3619321939372b432926143214270213072a932a942977293749242919261))).map Grid.toRows)
private def box5674_5_gram14_run0 : Option (Grid 12) := box5674_5_gram14_run0Rows.map Grid.ofRows
private theorem box5674_5_gram14_run0_eq : (box5674_5_gram13_left.bind (run row5674Orientation.signs 8 0x21b6b184b2a3619321939372b432926143214270213072a932a942977293749242919261)) = box5674_5_gram14_run0 := by decide +kernel

private def box5674_5_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram14_run0.bind (run row5674Orientation.signs 8 0x21b6b184b2a3619321939372b432926143214270))).map Grid.toRows)
private def box5674_5_gram14_run8 : Option (Grid 12) := box5674_5_gram14_run8Rows.map Grid.ofRows
private theorem box5674_5_gram14_run8_eq : (box5674_5_gram14_run0.bind (run row5674Orientation.signs 8 0x21b6b184b2a3619321939372b432926143214270)) = box5674_5_gram14_run8 := by decide +kernel

private def box5674_5_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram14_run8.bind (run row5674Orientation.signs 2 0x21b6b184))).map Grid.toRows)
private def box5674_5_gram14_run16 : Option (Grid 12) := box5674_5_gram14_run16Rows.map Grid.ofRows
private theorem box5674_5_gram14_run16_eq : (box5674_5_gram14_run8.bind (run row5674Orientation.signs 2 0x21b6b184)) = box5674_5_gram14_run16 := by decide +kernel

private theorem box5674_5_gram14_run : box5674_5_gram13_left.bind (run row5674Orientation.signs 18 0x21b6b184b2a3619321939372b432926143214270213072a932a942977293749242919261) = box5674_5_gram14_run16 :=
  run_from_eq row5674Orientation.signs 8 10 0x21b6b184b2a3619321939372b432926143214270213072a932a942977293749242919261 box5674_5_gram14_run0_eq (run_from_eq row5674Orientation.signs 8 2 0x21b6b184b2a3619321939372b432926143214270 box5674_5_gram14_run8_eq (box5674_5_gram14_run16_eq))

def box5674_5_gram14 : Tree 12 := .close 18 0x21b6b184b2a3619321939372b432926143214270213072a932a942977293749242919261
private theorem box5674_5_gram14_checked : box5674_5_gram14.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box5674_5_gram14_run (by decide +kernel)

private def box5674_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram13_right.bind (run row5674Orientation.signs 8 0x92a5a2b3b3a2ba52952151a9a2b351b3b2a3b162ba52a132952151a9a295a2b351b3b2a395a2b162ba52a132a2b3b2a3ba91a291b396b184a1b3b162b932a132b2a3a193))).map Grid.toRows)
private def box5674_5_gram15_run0 : Option (Grid 12) := box5674_5_gram15_run0Rows.map Grid.ofRows
private theorem box5674_5_gram15_run0_eq : (box5674_5_gram13_right.bind (run row5674Orientation.signs 8 0x92a5a2b3b3a2ba52952151a9a2b351b3b2a3b162ba52a132952151a9a295a2b351b3b2a395a2b162ba52a132a2b3b2a3ba91a291b396b184a1b3b162b932a132b2a3a193)) = box5674_5_gram15_run0 := by decide +kernel

private def box5674_5_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram15_run0.bind (run row5674Orientation.signs 8 0x92a5a2b3b3a2ba52952151a9a2b351b3b2a3b162ba52a132952151a9a295a2b351b3b2a395a2b162ba52a132a2b3b2a3ba91a291))).map Grid.toRows)
private def box5674_5_gram15_run8 : Option (Grid 12) := box5674_5_gram15_run8Rows.map Grid.ofRows
private theorem box5674_5_gram15_run8_eq : (box5674_5_gram15_run0.bind (run row5674Orientation.signs 8 0x92a5a2b3b3a2ba52952151a9a2b351b3b2a3b162ba52a132952151a9a295a2b351b3b2a395a2b162ba52a132a2b3b2a3ba91a291)) = box5674_5_gram15_run8 := by decide +kernel

private def box5674_5_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram15_run8.bind (run row5674Orientation.signs 8 0x92a5a2b3b3a2ba52952151a9a2b351b3b2a3b162ba52a132952151a9a295a2b351b3b2a3))).map Grid.toRows)
private def box5674_5_gram15_run16 : Option (Grid 12) := box5674_5_gram15_run16Rows.map Grid.ofRows
private theorem box5674_5_gram15_run16_eq : (box5674_5_gram15_run8.bind (run row5674Orientation.signs 8 0x92a5a2b3b3a2ba52952151a9a2b351b3b2a3b162ba52a132952151a9a295a2b351b3b2a3)) = box5674_5_gram15_run16 := by decide +kernel

private def box5674_5_gram15_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram15_run16.bind (run row5674Orientation.signs 8 0x92a5a2b3b3a2ba52952151a9a2b351b3b2a3b162))).map Grid.toRows)
private def box5674_5_gram15_run24 : Option (Grid 12) := box5674_5_gram15_run24Rows.map Grid.ofRows
private theorem box5674_5_gram15_run24_eq : (box5674_5_gram15_run16.bind (run row5674Orientation.signs 8 0x92a5a2b3b3a2ba52952151a9a2b351b3b2a3b162)) = box5674_5_gram15_run24 := by decide +kernel

private def box5674_5_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram15_run24.bind (run row5674Orientation.signs 2 0x92a5a2b3))).map Grid.toRows)
private def box5674_5_gram15_run32 : Option (Grid 12) := box5674_5_gram15_run32Rows.map Grid.ofRows
private theorem box5674_5_gram15_run32_eq : (box5674_5_gram15_run24.bind (run row5674Orientation.signs 2 0x92a5a2b3)) = box5674_5_gram15_run32 := by decide +kernel

private theorem box5674_5_gram15_run : box5674_5_gram13_right.bind (run row5674Orientation.signs 34 0x92a5a2b3b3a2ba52952151a9a2b351b3b2a3b162ba52a132952151a9a295a2b351b3b2a395a2b162ba52a132a2b3b2a3ba91a291b396b184a1b3b162b932a132b2a3a193) = box5674_5_gram15_run32 :=
  run_from_eq row5674Orientation.signs 8 26 0x92a5a2b3b3a2ba52952151a9a2b351b3b2a3b162ba52a132952151a9a295a2b351b3b2a395a2b162ba52a132a2b3b2a3ba91a291b396b184a1b3b162b932a132b2a3a193 box5674_5_gram15_run0_eq (run_from_eq row5674Orientation.signs 8 18 0x92a5a2b3b3a2ba52952151a9a2b351b3b2a3b162ba52a132952151a9a295a2b351b3b2a395a2b162ba52a132a2b3b2a3ba91a291 box5674_5_gram15_run8_eq (run_from_eq row5674Orientation.signs 8 10 0x92a5a2b3b3a2ba52952151a9a2b351b3b2a3b162ba52a132952151a9a295a2b351b3b2a3 box5674_5_gram15_run16_eq (run_from_eq row5674Orientation.signs 8 2 0x92a5a2b3b3a2ba52952151a9a2b351b3b2a3b162 box5674_5_gram15_run24_eq (box5674_5_gram15_run32_eq))))

def box5674_5_gram15 : Tree 12 := .close 34 0x92a5a2b3b3a2ba52952151a9a2b351b3b2a3b162ba52a132952151a9a295a2b351b3b2a395a2b162ba52a132a2b3b2a3ba91a291b396b184a1b3b162b932a132b2a3a193
private theorem box5674_5_gram15_checked : box5674_5_gram15.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram13_right = true :=
  Tree.checkToFrom_close_eq box5674_5_gram15_run (by decide +kernel)

def box5674_5_gram13 : Tree 12 := .split 11 0xa29572a995b8ba93b498b932b263a397b3967293b932 1 9 (40740475077922) box5674_5_gram14 box5674_5_gram15
private theorem box5674_5_gram13_checked : box5674_5_gram13.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram11_right = true :=
  Tree.checkToFrom_split_eq box5674_5_gram13_run box5674_5_gram13_left_eq box5674_5_gram13_right_eq box5674_5_gram14_checked box5674_5_gram15_checked

def box5674_5_gram11 : Tree 12 := .split 0 0x0 7 9 (-182626880537307) box5674_5_gram12 box5674_5_gram13
private theorem box5674_5_gram11_checked : box5674_5_gram11.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram5_right = true :=
  Tree.checkToFrom_split_eq box5674_5_gram11_run box5674_5_gram11_left_eq box5674_5_gram11_right_eq box5674_5_gram12_checked box5674_5_gram13_checked

def box5674_5_gram5 : Tree 12 := .split 3 0x403181944391 3 9 (-167206537760848) box5674_5_gram6 box5674_5_gram11
private theorem box5674_5_gram5_checked : box5674_5_gram5.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box5674_5_gram5_run box5674_5_gram5_left_eq box5674_5_gram5_right_eq box5674_5_gram6_checked box5674_5_gram11_checked

private theorem box5674_5_gram16_run : box5674_5_gram4_right.bind (run row5674Orientation.signs 0 0x0) = box5674_5_gram4_right :=
  run_from_zero row5674Orientation.signs 0 box5674_5_gram4_right

private def box5674_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram4_right 0 0 3 9 (-158101611023793) false).map Grid.toRows)
private def box5674_5_gram16_left : Option (Grid 12) := box5674_5_gram16_leftRows.map Grid.ofRows
private theorem box5674_5_gram16_left_eq : splitChild? row5674Orientation.signs box5674_5_gram4_right 0 0 3 9 (-158101611023793) false = box5674_5_gram16_left := by decide +kernel

private def box5674_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram4_right 0 0 3 9 (-158101611023793) true).map Grid.toRows)
private def box5674_5_gram16_right : Option (Grid 12) := box5674_5_gram16_rightRows.map Grid.ofRows
private theorem box5674_5_gram16_right_eq : splitChild? row5674Orientation.signs box5674_5_gram4_right 0 0 3 9 (-158101611023793) true = box5674_5_gram16_right := by decide +kernel

private def box5674_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram16_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_5_gram17_run0 : Option (Grid 12) := box5674_5_gram17_run0Rows.map Grid.ofRows
private theorem box5674_5_gram17_run0_eq : (box5674_5_gram16_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_5_gram17_run0 := by decide +kernel

private theorem box5674_5_gram17_run : box5674_5_gram16_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_5_gram17_run0 :=
  box5674_5_gram17_run0_eq

def box5674_5_gram17 : Tree 12 := .close 1 0x9031
private theorem box5674_5_gram17_checked : box5674_5_gram17.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram16_left = true :=
  Tree.checkToFrom_close_eq box5674_5_gram17_run (by decide +kernel)

private def box5674_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram16_right.bind (run row5674Orientation.signs 6 0x95b8b396a293b932a397b293))).map Grid.toRows)
private def box5674_5_gram18_run0 : Option (Grid 12) := box5674_5_gram18_run0Rows.map Grid.ofRows
private theorem box5674_5_gram18_run0_eq : (box5674_5_gram16_right.bind (run row5674Orientation.signs 6 0x95b8b396a293b932a397b293)) = box5674_5_gram18_run0 := by decide +kernel

private theorem box5674_5_gram18_run : box5674_5_gram16_right.bind (run row5674Orientation.signs 6 0x95b8b396a293b932a397b293) = box5674_5_gram18_run0 :=
  box5674_5_gram18_run0_eq

private def box5674_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram18_run0 0 0 7 9 (-182626880537307) false).map Grid.toRows)
private def box5674_5_gram18_left : Option (Grid 12) := box5674_5_gram18_leftRows.map Grid.ofRows
private theorem box5674_5_gram18_left_eq : splitChild? row5674Orientation.signs box5674_5_gram18_run0 0 0 7 9 (-182626880537307) false = box5674_5_gram18_left := by decide +kernel

private def box5674_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram18_run0 0 0 7 9 (-182626880537307) true).map Grid.toRows)
private def box5674_5_gram18_right : Option (Grid 12) := box5674_5_gram18_rightRows.map Grid.ofRows
private theorem box5674_5_gram18_right_eq : splitChild? row5674Orientation.signs box5674_5_gram18_run0 0 0 7 9 (-182626880537307) true = box5674_5_gram18_right := by decide +kernel

private def box5674_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram18_left.bind (run row5674Orientation.signs 1 0x9074))).map Grid.toRows)
private def box5674_5_gram19_run0 : Option (Grid 12) := box5674_5_gram19_run0Rows.map Grid.ofRows
private theorem box5674_5_gram19_run0_eq : (box5674_5_gram18_left.bind (run row5674Orientation.signs 1 0x9074)) = box5674_5_gram19_run0 := by decide +kernel

private theorem box5674_5_gram19_run : box5674_5_gram18_left.bind (run row5674Orientation.signs 1 0x9074) = box5674_5_gram19_run0 :=
  box5674_5_gram19_run0_eq

def box5674_5_gram19 : Tree 12 := .close 1 0x9074
private theorem box5674_5_gram19_checked : box5674_5_gram19.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram18_left = true :=
  Tree.checkToFrom_close_eq box5674_5_gram19_run (by decide +kernel)

private def box5674_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram18_right.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3a3b2b3a2ba3232bab2a5a295a2b3b2a395a2b3a2ba52a2b3b2a3ba93b932a397a295a2b3b2a3ba93))).map Grid.toRows)
private def box5674_5_gram20_run0 : Option (Grid 12) := box5674_5_gram20_run0Rows.map Grid.ofRows
private theorem box5674_5_gram20_run0_eq : (box5674_5_gram18_right.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3a3b2b3a2ba3232bab2a5a295a2b3b2a395a2b3a2ba52a2b3b2a3ba93b932a397a295a2b3b2a3ba93)) = box5674_5_gram20_run0 := by decide +kernel

private def box5674_5_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram20_run0.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3a3b2b3a2ba3232bab2a5a295a2b3b2a395a2b3a2ba52a2b3))).map Grid.toRows)
private def box5674_5_gram20_run8 : Option (Grid 12) := box5674_5_gram20_run8Rows.map Grid.ofRows
private theorem box5674_5_gram20_run8_eq : (box5674_5_gram20_run0.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3a3b2b3a2ba3232bab2a5a295a2b3b2a395a2b3a2ba52a2b3)) = box5674_5_gram20_run8 := by decide +kernel

private def box5674_5_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram20_run8.bind (run row5674Orientation.signs 7 0x92a5a2b3b2a3a3b2b3a2ba3232ba))).map Grid.toRows)
private def box5674_5_gram20_run16 : Option (Grid 12) := box5674_5_gram20_run16Rows.map Grid.ofRows
private theorem box5674_5_gram20_run16_eq : (box5674_5_gram20_run8.bind (run row5674Orientation.signs 7 0x92a5a2b3b2a3a3b2b3a2ba3232ba)) = box5674_5_gram20_run16 := by decide +kernel

private theorem box5674_5_gram20_run : box5674_5_gram18_right.bind (run row5674Orientation.signs 23 0x92a5a2b3b2a3a3b2b3a2ba3232bab2a5a295a2b3b2a395a2b3a2ba52a2b3b2a3ba93b932a397a295a2b3b2a3ba93) = box5674_5_gram20_run16 :=
  run_from_eq row5674Orientation.signs 8 15 0x92a5a2b3b2a3a3b2b3a2ba3232bab2a5a295a2b3b2a395a2b3a2ba52a2b3b2a3ba93b932a397a295a2b3b2a3ba93 box5674_5_gram20_run0_eq (run_from_eq row5674Orientation.signs 8 7 0x92a5a2b3b2a3a3b2b3a2ba3232bab2a5a295a2b3b2a395a2b3a2ba52a2b3 box5674_5_gram20_run8_eq (box5674_5_gram20_run16_eq))

def box5674_5_gram20 : Tree 12 := .close 23 0x92a5a2b3b2a3a3b2b3a2ba3232bab2a5a295a2b3b2a395a2b3a2ba52a2b3b2a3ba93b932a397a295a2b3b2a3ba93
private theorem box5674_5_gram20_checked : box5674_5_gram20.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram18_right = true :=
  Tree.checkToFrom_close_eq box5674_5_gram20_run (by decide +kernel)

def box5674_5_gram18 : Tree 12 := .split 6 0x95b8b396a293b932a397b293 7 9 (-182626880537307) box5674_5_gram19 box5674_5_gram20
private theorem box5674_5_gram18_checked : box5674_5_gram18.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram16_right = true :=
  Tree.checkToFrom_split_eq box5674_5_gram18_run box5674_5_gram18_left_eq box5674_5_gram18_right_eq box5674_5_gram19_checked box5674_5_gram20_checked

def box5674_5_gram16 : Tree 12 := .split 0 0x0 3 9 (-158101611023793) box5674_5_gram17 box5674_5_gram18
private theorem box5674_5_gram16_checked : box5674_5_gram16.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box5674_5_gram16_run box5674_5_gram16_left_eq box5674_5_gram16_right_eq box5674_5_gram17_checked box5674_5_gram18_checked

def box5674_5_gram4 : Tree 12 := .split 1 0x98a7 1 9 (62497395918159) box5674_5_gram5 box5674_5_gram16
private theorem box5674_5_gram4_checked : box5674_5_gram4.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box5674_5_gram4_run box5674_5_gram4_left_eq box5674_5_gram4_right_eq box5674_5_gram5_checked box5674_5_gram16_checked

private theorem box5674_5_gram21_run : box5674_5_gram3_right.bind (run row5674Orientation.signs 0 0x0) = box5674_5_gram3_right :=
  run_from_zero row5674Orientation.signs 0 box5674_5_gram3_right

private def box5674_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram3_right 0 0 1 9 (62497395918159) false).map Grid.toRows)
private def box5674_5_gram21_left : Option (Grid 12) := box5674_5_gram21_leftRows.map Grid.ofRows
private theorem box5674_5_gram21_left_eq : splitChild? row5674Orientation.signs box5674_5_gram3_right 0 0 1 9 (62497395918159) false = box5674_5_gram21_left := by decide +kernel

private def box5674_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram3_right 0 0 1 9 (62497395918159) true).map Grid.toRows)
private def box5674_5_gram21_right : Option (Grid 12) := box5674_5_gram21_rightRows.map Grid.ofRows
private theorem box5674_5_gram21_right_eq : splitChild? row5674Orientation.signs box5674_5_gram3_right 0 0 1 9 (62497395918159) true = box5674_5_gram21_right := by decide +kernel

private theorem box5674_5_gram22_run : box5674_5_gram21_left.bind (run row5674Orientation.signs 0 0x0) = box5674_5_gram21_left :=
  run_from_zero row5674Orientation.signs 0 box5674_5_gram21_left

private def box5674_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram21_left 0 0 3 9 (-167206537760848) false).map Grid.toRows)
private def box5674_5_gram22_left : Option (Grid 12) := box5674_5_gram22_leftRows.map Grid.ofRows
private theorem box5674_5_gram22_left_eq : splitChild? row5674Orientation.signs box5674_5_gram21_left 0 0 3 9 (-167206537760848) false = box5674_5_gram22_left := by decide +kernel

private def box5674_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram21_left 0 0 3 9 (-167206537760848) true).map Grid.toRows)
private def box5674_5_gram22_right : Option (Grid 12) := box5674_5_gram22_rightRows.map Grid.ofRows
private theorem box5674_5_gram22_right_eq : splitChild? row5674Orientation.signs box5674_5_gram21_left 0 0 3 9 (-167206537760848) true = box5674_5_gram22_right := by decide +kernel

private def box5674_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram22_left.bind (run row5674Orientation.signs 4 0xa063a697a3977693))).map Grid.toRows)
private def box5674_5_gram23_run0 : Option (Grid 12) := box5674_5_gram23_run0Rows.map Grid.ofRows
private theorem box5674_5_gram23_run0_eq : (box5674_5_gram22_left.bind (run row5674Orientation.signs 4 0xa063a697a3977693)) = box5674_5_gram23_run0 := by decide +kernel

private theorem box5674_5_gram23_run : box5674_5_gram22_left.bind (run row5674Orientation.signs 4 0xa063a697a3977693) = box5674_5_gram23_run0 :=
  box5674_5_gram23_run0_eq

private def box5674_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram23_run0 0 0 7 9 (-135871644451701) false).map Grid.toRows)
private def box5674_5_gram23_left : Option (Grid 12) := box5674_5_gram23_leftRows.map Grid.ofRows
private theorem box5674_5_gram23_left_eq : splitChild? row5674Orientation.signs box5674_5_gram23_run0 0 0 7 9 (-135871644451701) false = box5674_5_gram23_left := by decide +kernel

private def box5674_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram23_run0 0 0 7 9 (-135871644451701) true).map Grid.toRows)
private def box5674_5_gram23_right : Option (Grid 12) := box5674_5_gram23_rightRows.map Grid.ofRows
private theorem box5674_5_gram23_right_eq : splitChild? row5674Orientation.signs box5674_5_gram23_run0 0 0 7 9 (-135871644451701) true = box5674_5_gram23_right := by decide +kernel

private def box5674_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram23_left.bind (run row5674Orientation.signs 8 0x804140314391926191737163a697a397))).map Grid.toRows)
private def box5674_5_gram24_run0 : Option (Grid 12) := box5674_5_gram24_run0Rows.map Grid.ofRows
private theorem box5674_5_gram24_run0_eq : (box5674_5_gram23_left.bind (run row5674Orientation.signs 8 0x804140314391926191737163a697a397)) = box5674_5_gram24_run0 := by decide +kernel

private theorem box5674_5_gram24_run : box5674_5_gram23_left.bind (run row5674Orientation.signs 8 0x804140314391926191737163a697a397) = box5674_5_gram24_run0 :=
  box5674_5_gram24_run0_eq

private def box5674_5_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram24_run0 0 0 3 9 (-186605518170479) false).map Grid.toRows)
private def box5674_5_gram24_left : Option (Grid 12) := box5674_5_gram24_leftRows.map Grid.ofRows
private theorem box5674_5_gram24_left_eq : splitChild? row5674Orientation.signs box5674_5_gram24_run0 0 0 3 9 (-186605518170479) false = box5674_5_gram24_left := by decide +kernel

private def box5674_5_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram24_run0 0 0 3 9 (-186605518170479) true).map Grid.toRows)
private def box5674_5_gram24_right : Option (Grid 12) := box5674_5_gram24_rightRows.map Grid.ofRows
private theorem box5674_5_gram24_right_eq : splitChild? row5674Orientation.signs box5674_5_gram24_run0 0 0 3 9 (-186605518170479) true = box5674_5_gram24_right := by decide +kernel

private def box5674_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram24_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_5_gram25_run0 : Option (Grid 12) := box5674_5_gram25_run0Rows.map Grid.ofRows
private theorem box5674_5_gram25_run0_eq : (box5674_5_gram24_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_5_gram25_run0 := by decide +kernel

private theorem box5674_5_gram25_run : box5674_5_gram24_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_5_gram25_run0 :=
  box5674_5_gram25_run0_eq

def box5674_5_gram25 : Tree 12 := .close 1 0x9031
private theorem box5674_5_gram25_checked : box5674_5_gram25.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram24_left = true :=
  Tree.checkToFrom_close_eq box5674_5_gram25_run (by decide +kernel)

private def box5674_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram24_right.bind (run row5674Orientation.signs 8 0x321032a921b6a295b184b24395a2b4324391a2914291926121904270321074a972a9a176a2958194a4937293a1939173716395a2a2919261429021909870a397a1767693a193409390639043))).map Grid.toRows)
private def box5674_5_gram26_run0 : Option (Grid 12) := box5674_5_gram26_run0Rows.map Grid.ofRows
private theorem box5674_5_gram26_run0_eq : (box5674_5_gram24_right.bind (run row5674Orientation.signs 8 0x321032a921b6a295b184b24395a2b4324391a2914291926121904270321074a972a9a176a2958194a4937293a1939173716395a2a2919261429021909870a397a1767693a193409390639043)) = box5674_5_gram26_run0 := by decide +kernel

private def box5674_5_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram26_run0.bind (run row5674Orientation.signs 8 0x321032a921b6a295b184b24395a2b4324391a2914291926121904270321074a972a9a176a2958194a4937293a1939173716395a2a291926142902190))).map Grid.toRows)
private def box5674_5_gram26_run8 : Option (Grid 12) := box5674_5_gram26_run8Rows.map Grid.ofRows
private theorem box5674_5_gram26_run8_eq : (box5674_5_gram26_run0.bind (run row5674Orientation.signs 8 0x321032a921b6a295b184b24395a2b4324391a2914291926121904270321074a972a9a176a2958194a4937293a1939173716395a2a291926142902190)) = box5674_5_gram26_run8 := by decide +kernel

private def box5674_5_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram26_run8.bind (run row5674Orientation.signs 8 0x321032a921b6a295b184b24395a2b4324391a2914291926121904270321074a972a9a176a2958194a4937293))).map Grid.toRows)
private def box5674_5_gram26_run16 : Option (Grid 12) := box5674_5_gram26_run16Rows.map Grid.ofRows
private theorem box5674_5_gram26_run16_eq : (box5674_5_gram26_run8.bind (run row5674Orientation.signs 8 0x321032a921b6a295b184b24395a2b4324391a2914291926121904270321074a972a9a176a2958194a4937293)) = box5674_5_gram26_run16 := by decide +kernel

private def box5674_5_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram26_run16.bind (run row5674Orientation.signs 8 0x321032a921b6a295b184b24395a2b4324391a2914291926121904270))).map Grid.toRows)
private def box5674_5_gram26_run24 : Option (Grid 12) := box5674_5_gram26_run24Rows.map Grid.ofRows
private theorem box5674_5_gram26_run24_eq : (box5674_5_gram26_run16.bind (run row5674Orientation.signs 8 0x321032a921b6a295b184b24395a2b4324391a2914291926121904270)) = box5674_5_gram26_run24 := by decide +kernel

private def box5674_5_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram26_run24.bind (run row5674Orientation.signs 6 0x321032a921b6a295b184b243))).map Grid.toRows)
private def box5674_5_gram26_run32 : Option (Grid 12) := box5674_5_gram26_run32Rows.map Grid.ofRows
private theorem box5674_5_gram26_run32_eq : (box5674_5_gram26_run24.bind (run row5674Orientation.signs 6 0x321032a921b6a295b184b243)) = box5674_5_gram26_run32 := by decide +kernel

private theorem box5674_5_gram26_run : box5674_5_gram24_right.bind (run row5674Orientation.signs 38 0x321032a921b6a295b184b24395a2b4324391a2914291926121904270321074a972a9a176a2958194a4937293a1939173716395a2a2919261429021909870a397a1767693a193409390639043) = box5674_5_gram26_run32 :=
  run_from_eq row5674Orientation.signs 8 30 0x321032a921b6a295b184b24395a2b4324391a2914291926121904270321074a972a9a176a2958194a4937293a1939173716395a2a2919261429021909870a397a1767693a193409390639043 box5674_5_gram26_run0_eq (run_from_eq row5674Orientation.signs 8 22 0x321032a921b6a295b184b24395a2b4324391a2914291926121904270321074a972a9a176a2958194a4937293a1939173716395a2a291926142902190 box5674_5_gram26_run8_eq (run_from_eq row5674Orientation.signs 8 14 0x321032a921b6a295b184b24395a2b4324391a2914291926121904270321074a972a9a176a2958194a4937293 box5674_5_gram26_run16_eq (run_from_eq row5674Orientation.signs 8 6 0x321032a921b6a295b184b24395a2b4324391a2914291926121904270 box5674_5_gram26_run24_eq (box5674_5_gram26_run32_eq))))

def box5674_5_gram26 : Tree 12 := .close 38 0x321032a921b6a295b184b24395a2b4324391a2914291926121904270321074a972a9a176a2958194a4937293a1939173716395a2a2919261429021909870a397a1767693a193409390639043
private theorem box5674_5_gram26_checked : box5674_5_gram26.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram24_right = true :=
  Tree.checkToFrom_close_eq box5674_5_gram26_run (by decide +kernel)

def box5674_5_gram24 : Tree 12 := .split 8 0x804140314391926191737163a697a397 3 9 (-186605518170479) box5674_5_gram25 box5674_5_gram26
private theorem box5674_5_gram24_checked : box5674_5_gram24.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram23_left = true :=
  Tree.checkToFrom_split_eq box5674_5_gram24_run box5674_5_gram24_left_eq box5674_5_gram24_right_eq box5674_5_gram25_checked box5674_5_gram26_checked

private def box5674_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram23_right.bind (run row5674Orientation.signs 8 0xa29595a2a29595a2a29595a2a2914031a173a163716343919261a697a397769391739073))).map Grid.toRows)
private def box5674_5_gram27_run0 : Option (Grid 12) := box5674_5_gram27_run0Rows.map Grid.ofRows
private theorem box5674_5_gram27_run0_eq : (box5674_5_gram23_right.bind (run row5674Orientation.signs 8 0xa29595a2a29595a2a29595a2a2914031a173a163716343919261a697a397769391739073)) = box5674_5_gram27_run0 := by decide +kernel

private def box5674_5_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram27_run0.bind (run row5674Orientation.signs 8 0xa29595a2a29595a2a29595a2a2914031a173a163))).map Grid.toRows)
private def box5674_5_gram27_run8 : Option (Grid 12) := box5674_5_gram27_run8Rows.map Grid.ofRows
private theorem box5674_5_gram27_run8_eq : (box5674_5_gram27_run0.bind (run row5674Orientation.signs 8 0xa29595a2a29595a2a29595a2a2914031a173a163)) = box5674_5_gram27_run8 := by decide +kernel

private def box5674_5_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram27_run8.bind (run row5674Orientation.signs 2 0xa29595a2))).map Grid.toRows)
private def box5674_5_gram27_run16 : Option (Grid 12) := box5674_5_gram27_run16Rows.map Grid.ofRows
private theorem box5674_5_gram27_run16_eq : (box5674_5_gram27_run8.bind (run row5674Orientation.signs 2 0xa29595a2)) = box5674_5_gram27_run16 := by decide +kernel

private theorem box5674_5_gram27_run : box5674_5_gram23_right.bind (run row5674Orientation.signs 18 0xa29595a2a29595a2a29595a2a2914031a173a163716343919261a697a397769391739073) = box5674_5_gram27_run16 :=
  run_from_eq row5674Orientation.signs 8 10 0xa29595a2a29595a2a29595a2a2914031a173a163716343919261a697a397769391739073 box5674_5_gram27_run0_eq (run_from_eq row5674Orientation.signs 8 2 0xa29595a2a29595a2a29595a2a2914031a173a163 box5674_5_gram27_run8_eq (box5674_5_gram27_run16_eq))

private def box5674_5_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram27_run16 0 0 3 9 (-186605518170479) false).map Grid.toRows)
private def box5674_5_gram27_left : Option (Grid 12) := box5674_5_gram27_leftRows.map Grid.ofRows
private theorem box5674_5_gram27_left_eq : splitChild? row5674Orientation.signs box5674_5_gram27_run16 0 0 3 9 (-186605518170479) false = box5674_5_gram27_left := by decide +kernel

private def box5674_5_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram27_run16 0 0 3 9 (-186605518170479) true).map Grid.toRows)
private def box5674_5_gram27_right : Option (Grid 12) := box5674_5_gram27_rightRows.map Grid.ofRows
private theorem box5674_5_gram27_right_eq : splitChild? row5674Orientation.signs box5674_5_gram27_run16 0 0 3 9 (-186605518170479) true = box5674_5_gram27_right := by decide +kernel

private def box5674_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram27_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_5_gram28_run0 : Option (Grid 12) := box5674_5_gram28_run0Rows.map Grid.ofRows
private theorem box5674_5_gram28_run0_eq : (box5674_5_gram27_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_5_gram28_run0 := by decide +kernel

private theorem box5674_5_gram28_run : box5674_5_gram27_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_5_gram28_run0 :=
  box5674_5_gram28_run0_eq

def box5674_5_gram28 : Tree 12 := .close 1 0x9031
private theorem box5674_5_gram28_checked : box5674_5_gram28.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram27_left = true :=
  Tree.checkToFrom_close_eq box5674_5_gram28_run (by decide +kernel)

private def box5674_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram27_right.bind (run row5674Orientation.signs 8 0x9075904395a275a250a2a0929572a2919261403175907290219043a972a95097a176a2957163904395a250a2a492a0924391a291926140314290219043a9a697a397a097a1767693a49391739063))).map Grid.toRows)
private def box5674_5_gram29_run0 : Option (Grid 12) := box5674_5_gram29_run0Rows.map Grid.ofRows
private theorem box5674_5_gram29_run0_eq : (box5674_5_gram27_right.bind (run row5674Orientation.signs 8 0x9075904395a275a250a2a0929572a2919261403175907290219043a972a95097a176a2957163904395a250a2a492a0924391a291926140314290219043a9a697a397a097a1767693a49391739063)) = box5674_5_gram29_run0 := by decide +kernel

private def box5674_5_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram29_run0.bind (run row5674Orientation.signs 8 0x9075904395a275a250a2a0929572a2919261403175907290219043a972a95097a176a2957163904395a250a2a492a0924391a291926140314290219043a9))).map Grid.toRows)
private def box5674_5_gram29_run8 : Option (Grid 12) := box5674_5_gram29_run8Rows.map Grid.ofRows
private theorem box5674_5_gram29_run8_eq : (box5674_5_gram29_run0.bind (run row5674Orientation.signs 8 0x9075904395a275a250a2a0929572a2919261403175907290219043a972a95097a176a2957163904395a250a2a492a0924391a291926140314290219043a9)) = box5674_5_gram29_run8 := by decide +kernel

private def box5674_5_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram29_run8.bind (run row5674Orientation.signs 8 0x9075904395a275a250a2a0929572a2919261403175907290219043a972a95097a176a2957163904395a250a2a492))).map Grid.toRows)
private def box5674_5_gram29_run16 : Option (Grid 12) := box5674_5_gram29_run16Rows.map Grid.ofRows
private theorem box5674_5_gram29_run16_eq : (box5674_5_gram29_run8.bind (run row5674Orientation.signs 8 0x9075904395a275a250a2a0929572a2919261403175907290219043a972a95097a176a2957163904395a250a2a492)) = box5674_5_gram29_run16 := by decide +kernel

private def box5674_5_gram29_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram29_run16.bind (run row5674Orientation.signs 8 0x9075904395a275a250a2a0929572a2919261403175907290219043a972a9))).map Grid.toRows)
private def box5674_5_gram29_run24 : Option (Grid 12) := box5674_5_gram29_run24Rows.map Grid.ofRows
private theorem box5674_5_gram29_run24_eq : (box5674_5_gram29_run16.bind (run row5674Orientation.signs 8 0x9075904395a275a250a2a0929572a2919261403175907290219043a972a9)) = box5674_5_gram29_run24 := by decide +kernel

private def box5674_5_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram29_run24.bind (run row5674Orientation.signs 7 0x9075904395a275a250a2a0929572))).map Grid.toRows)
private def box5674_5_gram29_run32 : Option (Grid 12) := box5674_5_gram29_run32Rows.map Grid.ofRows
private theorem box5674_5_gram29_run32_eq : (box5674_5_gram29_run24.bind (run row5674Orientation.signs 7 0x9075904395a275a250a2a0929572)) = box5674_5_gram29_run32 := by decide +kernel

private theorem box5674_5_gram29_run : box5674_5_gram27_right.bind (run row5674Orientation.signs 39 0x9075904395a275a250a2a0929572a2919261403175907290219043a972a95097a176a2957163904395a250a2a492a0924391a291926140314290219043a9a697a397a097a1767693a49391739063) = box5674_5_gram29_run32 :=
  run_from_eq row5674Orientation.signs 8 31 0x9075904395a275a250a2a0929572a2919261403175907290219043a972a95097a176a2957163904395a250a2a492a0924391a291926140314290219043a9a697a397a097a1767693a49391739063 box5674_5_gram29_run0_eq (run_from_eq row5674Orientation.signs 8 23 0x9075904395a275a250a2a0929572a2919261403175907290219043a972a95097a176a2957163904395a250a2a492a0924391a291926140314290219043a9 box5674_5_gram29_run8_eq (run_from_eq row5674Orientation.signs 8 15 0x9075904395a275a250a2a0929572a2919261403175907290219043a972a95097a176a2957163904395a250a2a492 box5674_5_gram29_run16_eq (run_from_eq row5674Orientation.signs 8 7 0x9075904395a275a250a2a0929572a2919261403175907290219043a972a9 box5674_5_gram29_run24_eq (box5674_5_gram29_run32_eq))))

def box5674_5_gram29 : Tree 12 := .close 39 0x9075904395a275a250a2a0929572a2919261403175907290219043a972a95097a176a2957163904395a250a2a492a0924391a291926140314290219043a9a697a397a097a1767693a49391739063
private theorem box5674_5_gram29_checked : box5674_5_gram29.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram27_right = true :=
  Tree.checkToFrom_close_eq box5674_5_gram29_run (by decide +kernel)

def box5674_5_gram27 : Tree 12 := .split 18 0xa29595a2a29595a2a29595a2a2914031a173a163716343919261a697a397769391739073 3 9 (-186605518170479) box5674_5_gram28 box5674_5_gram29
private theorem box5674_5_gram27_checked : box5674_5_gram27.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram23_right = true :=
  Tree.checkToFrom_split_eq box5674_5_gram27_run box5674_5_gram27_left_eq box5674_5_gram27_right_eq box5674_5_gram28_checked box5674_5_gram29_checked

def box5674_5_gram23 : Tree 12 := .split 4 0xa063a697a3977693 7 9 (-135871644451701) box5674_5_gram24 box5674_5_gram27
private theorem box5674_5_gram23_checked : box5674_5_gram23.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram22_left = true :=
  Tree.checkToFrom_split_eq box5674_5_gram23_run box5674_5_gram23_left_eq box5674_5_gram23_right_eq box5674_5_gram24_checked box5674_5_gram27_checked

private def box5674_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram22_right.bind (run row5674Orientation.signs 8 0xb263b396b932b263b396a063b932a697a3977693b2939063))).map Grid.toRows)
private def box5674_5_gram30_run0 : Option (Grid 12) := box5674_5_gram30_run0Rows.map Grid.ofRows
private theorem box5674_5_gram30_run0_eq : (box5674_5_gram22_right.bind (run row5674Orientation.signs 8 0xb263b396b932b263b396a063b932a697a3977693b2939063)) = box5674_5_gram30_run0 := by decide +kernel

private def box5674_5_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram30_run0.bind (run row5674Orientation.signs 4 0xb263b396b932b263))).map Grid.toRows)
private def box5674_5_gram30_run8 : Option (Grid 12) := box5674_5_gram30_run8Rows.map Grid.ofRows
private theorem box5674_5_gram30_run8_eq : (box5674_5_gram30_run0.bind (run row5674Orientation.signs 4 0xb263b396b932b263)) = box5674_5_gram30_run8 := by decide +kernel

private theorem box5674_5_gram30_run : box5674_5_gram22_right.bind (run row5674Orientation.signs 12 0xb263b396b932b263b396a063b932a697a3977693b2939063) = box5674_5_gram30_run8 :=
  run_from_eq row5674Orientation.signs 8 4 0xb263b396b932b263b396a063b932a697a3977693b2939063 box5674_5_gram30_run0_eq (box5674_5_gram30_run8_eq)

private def box5674_5_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram30_run8 0 0 7 9 (-135871644451701) false).map Grid.toRows)
private def box5674_5_gram30_left : Option (Grid 12) := box5674_5_gram30_leftRows.map Grid.ofRows
private theorem box5674_5_gram30_left_eq : splitChild? row5674Orientation.signs box5674_5_gram30_run8 0 0 7 9 (-135871644451701) false = box5674_5_gram30_left := by decide +kernel

private def box5674_5_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram30_run8 0 0 7 9 (-135871644451701) true).map Grid.toRows)
private def box5674_5_gram30_right : Option (Grid 12) := box5674_5_gram30_rightRows.map Grid.ofRows
private theorem box5674_5_gram30_right_eq : splitChild? row5674Orientation.signs box5674_5_gram30_run8 0 0 7 9 (-135871644451701) true = box5674_5_gram30_right := by decide +kernel

private def box5674_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram30_left.bind (run row5674Orientation.signs 8 0xa120a29595a2a1b3a293b162a397a097))).map Grid.toRows)
private def box5674_5_gram31_run0 : Option (Grid 12) := box5674_5_gram31_run0Rows.map Grid.ofRows
private theorem box5674_5_gram31_run0_eq : (box5674_5_gram30_left.bind (run row5674Orientation.signs 8 0xa120a29595a2a1b3a293b162a397a097)) = box5674_5_gram31_run0 := by decide +kernel

private theorem box5674_5_gram31_run : box5674_5_gram30_left.bind (run row5674Orientation.signs 8 0xa120a29595a2a1b3a293b162a397a097) = box5674_5_gram31_run0 :=
  box5674_5_gram31_run0_eq

private def box5674_5_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram31_run0 0 0 1 9 (40740475077922) false).map Grid.toRows)
private def box5674_5_gram31_left : Option (Grid 12) := box5674_5_gram31_leftRows.map Grid.ofRows
private theorem box5674_5_gram31_left_eq : splitChild? row5674Orientation.signs box5674_5_gram31_run0 0 0 1 9 (40740475077922) false = box5674_5_gram31_left := by decide +kernel

private def box5674_5_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram31_run0 0 0 1 9 (40740475077922) true).map Grid.toRows)
private def box5674_5_gram31_right : Option (Grid 12) := box5674_5_gram31_rightRows.map Grid.ofRows
private theorem box5674_5_gram31_right_eq : splitChild? row5674Orientation.signs box5674_5_gram31_run0 0 0 1 9 (40740475077922) true = box5674_5_gram31_right := by decide +kernel

private def box5674_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram31_left.bind (run row5674Orientation.signs 8 0x9273937292612130321072a93297a295729395a292612130321072a9a2973297a295729395a292613261219072a9a295a29395a2a2919261))).map Grid.toRows)
private def box5674_5_gram32_run0 : Option (Grid 12) := box5674_5_gram32_run0Rows.map Grid.ofRows
private theorem box5674_5_gram32_run0_eq : (box5674_5_gram31_left.bind (run row5674Orientation.signs 8 0x9273937292612130321072a93297a295729395a292612130321072a9a2973297a295729395a292613261219072a9a295a29395a2a2919261)) = box5674_5_gram32_run0 := by decide +kernel

private def box5674_5_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram32_run0.bind (run row5674Orientation.signs 8 0x9273937292612130321072a93297a295729395a292612130321072a9a2973297a295729395a29261))).map Grid.toRows)
private def box5674_5_gram32_run8 : Option (Grid 12) := box5674_5_gram32_run8Rows.map Grid.ofRows
private theorem box5674_5_gram32_run8_eq : (box5674_5_gram32_run0.bind (run row5674Orientation.signs 8 0x9273937292612130321072a93297a295729395a292612130321072a9a2973297a295729395a29261)) = box5674_5_gram32_run8 := by decide +kernel

private def box5674_5_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram32_run8.bind (run row5674Orientation.signs 8 0x9273937292612130321072a93297a295729395a292612130))).map Grid.toRows)
private def box5674_5_gram32_run16 : Option (Grid 12) := box5674_5_gram32_run16Rows.map Grid.ofRows
private theorem box5674_5_gram32_run16_eq : (box5674_5_gram32_run8.bind (run row5674Orientation.signs 8 0x9273937292612130321072a93297a295729395a292612130)) = box5674_5_gram32_run16 := by decide +kernel

private def box5674_5_gram32_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram32_run16.bind (run row5674Orientation.signs 4 0x9273937292612130))).map Grid.toRows)
private def box5674_5_gram32_run24 : Option (Grid 12) := box5674_5_gram32_run24Rows.map Grid.ofRows
private theorem box5674_5_gram32_run24_eq : (box5674_5_gram32_run16.bind (run row5674Orientation.signs 4 0x9273937292612130)) = box5674_5_gram32_run24 := by decide +kernel

private theorem box5674_5_gram32_run : box5674_5_gram31_left.bind (run row5674Orientation.signs 28 0x9273937292612130321072a93297a295729395a292612130321072a9a2973297a295729395a292613261219072a9a295a29395a2a2919261) = box5674_5_gram32_run24 :=
  run_from_eq row5674Orientation.signs 8 20 0x9273937292612130321072a93297a295729395a292612130321072a9a2973297a295729395a292613261219072a9a295a29395a2a2919261 box5674_5_gram32_run0_eq (run_from_eq row5674Orientation.signs 8 12 0x9273937292612130321072a93297a295729395a292612130321072a9a2973297a295729395a29261 box5674_5_gram32_run8_eq (run_from_eq row5674Orientation.signs 8 4 0x9273937292612130321072a93297a295729395a292612130 box5674_5_gram32_run16_eq (box5674_5_gram32_run24_eq)))

def box5674_5_gram32 : Tree 12 := .close 28 0x9273937292612130321072a93297a295729395a292612130321072a9a2973297a295729395a292613261219072a9a295a29395a2a2919261
private theorem box5674_5_gram32_checked : box5674_5_gram32.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram31_left = true :=
  Tree.checkToFrom_close_eq box5674_5_gram32_run (by decide +kernel)

private theorem box5674_5_gram33_run : box5674_5_gram31_right.bind (run row5674Orientation.signs 0 0x0) = box5674_5_gram31_right :=
  run_from_zero row5674Orientation.signs 0 box5674_5_gram31_right

private def box5674_5_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram31_right 0 0 3 9 (-147807557351217) false).map Grid.toRows)
private def box5674_5_gram33_left : Option (Grid 12) := box5674_5_gram33_leftRows.map Grid.ofRows
private theorem box5674_5_gram33_left_eq : splitChild? row5674Orientation.signs box5674_5_gram31_right 0 0 3 9 (-147807557351217) false = box5674_5_gram33_left := by decide +kernel

private def box5674_5_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram31_right 0 0 3 9 (-147807557351217) true).map Grid.toRows)
private def box5674_5_gram33_right : Option (Grid 12) := box5674_5_gram33_rightRows.map Grid.ofRows
private theorem box5674_5_gram33_right_eq : splitChild? row5674Orientation.signs box5674_5_gram31_right 0 0 3 9 (-147807557351217) true = box5674_5_gram33_right := by decide +kernel

private def box5674_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram33_left.bind (run row5674Orientation.signs 8 0x321032a992b621b6a295b184a2b3b961b231b921b430b396b184b2a3ba9395a28192b162b062b932603282919261326121909870b4303210b0a6b396a2b3b2a3ba93a693b062b9324091926180412190a397a097b3968276b2a3ba93729390638043439140919031))).map Grid.toRows)
private def box5674_5_gram34_run0 : Option (Grid 12) := box5674_5_gram34_run0Rows.map Grid.ofRows
private theorem box5674_5_gram34_run0_eq : (box5674_5_gram33_left.bind (run row5674Orientation.signs 8 0x321032a992b621b6a295b184a2b3b961b231b921b430b396b184b2a3ba9395a28192b162b062b932603282919261326121909870b4303210b0a6b396a2b3b2a3ba93a693b062b9324091926180412190a397a097b3968276b2a3ba93729390638043439140919031)) = box5674_5_gram34_run0 := by decide +kernel

private def box5674_5_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram34_run0.bind (run row5674Orientation.signs 8 0x321032a992b621b6a295b184a2b3b961b231b921b430b396b184b2a3ba9395a28192b162b062b932603282919261326121909870b4303210b0a6b396a2b3b2a3ba93a693b062b9324091926180412190a397a097b3968276))).map Grid.toRows)
private def box5674_5_gram34_run8 : Option (Grid 12) := box5674_5_gram34_run8Rows.map Grid.ofRows
private theorem box5674_5_gram34_run8_eq : (box5674_5_gram34_run0.bind (run row5674Orientation.signs 8 0x321032a992b621b6a295b184a2b3b961b231b921b430b396b184b2a3ba9395a28192b162b062b932603282919261326121909870b4303210b0a6b396a2b3b2a3ba93a693b062b9324091926180412190a397a097b3968276)) = box5674_5_gram34_run8 := by decide +kernel

private def box5674_5_gram34_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram34_run8.bind (run row5674Orientation.signs 8 0x321032a992b621b6a295b184a2b3b961b231b921b430b396b184b2a3ba9395a28192b162b062b932603282919261326121909870b4303210b0a6b396a2b3b2a3ba93a693b062b932))).map Grid.toRows)
private def box5674_5_gram34_run16 : Option (Grid 12) := box5674_5_gram34_run16Rows.map Grid.ofRows
private theorem box5674_5_gram34_run16_eq : (box5674_5_gram34_run8.bind (run row5674Orientation.signs 8 0x321032a992b621b6a295b184a2b3b961b231b921b430b396b184b2a3ba9395a28192b162b062b932603282919261326121909870b4303210b0a6b396a2b3b2a3ba93a693b062b932)) = box5674_5_gram34_run16 := by decide +kernel

private def box5674_5_gram34_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram34_run16.bind (run row5674Orientation.signs 8 0x321032a992b621b6a295b184a2b3b961b231b921b430b396b184b2a3ba9395a28192b162b062b932603282919261326121909870b4303210))).map Grid.toRows)
private def box5674_5_gram34_run24 : Option (Grid 12) := box5674_5_gram34_run24Rows.map Grid.ofRows
private theorem box5674_5_gram34_run24_eq : (box5674_5_gram34_run16.bind (run row5674Orientation.signs 8 0x321032a992b621b6a295b184a2b3b961b231b921b430b396b184b2a3ba9395a28192b162b062b932603282919261326121909870b4303210)) = box5674_5_gram34_run24 := by decide +kernel

private def box5674_5_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram34_run24.bind (run row5674Orientation.signs 8 0x321032a992b621b6a295b184a2b3b961b231b921b430b396b184b2a3ba9395a28192b162b062b932))).map Grid.toRows)
private def box5674_5_gram34_run32 : Option (Grid 12) := box5674_5_gram34_run32Rows.map Grid.ofRows
private theorem box5674_5_gram34_run32_eq : (box5674_5_gram34_run24.bind (run row5674Orientation.signs 8 0x321032a992b621b6a295b184a2b3b961b231b921b430b396b184b2a3ba9395a28192b162b062b932)) = box5674_5_gram34_run32 := by decide +kernel

private def box5674_5_gram34_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram34_run32.bind (run row5674Orientation.signs 8 0x321032a992b621b6a295b184a2b3b961b231b921b430b396))).map Grid.toRows)
private def box5674_5_gram34_run40 : Option (Grid 12) := box5674_5_gram34_run40Rows.map Grid.ofRows
private theorem box5674_5_gram34_run40_eq : (box5674_5_gram34_run32.bind (run row5674Orientation.signs 8 0x321032a992b621b6a295b184a2b3b961b231b921b430b396)) = box5674_5_gram34_run40 := by decide +kernel

private def box5674_5_gram34_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram34_run40.bind (run row5674Orientation.signs 4 0x321032a992b621b6))).map Grid.toRows)
private def box5674_5_gram34_run48 : Option (Grid 12) := box5674_5_gram34_run48Rows.map Grid.ofRows
private theorem box5674_5_gram34_run48_eq : (box5674_5_gram34_run40.bind (run row5674Orientation.signs 4 0x321032a992b621b6)) = box5674_5_gram34_run48 := by decide +kernel

private theorem box5674_5_gram34_run : box5674_5_gram33_left.bind (run row5674Orientation.signs 52 0x321032a992b621b6a295b184a2b3b961b231b921b430b396b184b2a3ba9395a28192b162b062b932603282919261326121909870b4303210b0a6b396a2b3b2a3ba93a693b062b9324091926180412190a397a097b3968276b2a3ba93729390638043439140919031) = box5674_5_gram34_run48 :=
  run_from_eq row5674Orientation.signs 8 44 0x321032a992b621b6a295b184a2b3b961b231b921b430b396b184b2a3ba9395a28192b162b062b932603282919261326121909870b4303210b0a6b396a2b3b2a3ba93a693b062b9324091926180412190a397a097b3968276b2a3ba93729390638043439140919031 box5674_5_gram34_run0_eq (run_from_eq row5674Orientation.signs 8 36 0x321032a992b621b6a295b184a2b3b961b231b921b430b396b184b2a3ba9395a28192b162b062b932603282919261326121909870b4303210b0a6b396a2b3b2a3ba93a693b062b9324091926180412190a397a097b3968276 box5674_5_gram34_run8_eq (run_from_eq row5674Orientation.signs 8 28 0x321032a992b621b6a295b184a2b3b961b231b921b430b396b184b2a3ba9395a28192b162b062b932603282919261326121909870b4303210b0a6b396a2b3b2a3ba93a693b062b932 box5674_5_gram34_run16_eq (run_from_eq row5674Orientation.signs 8 20 0x321032a992b621b6a295b184a2b3b961b231b921b430b396b184b2a3ba9395a28192b162b062b932603282919261326121909870b4303210 box5674_5_gram34_run24_eq (run_from_eq row5674Orientation.signs 8 12 0x321032a992b621b6a295b184a2b3b961b231b921b430b396b184b2a3ba9395a28192b162b062b932 box5674_5_gram34_run32_eq (run_from_eq row5674Orientation.signs 8 4 0x321032a992b621b6a295b184a2b3b961b231b921b430b396 box5674_5_gram34_run40_eq (box5674_5_gram34_run48_eq))))))

def box5674_5_gram34 : Tree 12 := .close 52 0x321032a992b621b6a295b184a2b3b961b231b921b430b396b184b2a3ba9395a28192b162b062b932603282919261326121909870b4303210b0a6b396a2b3b2a3ba93a693b062b9324091926180412190a397a097b3968276b2a3ba93729390638043439140919031
private theorem box5674_5_gram34_checked : box5674_5_gram34.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram33_left = true :=
  Tree.checkToFrom_close_eq box5674_5_gram34_run (by decide +kernel)

private def box5674_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram33_right.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3ba5295212130321051a9a2b351b3b2a3ba93b162b932a13292612130a397b3963296b293a193b932))).map Grid.toRows)
private def box5674_5_gram35_run0 : Option (Grid 12) := box5674_5_gram35_run0Rows.map Grid.ofRows
private theorem box5674_5_gram35_run0_eq : (box5674_5_gram33_right.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3ba5295212130321051a9a2b351b3b2a3ba93b162b932a13292612130a397b3963296b293a193b932)) = box5674_5_gram35_run0 := by decide +kernel

private def box5674_5_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram35_run0.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3ba5295212130321051a9a2b351b3b2a3ba93b162b932a132))).map Grid.toRows)
private def box5674_5_gram35_run8 : Option (Grid 12) := box5674_5_gram35_run8Rows.map Grid.ofRows
private theorem box5674_5_gram35_run8_eq : (box5674_5_gram35_run0.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3ba5295212130321051a9a2b351b3b2a3ba93b162b932a132)) = box5674_5_gram35_run8 := by decide +kernel

private def box5674_5_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram35_run8.bind (run row5674Orientation.signs 7 0x92a5a2b3b2a3ba52952121303210))).map Grid.toRows)
private def box5674_5_gram35_run16 : Option (Grid 12) := box5674_5_gram35_run16Rows.map Grid.ofRows
private theorem box5674_5_gram35_run16_eq : (box5674_5_gram35_run8.bind (run row5674Orientation.signs 7 0x92a5a2b3b2a3ba52952121303210)) = box5674_5_gram35_run16 := by decide +kernel

private theorem box5674_5_gram35_run : box5674_5_gram33_right.bind (run row5674Orientation.signs 23 0x92a5a2b3b2a3ba5295212130321051a9a2b351b3b2a3ba93b162b932a13292612130a397b3963296b293a193b932) = box5674_5_gram35_run16 :=
  run_from_eq row5674Orientation.signs 8 15 0x92a5a2b3b2a3ba5295212130321051a9a2b351b3b2a3ba93b162b932a13292612130a397b3963296b293a193b932 box5674_5_gram35_run0_eq (run_from_eq row5674Orientation.signs 8 7 0x92a5a2b3b2a3ba5295212130321051a9a2b351b3b2a3ba93b162b932a132 box5674_5_gram35_run8_eq (box5674_5_gram35_run16_eq))

def box5674_5_gram35 : Tree 12 := .close 23 0x92a5a2b3b2a3ba5295212130321051a9a2b351b3b2a3ba93b162b932a13292612130a397b3963296b293a193b932
private theorem box5674_5_gram35_checked : box5674_5_gram35.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram33_right = true :=
  Tree.checkToFrom_close_eq box5674_5_gram35_run (by decide +kernel)

def box5674_5_gram33 : Tree 12 := .split 0 0x0 3 9 (-147807557351217) box5674_5_gram34 box5674_5_gram35
private theorem box5674_5_gram33_checked : box5674_5_gram33.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram31_right = true :=
  Tree.checkToFrom_split_eq box5674_5_gram33_run box5674_5_gram33_left_eq box5674_5_gram33_right_eq box5674_5_gram34_checked box5674_5_gram35_checked

def box5674_5_gram31 : Tree 12 := .split 8 0xa120a29595a2a1b3a293b162a397a097 1 9 (40740475077922) box5674_5_gram32 box5674_5_gram33
private theorem box5674_5_gram31_checked : box5674_5_gram31.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram30_left = true :=
  Tree.checkToFrom_split_eq box5674_5_gram31_run box5674_5_gram31_left_eq box5674_5_gram31_right_eq box5674_5_gram32_checked box5674_5_gram33_checked

private def box5674_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram30_right.bind (run row5674Orientation.signs 8 0xa29595a2a29595a2a295a1b3a293a173716395a2b1628041403143a9a397a297b39676937293b932))).map Grid.toRows)
private def box5674_5_gram36_run0 : Option (Grid 12) := box5674_5_gram36_run0Rows.map Grid.ofRows
private theorem box5674_5_gram36_run0_eq : (box5674_5_gram30_right.bind (run row5674Orientation.signs 8 0xa29595a2a29595a2a295a1b3a293a173716395a2b1628041403143a9a397a297b39676937293b932)) = box5674_5_gram36_run0 := by decide +kernel

private def box5674_5_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram36_run0.bind (run row5674Orientation.signs 8 0xa29595a2a29595a2a295a1b3a293a173716395a2b1628041))).map Grid.toRows)
private def box5674_5_gram36_run8 : Option (Grid 12) := box5674_5_gram36_run8Rows.map Grid.ofRows
private theorem box5674_5_gram36_run8_eq : (box5674_5_gram36_run0.bind (run row5674Orientation.signs 8 0xa29595a2a29595a2a295a1b3a293a173716395a2b1628041)) = box5674_5_gram36_run8 := by decide +kernel

private def box5674_5_gram36_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram36_run8.bind (run row5674Orientation.signs 4 0xa29595a2a29595a2))).map Grid.toRows)
private def box5674_5_gram36_run16 : Option (Grid 12) := box5674_5_gram36_run16Rows.map Grid.ofRows
private theorem box5674_5_gram36_run16_eq : (box5674_5_gram36_run8.bind (run row5674Orientation.signs 4 0xa29595a2a29595a2)) = box5674_5_gram36_run16 := by decide +kernel

private theorem box5674_5_gram36_run : box5674_5_gram30_right.bind (run row5674Orientation.signs 20 0xa29595a2a29595a2a295a1b3a293a173716395a2b1628041403143a9a397a297b39676937293b932) = box5674_5_gram36_run16 :=
  run_from_eq row5674Orientation.signs 8 12 0xa29595a2a29595a2a295a1b3a293a173716395a2b1628041403143a9a397a297b39676937293b932 box5674_5_gram36_run0_eq (run_from_eq row5674Orientation.signs 8 4 0xa29595a2a29595a2a295a1b3a293a173716395a2b1628041 box5674_5_gram36_run8_eq (box5674_5_gram36_run16_eq))

private def box5674_5_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram36_run16 0 0 1 9 (40740475077922) false).map Grid.toRows)
private def box5674_5_gram36_left : Option (Grid 12) := box5674_5_gram36_leftRows.map Grid.ofRows
private theorem box5674_5_gram36_left_eq : splitChild? row5674Orientation.signs box5674_5_gram36_run16 0 0 1 9 (40740475077922) false = box5674_5_gram36_left := by decide +kernel

private def box5674_5_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram36_run16 0 0 1 9 (40740475077922) true).map Grid.toRows)
private def box5674_5_gram36_right : Option (Grid 12) := box5674_5_gram36_rightRows.map Grid.ofRows
private theorem box5674_5_gram36_right_eq : splitChild? row5674Orientation.signs box5674_5_gram36_run16 0 0 1 9 (40740475077922) true = box5674_5_gram36_right := by decide +kernel

private def box5674_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram36_left.bind (run row5674Orientation.signs 8 0x62b1b291b9619261b92121303210329772a5a295b1847293b24395a28192b162b432b291a29182914291926143217590987042704230213032103297b396a17672a5a295b1847293906395a290725062b932b4326032a6917491a291429192618041759042302130321072a93297b396a176a29581947293b263906395a271925062b9326032a691a2919261326121909870321072a9b396a176a295b263906395a27192b9326032a691a29192613261804142902190321072a9a2958194a173906395a271926032a2919261326140312190987072a98276a295a173804395a24391a291409192617190))).map Grid.toRows)
private def box5674_5_gram37_run0 : Option (Grid 12) := box5674_5_gram37_run0Rows.map Grid.ofRows
private theorem box5674_5_gram37_run0_eq : (box5674_5_gram36_left.bind (run row5674Orientation.signs 8 0x62b1b291b9619261b92121303210329772a5a295b1847293b24395a28192b162b432b291a29182914291926143217590987042704230213032103297b396a17672a5a295b1847293906395a290725062b932b4326032a6917491a291429192618041759042302130321072a93297b396a176a29581947293b263906395a271925062b9326032a691a2919261326121909870321072a9b396a176a295b263906395a27192b9326032a691a29192613261804142902190321072a9a2958194a173906395a271926032a2919261326140312190987072a98276a295a173804395a24391a291409192617190)) = box5674_5_gram37_run0 := by decide +kernel

private def box5674_5_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram37_run0.bind (run row5674Orientation.signs 8 0x62b1b291b9619261b92121303210329772a5a295b1847293b24395a28192b162b432b291a29182914291926143217590987042704230213032103297b396a17672a5a295b1847293906395a290725062b932b4326032a6917491a291429192618041759042302130321072a93297b396a176a29581947293b263906395a271925062b9326032a691a2919261326121909870321072a9b396a176a295b263906395a27192b9326032a691a29192613261804142902190321072a9a2958194a173906395a271926032a2919261326140312190987072a98276a295))).map Grid.toRows)
private def box5674_5_gram37_run8 : Option (Grid 12) := box5674_5_gram37_run8Rows.map Grid.ofRows
private theorem box5674_5_gram37_run8_eq : (box5674_5_gram37_run0.bind (run row5674Orientation.signs 8 0x62b1b291b9619261b92121303210329772a5a295b1847293b24395a28192b162b432b291a29182914291926143217590987042704230213032103297b396a17672a5a295b1847293906395a290725062b932b4326032a6917491a291429192618041759042302130321072a93297b396a176a29581947293b263906395a271925062b9326032a691a2919261326121909870321072a9b396a176a295b263906395a27192b9326032a691a29192613261804142902190321072a9a2958194a173906395a271926032a2919261326140312190987072a98276a295)) = box5674_5_gram37_run8 := by decide +kernel

private def box5674_5_gram37_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram37_run8.bind (run row5674Orientation.signs 8 0x62b1b291b9619261b92121303210329772a5a295b1847293b24395a28192b162b432b291a29182914291926143217590987042704230213032103297b396a17672a5a295b1847293906395a290725062b932b4326032a6917491a291429192618041759042302130321072a93297b396a176a29581947293b263906395a271925062b9326032a691a2919261326121909870321072a9b396a176a295b263906395a27192b9326032a691a29192613261804142902190321072a9a2958194a173906395a271926032a291))).map Grid.toRows)
private def box5674_5_gram37_run16 : Option (Grid 12) := box5674_5_gram37_run16Rows.map Grid.ofRows
private theorem box5674_5_gram37_run16_eq : (box5674_5_gram37_run8.bind (run row5674Orientation.signs 8 0x62b1b291b9619261b92121303210329772a5a295b1847293b24395a28192b162b432b291a29182914291926143217590987042704230213032103297b396a17672a5a295b1847293906395a290725062b932b4326032a6917491a291429192618041759042302130321072a93297b396a176a29581947293b263906395a271925062b9326032a691a2919261326121909870321072a9b396a176a295b263906395a27192b9326032a691a29192613261804142902190321072a9a2958194a173906395a271926032a291)) = box5674_5_gram37_run16 := by decide +kernel

private def box5674_5_gram37_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram37_run16.bind (run row5674Orientation.signs 8 0x62b1b291b9619261b92121303210329772a5a295b1847293b24395a28192b162b432b291a29182914291926143217590987042704230213032103297b396a17672a5a295b1847293906395a290725062b932b4326032a6917491a291429192618041759042302130321072a93297b396a176a29581947293b263906395a271925062b9326032a691a2919261326121909870321072a9b396a176a295b263906395a27192b9326032a691a29192613261804142902190321072a9))).map Grid.toRows)
private def box5674_5_gram37_run24 : Option (Grid 12) := box5674_5_gram37_run24Rows.map Grid.ofRows
private theorem box5674_5_gram37_run24_eq : (box5674_5_gram37_run16.bind (run row5674Orientation.signs 8 0x62b1b291b9619261b92121303210329772a5a295b1847293b24395a28192b162b432b291a29182914291926143217590987042704230213032103297b396a17672a5a295b1847293906395a290725062b932b4326032a6917491a291429192618041759042302130321072a93297b396a176a29581947293b263906395a271925062b9326032a691a2919261326121909870321072a9b396a176a295b263906395a27192b9326032a691a29192613261804142902190321072a9)) = box5674_5_gram37_run24 := by decide +kernel

private def box5674_5_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram37_run24.bind (run row5674Orientation.signs 8 0x62b1b291b9619261b92121303210329772a5a295b1847293b24395a28192b162b432b291a29182914291926143217590987042704230213032103297b396a17672a5a295b1847293906395a290725062b932b4326032a6917491a291429192618041759042302130321072a93297b396a176a29581947293b263906395a271925062b9326032a691a2919261326121909870321072a9b396a176a295b263906395a27192b9326032a691))).map Grid.toRows)
private def box5674_5_gram37_run32 : Option (Grid 12) := box5674_5_gram37_run32Rows.map Grid.ofRows
private theorem box5674_5_gram37_run32_eq : (box5674_5_gram37_run24.bind (run row5674Orientation.signs 8 0x62b1b291b9619261b92121303210329772a5a295b1847293b24395a28192b162b432b291a29182914291926143217590987042704230213032103297b396a17672a5a295b1847293906395a290725062b932b4326032a6917491a291429192618041759042302130321072a93297b396a176a29581947293b263906395a271925062b9326032a691a2919261326121909870321072a9b396a176a295b263906395a27192b9326032a691)) = box5674_5_gram37_run32 := by decide +kernel

private def box5674_5_gram37_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram37_run32.bind (run row5674Orientation.signs 8 0x62b1b291b9619261b92121303210329772a5a295b1847293b24395a28192b162b432b291a29182914291926143217590987042704230213032103297b396a17672a5a295b1847293906395a290725062b932b4326032a6917491a291429192618041759042302130321072a93297b396a176a29581947293b263906395a271925062b9326032a691a2919261326121909870321072a9b396a176))).map Grid.toRows)
private def box5674_5_gram37_run40 : Option (Grid 12) := box5674_5_gram37_run40Rows.map Grid.ofRows
private theorem box5674_5_gram37_run40_eq : (box5674_5_gram37_run32.bind (run row5674Orientation.signs 8 0x62b1b291b9619261b92121303210329772a5a295b1847293b24395a28192b162b432b291a29182914291926143217590987042704230213032103297b396a17672a5a295b1847293906395a290725062b932b4326032a6917491a291429192618041759042302130321072a93297b396a176a29581947293b263906395a271925062b9326032a691a2919261326121909870321072a9b396a176)) = box5674_5_gram37_run40 := by decide +kernel

private def box5674_5_gram37_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram37_run40.bind (run row5674Orientation.signs 8 0x62b1b291b9619261b92121303210329772a5a295b1847293b24395a28192b162b432b291a29182914291926143217590987042704230213032103297b396a17672a5a295b1847293906395a290725062b932b4326032a6917491a291429192618041759042302130321072a93297b396a176a29581947293b263906395a271925062b9326032a691a291))).map Grid.toRows)
private def box5674_5_gram37_run48 : Option (Grid 12) := box5674_5_gram37_run48Rows.map Grid.ofRows
private theorem box5674_5_gram37_run48_eq : (box5674_5_gram37_run40.bind (run row5674Orientation.signs 8 0x62b1b291b9619261b92121303210329772a5a295b1847293b24395a28192b162b432b291a29182914291926143217590987042704230213032103297b396a17672a5a295b1847293906395a290725062b932b4326032a6917491a291429192618041759042302130321072a93297b396a176a29581947293b263906395a271925062b9326032a691a291)) = box5674_5_gram37_run48 := by decide +kernel

private def box5674_5_gram37_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram37_run48.bind (run row5674Orientation.signs 8 0x62b1b291b9619261b92121303210329772a5a295b1847293b24395a28192b162b432b291a29182914291926143217590987042704230213032103297b396a17672a5a295b1847293906395a290725062b932b4326032a6917491a291429192618041759042302130321072a93297b396a176a29581947293b263))).map Grid.toRows)
private def box5674_5_gram37_run56 : Option (Grid 12) := box5674_5_gram37_run56Rows.map Grid.ofRows
private theorem box5674_5_gram37_run56_eq : (box5674_5_gram37_run48.bind (run row5674Orientation.signs 8 0x62b1b291b9619261b92121303210329772a5a295b1847293b24395a28192b162b432b291a29182914291926143217590987042704230213032103297b396a17672a5a295b1847293906395a290725062b932b4326032a6917491a291429192618041759042302130321072a93297b396a176a29581947293b263)) = box5674_5_gram37_run56 := by decide +kernel

private def box5674_5_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram37_run56.bind (run row5674Orientation.signs 8 0x62b1b291b9619261b92121303210329772a5a295b1847293b24395a28192b162b432b291a29182914291926143217590987042704230213032103297b396a17672a5a295b1847293906395a290725062b932b4326032a6917491a2914291926180417590423021303210))).map Grid.toRows)
private def box5674_5_gram37_run64 : Option (Grid 12) := box5674_5_gram37_run64Rows.map Grid.ofRows
private theorem box5674_5_gram37_run64_eq : (box5674_5_gram37_run56.bind (run row5674Orientation.signs 8 0x62b1b291b9619261b92121303210329772a5a295b1847293b24395a28192b162b432b291a29182914291926143217590987042704230213032103297b396a17672a5a295b1847293906395a290725062b932b4326032a6917491a2914291926180417590423021303210)) = box5674_5_gram37_run64 := by decide +kernel

private def box5674_5_gram37_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram37_run64.bind (run row5674Orientation.signs 8 0x62b1b291b9619261b92121303210329772a5a295b1847293b24395a28192b162b432b291a29182914291926143217590987042704230213032103297b396a17672a5a295b1847293906395a290725062b932b4326032a6917491))).map Grid.toRows)
private def box5674_5_gram37_run72 : Option (Grid 12) := box5674_5_gram37_run72Rows.map Grid.ofRows
private theorem box5674_5_gram37_run72_eq : (box5674_5_gram37_run64.bind (run row5674Orientation.signs 8 0x62b1b291b9619261b92121303210329772a5a295b1847293b24395a28192b162b432b291a29182914291926143217590987042704230213032103297b396a17672a5a295b1847293906395a290725062b932b4326032a6917491)) = box5674_5_gram37_run72 := by decide +kernel

private def box5674_5_gram37_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram37_run72.bind (run row5674Orientation.signs 8 0x62b1b291b9619261b92121303210329772a5a295b1847293b24395a28192b162b432b291a29182914291926143217590987042704230213032103297b396a17672a5a295b18472939063))).map Grid.toRows)
private def box5674_5_gram37_run80 : Option (Grid 12) := box5674_5_gram37_run80Rows.map Grid.ofRows
private theorem box5674_5_gram37_run80_eq : (box5674_5_gram37_run72.bind (run row5674Orientation.signs 8 0x62b1b291b9619261b92121303210329772a5a295b1847293b24395a28192b162b432b291a29182914291926143217590987042704230213032103297b396a17672a5a295b18472939063)) = box5674_5_gram37_run80 := by decide +kernel

private def box5674_5_gram37_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram37_run80.bind (run row5674Orientation.signs 8 0x62b1b291b9619261b92121303210329772a5a295b1847293b24395a28192b162b432b291a2918291429192614321759098704270423021303210))).map Grid.toRows)
private def box5674_5_gram37_run88 : Option (Grid 12) := box5674_5_gram37_run88Rows.map Grid.ofRows
private theorem box5674_5_gram37_run88_eq : (box5674_5_gram37_run80.bind (run row5674Orientation.signs 8 0x62b1b291b9619261b92121303210329772a5a295b1847293b24395a28192b162b432b291a2918291429192614321759098704270423021303210)) = box5674_5_gram37_run88 := by decide +kernel

private def box5674_5_gram37_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram37_run88.bind (run row5674Orientation.signs 8 0x62b1b291b9619261b92121303210329772a5a295b1847293b24395a28192b162b432b291a29182914291))).map Grid.toRows)
private def box5674_5_gram37_run96 : Option (Grid 12) := box5674_5_gram37_run96Rows.map Grid.ofRows
private theorem box5674_5_gram37_run96_eq : (box5674_5_gram37_run88.bind (run row5674Orientation.signs 8 0x62b1b291b9619261b92121303210329772a5a295b1847293b24395a28192b162b432b291a29182914291)) = box5674_5_gram37_run96 := by decide +kernel

private def box5674_5_gram37_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram37_run96.bind (run row5674Orientation.signs 8 0x62b1b291b9619261b92121303210329772a5a295b1847293b243))).map Grid.toRows)
private def box5674_5_gram37_run104 : Option (Grid 12) := box5674_5_gram37_run104Rows.map Grid.ofRows
private theorem box5674_5_gram37_run104_eq : (box5674_5_gram37_run96.bind (run row5674Orientation.signs 8 0x62b1b291b9619261b92121303210329772a5a295b1847293b243)) = box5674_5_gram37_run104 := by decide +kernel

private def box5674_5_gram37_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram37_run104.bind (run row5674Orientation.signs 5 0x62b1b291b9619261b921))).map Grid.toRows)
private def box5674_5_gram37_run112 : Option (Grid 12) := box5674_5_gram37_run112Rows.map Grid.ofRows
private theorem box5674_5_gram37_run112_eq : (box5674_5_gram37_run104.bind (run row5674Orientation.signs 5 0x62b1b291b9619261b921)) = box5674_5_gram37_run112 := by decide +kernel

private theorem box5674_5_gram37_run : box5674_5_gram36_left.bind (run row5674Orientation.signs 117 0x62b1b291b9619261b92121303210329772a5a295b1847293b24395a28192b162b432b291a29182914291926143217590987042704230213032103297b396a17672a5a295b1847293906395a290725062b932b4326032a6917491a291429192618041759042302130321072a93297b396a176a29581947293b263906395a271925062b9326032a691a2919261326121909870321072a9b396a176a295b263906395a27192b9326032a691a29192613261804142902190321072a9a2958194a173906395a271926032a2919261326140312190987072a98276a295a173804395a24391a291409192617190) = box5674_5_gram37_run112 :=
  run_from_eq row5674Orientation.signs 8 109 0x62b1b291b9619261b92121303210329772a5a295b1847293b24395a28192b162b432b291a29182914291926143217590987042704230213032103297b396a17672a5a295b1847293906395a290725062b932b4326032a6917491a291429192618041759042302130321072a93297b396a176a29581947293b263906395a271925062b9326032a691a2919261326121909870321072a9b396a176a295b263906395a27192b9326032a691a29192613261804142902190321072a9a2958194a173906395a271926032a2919261326140312190987072a98276a295a173804395a24391a291409192617190 box5674_5_gram37_run0_eq (run_from_eq row5674Orientation.signs 8 101 0x62b1b291b9619261b92121303210329772a5a295b1847293b24395a28192b162b432b291a29182914291926143217590987042704230213032103297b396a17672a5a295b1847293906395a290725062b932b4326032a6917491a291429192618041759042302130321072a93297b396a176a29581947293b263906395a271925062b9326032a691a2919261326121909870321072a9b396a176a295b263906395a27192b9326032a691a29192613261804142902190321072a9a2958194a173906395a271926032a2919261326140312190987072a98276a295 box5674_5_gram37_run8_eq (run_from_eq row5674Orientation.signs 8 93 0x62b1b291b9619261b92121303210329772a5a295b1847293b24395a28192b162b432b291a29182914291926143217590987042704230213032103297b396a17672a5a295b1847293906395a290725062b932b4326032a6917491a291429192618041759042302130321072a93297b396a176a29581947293b263906395a271925062b9326032a691a2919261326121909870321072a9b396a176a295b263906395a27192b9326032a691a29192613261804142902190321072a9a2958194a173906395a271926032a291 box5674_5_gram37_run16_eq (run_from_eq row5674Orientation.signs 8 85 0x62b1b291b9619261b92121303210329772a5a295b1847293b24395a28192b162b432b291a29182914291926143217590987042704230213032103297b396a17672a5a295b1847293906395a290725062b932b4326032a6917491a291429192618041759042302130321072a93297b396a176a29581947293b263906395a271925062b9326032a691a2919261326121909870321072a9b396a176a295b263906395a27192b9326032a691a29192613261804142902190321072a9 box5674_5_gram37_run24_eq (run_from_eq row5674Orientation.signs 8 77 0x62b1b291b9619261b92121303210329772a5a295b1847293b24395a28192b162b432b291a29182914291926143217590987042704230213032103297b396a17672a5a295b1847293906395a290725062b932b4326032a6917491a291429192618041759042302130321072a93297b396a176a29581947293b263906395a271925062b9326032a691a2919261326121909870321072a9b396a176a295b263906395a27192b9326032a691 box5674_5_gram37_run32_eq (run_from_eq row5674Orientation.signs 8 69 0x62b1b291b9619261b92121303210329772a5a295b1847293b24395a28192b162b432b291a29182914291926143217590987042704230213032103297b396a17672a5a295b1847293906395a290725062b932b4326032a6917491a291429192618041759042302130321072a93297b396a176a29581947293b263906395a271925062b9326032a691a2919261326121909870321072a9b396a176 box5674_5_gram37_run40_eq (run_from_eq row5674Orientation.signs 8 61 0x62b1b291b9619261b92121303210329772a5a295b1847293b24395a28192b162b432b291a29182914291926143217590987042704230213032103297b396a17672a5a295b1847293906395a290725062b932b4326032a6917491a291429192618041759042302130321072a93297b396a176a29581947293b263906395a271925062b9326032a691a291 box5674_5_gram37_run48_eq (run_from_eq row5674Orientation.signs 8 53 0x62b1b291b9619261b92121303210329772a5a295b1847293b24395a28192b162b432b291a29182914291926143217590987042704230213032103297b396a17672a5a295b1847293906395a290725062b932b4326032a6917491a291429192618041759042302130321072a93297b396a176a29581947293b263 box5674_5_gram37_run56_eq (run_from_eq row5674Orientation.signs 8 45 0x62b1b291b9619261b92121303210329772a5a295b1847293b24395a28192b162b432b291a29182914291926143217590987042704230213032103297b396a17672a5a295b1847293906395a290725062b932b4326032a6917491a2914291926180417590423021303210 box5674_5_gram37_run64_eq (run_from_eq row5674Orientation.signs 8 37 0x62b1b291b9619261b92121303210329772a5a295b1847293b24395a28192b162b432b291a29182914291926143217590987042704230213032103297b396a17672a5a295b1847293906395a290725062b932b4326032a6917491 box5674_5_gram37_run72_eq (run_from_eq row5674Orientation.signs 8 29 0x62b1b291b9619261b92121303210329772a5a295b1847293b24395a28192b162b432b291a29182914291926143217590987042704230213032103297b396a17672a5a295b18472939063 box5674_5_gram37_run80_eq (run_from_eq row5674Orientation.signs 8 21 0x62b1b291b9619261b92121303210329772a5a295b1847293b24395a28192b162b432b291a2918291429192614321759098704270423021303210 box5674_5_gram37_run88_eq (run_from_eq row5674Orientation.signs 8 13 0x62b1b291b9619261b92121303210329772a5a295b1847293b24395a28192b162b432b291a29182914291 box5674_5_gram37_run96_eq (run_from_eq row5674Orientation.signs 8 5 0x62b1b291b9619261b92121303210329772a5a295b1847293b243 box5674_5_gram37_run104_eq (box5674_5_gram37_run112_eq))))))))))))))

def box5674_5_gram37 : Tree 12 := .close 117 0x62b1b291b9619261b92121303210329772a5a295b1847293b24395a28192b162b432b291a29182914291926143217590987042704230213032103297b396a17672a5a295b1847293906395a290725062b932b4326032a6917491a291429192618041759042302130321072a93297b396a176a29581947293b263906395a271925062b9326032a691a2919261326121909870321072a9b396a176a295b263906395a27192b9326032a691a29192613261804142902190321072a9a2958194a173906395a271926032a2919261326140312190987072a98276a295a173804395a24391a291409192617190
private theorem box5674_5_gram37_checked : box5674_5_gram37.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram36_left = true :=
  Tree.checkToFrom_close_eq box5674_5_gram37_run (by decide +kernel)

private def box5674_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram36_right.bind (run row5674Orientation.signs 2 0x40314391))).map Grid.toRows)
private def box5674_5_gram38_run0 : Option (Grid 12) := box5674_5_gram38_run0Rows.map Grid.ofRows
private theorem box5674_5_gram38_run0_eq : (box5674_5_gram36_right.bind (run row5674Orientation.signs 2 0x40314391)) = box5674_5_gram38_run0 := by decide +kernel

private theorem box5674_5_gram38_run : box5674_5_gram36_right.bind (run row5674Orientation.signs 2 0x40314391) = box5674_5_gram38_run0 :=
  box5674_5_gram38_run0_eq

private def box5674_5_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram38_run0 0 0 3 9 (-147807557351217) false).map Grid.toRows)
private def box5674_5_gram38_left : Option (Grid 12) := box5674_5_gram38_leftRows.map Grid.ofRows
private theorem box5674_5_gram38_left_eq : splitChild? row5674Orientation.signs box5674_5_gram38_run0 0 0 3 9 (-147807557351217) false = box5674_5_gram38_left := by decide +kernel

private def box5674_5_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram38_run0 0 0 3 9 (-147807557351217) true).map Grid.toRows)
private def box5674_5_gram38_right : Option (Grid 12) := box5674_5_gram38_rightRows.map Grid.ofRows
private theorem box5674_5_gram38_right_eq : splitChild? row5674Orientation.signs box5674_5_gram38_run0 0 0 3 9 (-147807557351217) true = box5674_5_gram38_right := by decide +kernel

private def box5674_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram38_left.bind (run row5674Orientation.signs 8 0x21969273321092a7329772a5a295729395a2a29175902190a29595a250626032a291926132613210a176a295716395a2a29121907693a19390639031))).map Grid.toRows)
private def box5674_5_gram39_run0 : Option (Grid 12) := box5674_5_gram39_run0Rows.map Grid.ofRows
private theorem box5674_5_gram39_run0_eq : (box5674_5_gram38_left.bind (run row5674Orientation.signs 8 0x21969273321092a7329772a5a295729395a2a29175902190a29595a250626032a291926132613210a176a295716395a2a29121907693a19390639031)) = box5674_5_gram39_run0 := by decide +kernel

private def box5674_5_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram39_run0.bind (run row5674Orientation.signs 8 0x21969273321092a7329772a5a295729395a2a29175902190a29595a250626032a291926132613210a176a295))).map Grid.toRows)
private def box5674_5_gram39_run8 : Option (Grid 12) := box5674_5_gram39_run8Rows.map Grid.ofRows
private theorem box5674_5_gram39_run8_eq : (box5674_5_gram39_run0.bind (run row5674Orientation.signs 8 0x21969273321092a7329772a5a295729395a2a29175902190a29595a250626032a291926132613210a176a295)) = box5674_5_gram39_run8 := by decide +kernel

private def box5674_5_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram39_run8.bind (run row5674Orientation.signs 8 0x21969273321092a7329772a5a295729395a2a29175902190a29595a2))).map Grid.toRows)
private def box5674_5_gram39_run16 : Option (Grid 12) := box5674_5_gram39_run16Rows.map Grid.ofRows
private theorem box5674_5_gram39_run16_eq : (box5674_5_gram39_run8.bind (run row5674Orientation.signs 8 0x21969273321092a7329772a5a295729395a2a29175902190a29595a2)) = box5674_5_gram39_run16 := by decide +kernel

private def box5674_5_gram39_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram39_run16.bind (run row5674Orientation.signs 6 0x21969273321092a7329772a5))).map Grid.toRows)
private def box5674_5_gram39_run24 : Option (Grid 12) := box5674_5_gram39_run24Rows.map Grid.ofRows
private theorem box5674_5_gram39_run24_eq : (box5674_5_gram39_run16.bind (run row5674Orientation.signs 6 0x21969273321092a7329772a5)) = box5674_5_gram39_run24 := by decide +kernel

private theorem box5674_5_gram39_run : box5674_5_gram38_left.bind (run row5674Orientation.signs 30 0x21969273321092a7329772a5a295729395a2a29175902190a29595a250626032a291926132613210a176a295716395a2a29121907693a19390639031) = box5674_5_gram39_run24 :=
  run_from_eq row5674Orientation.signs 8 22 0x21969273321092a7329772a5a295729395a2a29175902190a29595a250626032a291926132613210a176a295716395a2a29121907693a19390639031 box5674_5_gram39_run0_eq (run_from_eq row5674Orientation.signs 8 14 0x21969273321092a7329772a5a295729395a2a29175902190a29595a250626032a291926132613210a176a295 box5674_5_gram39_run8_eq (run_from_eq row5674Orientation.signs 8 6 0x21969273321092a7329772a5a295729395a2a29175902190a29595a2 box5674_5_gram39_run16_eq (box5674_5_gram39_run24_eq)))

def box5674_5_gram39 : Tree 12 := .close 30 0x21969273321092a7329772a5a295729395a2a29175902190a29595a250626032a291926132613210a176a295716395a2a29121907693a19390639031
private theorem box5674_5_gram39_checked : box5674_5_gram39.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram38_left = true :=
  Tree.checkToFrom_close_eq box5674_5_gram39_run (by decide +kernel)

private def box5674_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram38_right.bind (run row5674Orientation.signs 8 0x32b1b231213032103297b39692a572a5a295b18495a28192b932a29182919261952175909870b4302130321051a93297b39672a5a295a2b3a1b351b3b2a3ba937293906395a2b162b0625062b932a132603292618041759021303210b3963296a295a2b3b2a3ba93906395a25062b93260329261213032103296a2958194a2b3b2a3ba9395a2b9324091926198702130a397b39632968276b293a29380939063b932))).map Grid.toRows)
private def box5674_5_gram40_run0 : Option (Grid 12) := box5674_5_gram40_run0Rows.map Grid.ofRows
private theorem box5674_5_gram40_run0_eq : (box5674_5_gram38_right.bind (run row5674Orientation.signs 8 0x32b1b231213032103297b39692a572a5a295b18495a28192b932a29182919261952175909870b4302130321051a93297b39672a5a295a2b3a1b351b3b2a3ba937293906395a2b162b0625062b932a132603292618041759021303210b3963296a295a2b3b2a3ba93906395a25062b93260329261213032103296a2958194a2b3b2a3ba9395a2b9324091926198702130a397b39632968276b293a29380939063b932)) = box5674_5_gram40_run0 := by decide +kernel

private def box5674_5_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram40_run0.bind (run row5674Orientation.signs 8 0x32b1b231213032103297b39692a572a5a295b18495a28192b932a29182919261952175909870b4302130321051a93297b39672a5a295a2b3a1b351b3b2a3ba937293906395a2b162b0625062b932a132603292618041759021303210b3963296a295a2b3b2a3ba93906395a25062b93260329261213032103296a2958194a2b3b2a3ba9395a2b9324091926198702130a397))).map Grid.toRows)
private def box5674_5_gram40_run8 : Option (Grid 12) := box5674_5_gram40_run8Rows.map Grid.ofRows
private theorem box5674_5_gram40_run8_eq : (box5674_5_gram40_run0.bind (run row5674Orientation.signs 8 0x32b1b231213032103297b39692a572a5a295b18495a28192b932a29182919261952175909870b4302130321051a93297b39672a5a295a2b3a1b351b3b2a3ba937293906395a2b162b0625062b932a132603292618041759021303210b3963296a295a2b3b2a3ba93906395a25062b93260329261213032103296a2958194a2b3b2a3ba9395a2b9324091926198702130a397)) = box5674_5_gram40_run8 := by decide +kernel

private def box5674_5_gram40_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram40_run8.bind (run row5674Orientation.signs 8 0x32b1b231213032103297b39692a572a5a295b18495a28192b932a29182919261952175909870b4302130321051a93297b39672a5a295a2b3a1b351b3b2a3ba937293906395a2b162b0625062b932a132603292618041759021303210b3963296a295a2b3b2a3ba93906395a25062b93260329261213032103296a2958194a2b3b2a3))).map Grid.toRows)
private def box5674_5_gram40_run16 : Option (Grid 12) := box5674_5_gram40_run16Rows.map Grid.ofRows
private theorem box5674_5_gram40_run16_eq : (box5674_5_gram40_run8.bind (run row5674Orientation.signs 8 0x32b1b231213032103297b39692a572a5a295b18495a28192b932a29182919261952175909870b4302130321051a93297b39672a5a295a2b3a1b351b3b2a3ba937293906395a2b162b0625062b932a132603292618041759021303210b3963296a295a2b3b2a3ba93906395a25062b93260329261213032103296a2958194a2b3b2a3)) = box5674_5_gram40_run16 := by decide +kernel

private def box5674_5_gram40_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram40_run16.bind (run row5674Orientation.signs 8 0x32b1b231213032103297b39692a572a5a295b18495a28192b932a29182919261952175909870b4302130321051a93297b39672a5a295a2b3a1b351b3b2a3ba937293906395a2b162b0625062b932a132603292618041759021303210b3963296a295a2b3b2a3ba93906395a25062b9326032))).map Grid.toRows)
private def box5674_5_gram40_run24 : Option (Grid 12) := box5674_5_gram40_run24Rows.map Grid.ofRows
private theorem box5674_5_gram40_run24_eq : (box5674_5_gram40_run16.bind (run row5674Orientation.signs 8 0x32b1b231213032103297b39692a572a5a295b18495a28192b932a29182919261952175909870b4302130321051a93297b39672a5a295a2b3a1b351b3b2a3ba937293906395a2b162b0625062b932a132603292618041759021303210b3963296a295a2b3b2a3ba93906395a25062b9326032)) = box5674_5_gram40_run24 := by decide +kernel

private def box5674_5_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram40_run24.bind (run row5674Orientation.signs 8 0x32b1b231213032103297b39692a572a5a295b18495a28192b932a29182919261952175909870b4302130321051a93297b39672a5a295a2b3a1b351b3b2a3ba937293906395a2b162b0625062b932a132603292618041759021303210b3963296a295))).map Grid.toRows)
private def box5674_5_gram40_run32 : Option (Grid 12) := box5674_5_gram40_run32Rows.map Grid.ofRows
private theorem box5674_5_gram40_run32_eq : (box5674_5_gram40_run24.bind (run row5674Orientation.signs 8 0x32b1b231213032103297b39692a572a5a295b18495a28192b932a29182919261952175909870b4302130321051a93297b39672a5a295a2b3a1b351b3b2a3ba937293906395a2b162b0625062b932a132603292618041759021303210b3963296a295)) = box5674_5_gram40_run32 := by decide +kernel

private def box5674_5_gram40_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram40_run32.bind (run row5674Orientation.signs 8 0x32b1b231213032103297b39692a572a5a295b18495a28192b932a29182919261952175909870b4302130321051a93297b39672a5a295a2b3a1b351b3b2a3ba937293906395a2b162b0625062b932a1326032))).map Grid.toRows)
private def box5674_5_gram40_run40 : Option (Grid 12) := box5674_5_gram40_run40Rows.map Grid.ofRows
private theorem box5674_5_gram40_run40_eq : (box5674_5_gram40_run32.bind (run row5674Orientation.signs 8 0x32b1b231213032103297b39692a572a5a295b18495a28192b932a29182919261952175909870b4302130321051a93297b39672a5a295a2b3a1b351b3b2a3ba937293906395a2b162b0625062b932a1326032)) = box5674_5_gram40_run40 := by decide +kernel

private def box5674_5_gram40_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram40_run40.bind (run row5674Orientation.signs 8 0x32b1b231213032103297b39692a572a5a295b18495a28192b932a29182919261952175909870b4302130321051a93297b39672a5a295a2b3a1b351b3b2a3ba937293))).map Grid.toRows)
private def box5674_5_gram40_run48 : Option (Grid 12) := box5674_5_gram40_run48Rows.map Grid.ofRows
private theorem box5674_5_gram40_run48_eq : (box5674_5_gram40_run40.bind (run row5674Orientation.signs 8 0x32b1b231213032103297b39692a572a5a295b18495a28192b932a29182919261952175909870b4302130321051a93297b39672a5a295a2b3a1b351b3b2a3ba937293)) = box5674_5_gram40_run48 := by decide +kernel

private def box5674_5_gram40_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram40_run48.bind (run row5674Orientation.signs 8 0x32b1b231213032103297b39692a572a5a295b18495a28192b932a29182919261952175909870b4302130321051a93297b396))).map Grid.toRows)
private def box5674_5_gram40_run56 : Option (Grid 12) := box5674_5_gram40_run56Rows.map Grid.ofRows
private theorem box5674_5_gram40_run56_eq : (box5674_5_gram40_run48.bind (run row5674Orientation.signs 8 0x32b1b231213032103297b39692a572a5a295b18495a28192b932a29182919261952175909870b4302130321051a93297b396)) = box5674_5_gram40_run56 := by decide +kernel

private def box5674_5_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram40_run56.bind (run row5674Orientation.signs 8 0x32b1b231213032103297b39692a572a5a295b18495a28192b932a291829192619521))).map Grid.toRows)
private def box5674_5_gram40_run64 : Option (Grid 12) := box5674_5_gram40_run64Rows.map Grid.ofRows
private theorem box5674_5_gram40_run64_eq : (box5674_5_gram40_run56.bind (run row5674Orientation.signs 8 0x32b1b231213032103297b39692a572a5a295b18495a28192b932a291829192619521)) = box5674_5_gram40_run64 := by decide +kernel

private def box5674_5_gram40_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram40_run64.bind (run row5674Orientation.signs 8 0x32b1b231213032103297b39692a572a5a295))).map Grid.toRows)
private def box5674_5_gram40_run72 : Option (Grid 12) := box5674_5_gram40_run72Rows.map Grid.ofRows
private theorem box5674_5_gram40_run72_eq : (box5674_5_gram40_run64.bind (run row5674Orientation.signs 8 0x32b1b231213032103297b39692a572a5a295)) = box5674_5_gram40_run72 := by decide +kernel

private def box5674_5_gram40_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram40_run72.bind (run row5674Orientation.signs 1 0x32b1))).map Grid.toRows)
private def box5674_5_gram40_run80 : Option (Grid 12) := box5674_5_gram40_run80Rows.map Grid.ofRows
private theorem box5674_5_gram40_run80_eq : (box5674_5_gram40_run72.bind (run row5674Orientation.signs 1 0x32b1)) = box5674_5_gram40_run80 := by decide +kernel

private theorem box5674_5_gram40_run : box5674_5_gram38_right.bind (run row5674Orientation.signs 81 0x32b1b231213032103297b39692a572a5a295b18495a28192b932a29182919261952175909870b4302130321051a93297b39672a5a295a2b3a1b351b3b2a3ba937293906395a2b162b0625062b932a132603292618041759021303210b3963296a295a2b3b2a3ba93906395a25062b93260329261213032103296a2958194a2b3b2a3ba9395a2b9324091926198702130a397b39632968276b293a29380939063b932) = box5674_5_gram40_run80 :=
  run_from_eq row5674Orientation.signs 8 73 0x32b1b231213032103297b39692a572a5a295b18495a28192b932a29182919261952175909870b4302130321051a93297b39672a5a295a2b3a1b351b3b2a3ba937293906395a2b162b0625062b932a132603292618041759021303210b3963296a295a2b3b2a3ba93906395a25062b93260329261213032103296a2958194a2b3b2a3ba9395a2b9324091926198702130a397b39632968276b293a29380939063b932 box5674_5_gram40_run0_eq (run_from_eq row5674Orientation.signs 8 65 0x32b1b231213032103297b39692a572a5a295b18495a28192b932a29182919261952175909870b4302130321051a93297b39672a5a295a2b3a1b351b3b2a3ba937293906395a2b162b0625062b932a132603292618041759021303210b3963296a295a2b3b2a3ba93906395a25062b93260329261213032103296a2958194a2b3b2a3ba9395a2b9324091926198702130a397 box5674_5_gram40_run8_eq (run_from_eq row5674Orientation.signs 8 57 0x32b1b231213032103297b39692a572a5a295b18495a28192b932a29182919261952175909870b4302130321051a93297b39672a5a295a2b3a1b351b3b2a3ba937293906395a2b162b0625062b932a132603292618041759021303210b3963296a295a2b3b2a3ba93906395a25062b93260329261213032103296a2958194a2b3b2a3 box5674_5_gram40_run16_eq (run_from_eq row5674Orientation.signs 8 49 0x32b1b231213032103297b39692a572a5a295b18495a28192b932a29182919261952175909870b4302130321051a93297b39672a5a295a2b3a1b351b3b2a3ba937293906395a2b162b0625062b932a132603292618041759021303210b3963296a295a2b3b2a3ba93906395a25062b9326032 box5674_5_gram40_run24_eq (run_from_eq row5674Orientation.signs 8 41 0x32b1b231213032103297b39692a572a5a295b18495a28192b932a29182919261952175909870b4302130321051a93297b39672a5a295a2b3a1b351b3b2a3ba937293906395a2b162b0625062b932a132603292618041759021303210b3963296a295 box5674_5_gram40_run32_eq (run_from_eq row5674Orientation.signs 8 33 0x32b1b231213032103297b39692a572a5a295b18495a28192b932a29182919261952175909870b4302130321051a93297b39672a5a295a2b3a1b351b3b2a3ba937293906395a2b162b0625062b932a1326032 box5674_5_gram40_run40_eq (run_from_eq row5674Orientation.signs 8 25 0x32b1b231213032103297b39692a572a5a295b18495a28192b932a29182919261952175909870b4302130321051a93297b39672a5a295a2b3a1b351b3b2a3ba937293 box5674_5_gram40_run48_eq (run_from_eq row5674Orientation.signs 8 17 0x32b1b231213032103297b39692a572a5a295b18495a28192b932a29182919261952175909870b4302130321051a93297b396 box5674_5_gram40_run56_eq (run_from_eq row5674Orientation.signs 8 9 0x32b1b231213032103297b39692a572a5a295b18495a28192b932a291829192619521 box5674_5_gram40_run64_eq (run_from_eq row5674Orientation.signs 8 1 0x32b1b231213032103297b39692a572a5a295 box5674_5_gram40_run72_eq (box5674_5_gram40_run80_eq))))))))))

def box5674_5_gram40 : Tree 12 := .close 81 0x32b1b231213032103297b39692a572a5a295b18495a28192b932a29182919261952175909870b4302130321051a93297b39672a5a295a2b3a1b351b3b2a3ba937293906395a2b162b0625062b932a132603292618041759021303210b3963296a295a2b3b2a3ba93906395a25062b93260329261213032103296a2958194a2b3b2a3ba9395a2b9324091926198702130a397b39632968276b293a29380939063b932
private theorem box5674_5_gram40_checked : box5674_5_gram40.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram38_right = true :=
  Tree.checkToFrom_close_eq box5674_5_gram40_run (by decide +kernel)

def box5674_5_gram38 : Tree 12 := .split 2 0x40314391 3 9 (-147807557351217) box5674_5_gram39 box5674_5_gram40
private theorem box5674_5_gram38_checked : box5674_5_gram38.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram36_right = true :=
  Tree.checkToFrom_split_eq box5674_5_gram38_run box5674_5_gram38_left_eq box5674_5_gram38_right_eq box5674_5_gram39_checked box5674_5_gram40_checked

def box5674_5_gram36 : Tree 12 := .split 20 0xa29595a2a29595a2a295a1b3a293a173716395a2b1628041403143a9a397a297b39676937293b932 1 9 (40740475077922) box5674_5_gram37 box5674_5_gram38
private theorem box5674_5_gram36_checked : box5674_5_gram36.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram30_right = true :=
  Tree.checkToFrom_split_eq box5674_5_gram36_run box5674_5_gram36_left_eq box5674_5_gram36_right_eq box5674_5_gram37_checked box5674_5_gram38_checked

def box5674_5_gram30 : Tree 12 := .split 12 0xb263b396b932b263b396a063b932a697a3977693b2939063 7 9 (-135871644451701) box5674_5_gram31 box5674_5_gram36
private theorem box5674_5_gram30_checked : box5674_5_gram30.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram22_right = true :=
  Tree.checkToFrom_split_eq box5674_5_gram30_run box5674_5_gram30_left_eq box5674_5_gram30_right_eq box5674_5_gram31_checked box5674_5_gram36_checked

def box5674_5_gram22 : Tree 12 := .split 0 0x0 3 9 (-167206537760848) box5674_5_gram23 box5674_5_gram30
private theorem box5674_5_gram22_checked : box5674_5_gram22.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram21_left = true :=
  Tree.checkToFrom_split_eq box5674_5_gram22_run box5674_5_gram22_left_eq box5674_5_gram22_right_eq box5674_5_gram23_checked box5674_5_gram30_checked

private theorem box5674_5_gram41_run : box5674_5_gram21_right.bind (run row5674Orientation.signs 0 0x0) = box5674_5_gram21_right :=
  run_from_zero row5674Orientation.signs 0 box5674_5_gram21_right

private def box5674_5_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram21_right 0 0 3 9 (-158101611023793) false).map Grid.toRows)
private def box5674_5_gram41_left : Option (Grid 12) := box5674_5_gram41_leftRows.map Grid.ofRows
private theorem box5674_5_gram41_left_eq : splitChild? row5674Orientation.signs box5674_5_gram21_right 0 0 3 9 (-158101611023793) false = box5674_5_gram41_left := by decide +kernel

private def box5674_5_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram21_right 0 0 3 9 (-158101611023793) true).map Grid.toRows)
private def box5674_5_gram41_right : Option (Grid 12) := box5674_5_gram41_rightRows.map Grid.ofRows
private theorem box5674_5_gram41_right_eq : splitChild? row5674Orientation.signs box5674_5_gram21_right 0 0 3 9 (-158101611023793) true = box5674_5_gram41_right := by decide +kernel

private def box5674_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram41_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_5_gram42_run0 : Option (Grid 12) := box5674_5_gram42_run0Rows.map Grid.ofRows
private theorem box5674_5_gram42_run0_eq : (box5674_5_gram41_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_5_gram42_run0 := by decide +kernel

private theorem box5674_5_gram42_run : box5674_5_gram41_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_5_gram42_run0 :=
  box5674_5_gram42_run0_eq

def box5674_5_gram42 : Tree 12 := .close 1 0x9031
private theorem box5674_5_gram42_checked : box5674_5_gram42.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram41_left = true :=
  Tree.checkToFrom_close_eq box5674_5_gram42_run (by decide +kernel)

private def box5674_5_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram41_right.bind (run row5674Orientation.signs 4 0xb396b932b2939063))).map Grid.toRows)
private def box5674_5_gram43_run0 : Option (Grid 12) := box5674_5_gram43_run0Rows.map Grid.ofRows
private theorem box5674_5_gram43_run0_eq : (box5674_5_gram41_right.bind (run row5674Orientation.signs 4 0xb396b932b2939063)) = box5674_5_gram43_run0 := by decide +kernel

private theorem box5674_5_gram43_run : box5674_5_gram41_right.bind (run row5674Orientation.signs 4 0xb396b932b2939063) = box5674_5_gram43_run0 :=
  box5674_5_gram43_run0_eq

private def box5674_5_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram43_run0 0 0 7 9 (-135871644451701) false).map Grid.toRows)
private def box5674_5_gram43_left : Option (Grid 12) := box5674_5_gram43_leftRows.map Grid.ofRows
private theorem box5674_5_gram43_left_eq : splitChild? row5674Orientation.signs box5674_5_gram43_run0 0 0 7 9 (-135871644451701) false = box5674_5_gram43_left := by decide +kernel

private def box5674_5_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram43_run0 0 0 7 9 (-135871644451701) true).map Grid.toRows)
private def box5674_5_gram43_right : Option (Grid 12) := box5674_5_gram43_rightRows.map Grid.ofRows
private theorem box5674_5_gram43_right_eq : splitChild? row5674Orientation.signs box5674_5_gram43_run0 0 0 7 9 (-135871644451701) true = box5674_5_gram43_right := by decide +kernel

private def box5674_5_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram43_left.bind (run row5674Orientation.signs 8 0x312032bab2a5a2b3b2a3ba32a2b3b2a3ba52b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932a2b3b2a3ba52a295a2b3b2a395a2ba52b396a295a2b3b2a3ba9395a2b932a2b3b2a3ba93a293a397))).map Grid.toRows)
private def box5674_5_gram44_run0 : Option (Grid 12) := box5674_5_gram44_run0Rows.map Grid.ofRows
private theorem box5674_5_gram44_run0_eq : (box5674_5_gram43_left.bind (run row5674Orientation.signs 8 0x312032bab2a5a2b3b2a3ba32a2b3b2a3ba52b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932a2b3b2a3ba52a295a2b3b2a395a2ba52b396a295a2b3b2a3ba9395a2b932a2b3b2a3ba93a293a397)) = box5674_5_gram44_run0 := by decide +kernel

private def box5674_5_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram44_run0.bind (run row5674Orientation.signs 8 0x312032bab2a5a2b3b2a3ba32a2b3b2a3ba52b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932a2b3b2a3ba52a295a2b3b2a395a2ba52b396a295a2b3b2a3))).map Grid.toRows)
private def box5674_5_gram44_run8 : Option (Grid 12) := box5674_5_gram44_run8Rows.map Grid.ofRows
private theorem box5674_5_gram44_run8_eq : (box5674_5_gram44_run0.bind (run row5674Orientation.signs 8 0x312032bab2a5a2b3b2a3ba32a2b3b2a3ba52b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932a2b3b2a3ba52a295a2b3b2a395a2ba52b396a295a2b3b2a3)) = box5674_5_gram44_run8 := by decide +kernel

private def box5674_5_gram44_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram44_run8.bind (run row5674Orientation.signs 8 0x312032bab2a5a2b3b2a3ba32a2b3b2a3ba52b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932a2b3b2a3ba52a295))).map Grid.toRows)
private def box5674_5_gram44_run16 : Option (Grid 12) := box5674_5_gram44_run16Rows.map Grid.ofRows
private theorem box5674_5_gram44_run16_eq : (box5674_5_gram44_run8.bind (run row5674Orientation.signs 8 0x312032bab2a5a2b3b2a3ba32a2b3b2a3ba52b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932a2b3b2a3ba52a295)) = box5674_5_gram44_run16 := by decide +kernel

private def box5674_5_gram44_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram44_run16.bind (run row5674Orientation.signs 8 0x312032bab2a5a2b3b2a3ba32a2b3b2a3ba52b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3))).map Grid.toRows)
private def box5674_5_gram44_run24 : Option (Grid 12) := box5674_5_gram44_run24Rows.map Grid.ofRows
private theorem box5674_5_gram44_run24_eq : (box5674_5_gram44_run16.bind (run row5674Orientation.signs 8 0x312032bab2a5a2b3b2a3ba32a2b3b2a3ba52b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3)) = box5674_5_gram44_run24 := by decide +kernel

private def box5674_5_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram44_run24.bind (run row5674Orientation.signs 8 0x312032bab2a5a2b3b2a3ba32a2b3b2a3ba52b396a295a2b3b2a395a2ba52b932b396a295))).map Grid.toRows)
private def box5674_5_gram44_run32 : Option (Grid 12) := box5674_5_gram44_run32Rows.map Grid.ofRows
private theorem box5674_5_gram44_run32_eq : (box5674_5_gram44_run24.bind (run row5674Orientation.signs 8 0x312032bab2a5a2b3b2a3ba32a2b3b2a3ba52b396a295a2b3b2a395a2ba52b932b396a295)) = box5674_5_gram44_run32 := by decide +kernel

private def box5674_5_gram44_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram44_run32.bind (run row5674Orientation.signs 8 0x312032bab2a5a2b3b2a3ba32a2b3b2a3ba52b396))).map Grid.toRows)
private def box5674_5_gram44_run40 : Option (Grid 12) := box5674_5_gram44_run40Rows.map Grid.ofRows
private theorem box5674_5_gram44_run40_eq : (box5674_5_gram44_run32.bind (run row5674Orientation.signs 8 0x312032bab2a5a2b3b2a3ba32a2b3b2a3ba52b396)) = box5674_5_gram44_run40 := by decide +kernel

private def box5674_5_gram44_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram44_run40.bind (run row5674Orientation.signs 2 0x312032ba))).map Grid.toRows)
private def box5674_5_gram44_run48 : Option (Grid 12) := box5674_5_gram44_run48Rows.map Grid.ofRows
private theorem box5674_5_gram44_run48_eq : (box5674_5_gram44_run40.bind (run row5674Orientation.signs 2 0x312032ba)) = box5674_5_gram44_run48 := by decide +kernel

private theorem box5674_5_gram44_run : box5674_5_gram43_left.bind (run row5674Orientation.signs 50 0x312032bab2a5a2b3b2a3ba32a2b3b2a3ba52b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932a2b3b2a3ba52a295a2b3b2a395a2ba52b396a295a2b3b2a3ba9395a2b932a2b3b2a3ba93a293a397) = box5674_5_gram44_run48 :=
  run_from_eq row5674Orientation.signs 8 42 0x312032bab2a5a2b3b2a3ba32a2b3b2a3ba52b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932a2b3b2a3ba52a295a2b3b2a395a2ba52b396a295a2b3b2a3ba9395a2b932a2b3b2a3ba93a293a397 box5674_5_gram44_run0_eq (run_from_eq row5674Orientation.signs 8 34 0x312032bab2a5a2b3b2a3ba32a2b3b2a3ba52b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932a2b3b2a3ba52a295a2b3b2a395a2ba52b396a295a2b3b2a3 box5674_5_gram44_run8_eq (run_from_eq row5674Orientation.signs 8 26 0x312032bab2a5a2b3b2a3ba32a2b3b2a3ba52b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932a2b3b2a3ba52a295 box5674_5_gram44_run16_eq (run_from_eq row5674Orientation.signs 8 18 0x312032bab2a5a2b3b2a3ba32a2b3b2a3ba52b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3 box5674_5_gram44_run24_eq (run_from_eq row5674Orientation.signs 8 10 0x312032bab2a5a2b3b2a3ba32a2b3b2a3ba52b396a295a2b3b2a395a2ba52b932b396a295 box5674_5_gram44_run32_eq (run_from_eq row5674Orientation.signs 8 2 0x312032bab2a5a2b3b2a3ba32a2b3b2a3ba52b396 box5674_5_gram44_run40_eq (box5674_5_gram44_run48_eq))))))

def box5674_5_gram44 : Tree 12 := .close 50 0x312032bab2a5a2b3b2a3ba32a2b3b2a3ba52b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932a2b3b2a3ba52a295a2b3b2a395a2ba52b396a295a2b3b2a3ba9395a2b932a2b3b2a3ba93a293a397
private theorem box5674_5_gram44_checked : box5674_5_gram44.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram43_left = true :=
  Tree.checkToFrom_close_eq box5674_5_gram44_run (by decide +kernel)

private def box5674_5_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram43_right.bind (run row5674Orientation.signs 8 0xb2a3ba93b9324290a295a2b3b2a3ba9395a24091903191737163a397a29776937293))).map Grid.toRows)
private def box5674_5_gram45_run0 : Option (Grid 12) := box5674_5_gram45_run0Rows.map Grid.ofRows
private theorem box5674_5_gram45_run0_eq : (box5674_5_gram43_right.bind (run row5674Orientation.signs 8 0xb2a3ba93b9324290a295a2b3b2a3ba9395a24091903191737163a397a29776937293)) = box5674_5_gram45_run0 := by decide +kernel

private def box5674_5_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram45_run0.bind (run row5674Orientation.signs 8 0xb2a3ba93b9324290a295a2b3b2a3ba9395a2))).map Grid.toRows)
private def box5674_5_gram45_run8 : Option (Grid 12) := box5674_5_gram45_run8Rows.map Grid.ofRows
private theorem box5674_5_gram45_run8_eq : (box5674_5_gram45_run0.bind (run row5674Orientation.signs 8 0xb2a3ba93b9324290a295a2b3b2a3ba9395a2)) = box5674_5_gram45_run8 := by decide +kernel

private def box5674_5_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram45_run8.bind (run row5674Orientation.signs 1 0xb2a3))).map Grid.toRows)
private def box5674_5_gram45_run16 : Option (Grid 12) := box5674_5_gram45_run16Rows.map Grid.ofRows
private theorem box5674_5_gram45_run16_eq : (box5674_5_gram45_run8.bind (run row5674Orientation.signs 1 0xb2a3)) = box5674_5_gram45_run16 := by decide +kernel

private theorem box5674_5_gram45_run : box5674_5_gram43_right.bind (run row5674Orientation.signs 17 0xb2a3ba93b9324290a295a2b3b2a3ba9395a24091903191737163a397a29776937293) = box5674_5_gram45_run16 :=
  run_from_eq row5674Orientation.signs 8 9 0xb2a3ba93b9324290a295a2b3b2a3ba9395a24091903191737163a397a29776937293 box5674_5_gram45_run0_eq (run_from_eq row5674Orientation.signs 8 1 0xb2a3ba93b9324290a295a2b3b2a3ba9395a2 box5674_5_gram45_run8_eq (box5674_5_gram45_run16_eq))

private def box5674_5_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram45_run16 0 0 1 9 (79453407555902) false).map Grid.toRows)
private def box5674_5_gram45_left : Option (Grid 12) := box5674_5_gram45_leftRows.map Grid.ofRows
private theorem box5674_5_gram45_left_eq : splitChild? row5674Orientation.signs box5674_5_gram45_run16 0 0 1 9 (79453407555902) false = box5674_5_gram45_left := by decide +kernel

private def box5674_5_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram45_run16 0 0 1 9 (79453407555902) true).map Grid.toRows)
private def box5674_5_gram45_right : Option (Grid 12) := box5674_5_gram45_rightRows.map Grid.ofRows
private theorem box5674_5_gram45_right_eq : splitChild? row5674Orientation.signs box5674_5_gram45_run16 0 0 1 9 (79453407555902) true = box5674_5_gram45_right := by decide +kernel

private def box5674_5_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram45_left.bind (run row5674Orientation.signs 8 0x8041b430b39682948043b0624391429140919031))).map Grid.toRows)
private def box5674_5_gram46_run0 : Option (Grid 12) := box5674_5_gram46_run0Rows.map Grid.ofRows
private theorem box5674_5_gram46_run0_eq : (box5674_5_gram45_left.bind (run row5674Orientation.signs 8 0x8041b430b39682948043b0624391429140919031)) = box5674_5_gram46_run0 := by decide +kernel

private def box5674_5_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram46_run0.bind (run row5674Orientation.signs 2 0x8041b430))).map Grid.toRows)
private def box5674_5_gram46_run8 : Option (Grid 12) := box5674_5_gram46_run8Rows.map Grid.ofRows
private theorem box5674_5_gram46_run8_eq : (box5674_5_gram46_run0.bind (run row5674Orientation.signs 2 0x8041b430)) = box5674_5_gram46_run8 := by decide +kernel

private theorem box5674_5_gram46_run : box5674_5_gram45_left.bind (run row5674Orientation.signs 10 0x8041b430b39682948043b0624391429140919031) = box5674_5_gram46_run8 :=
  run_from_eq row5674Orientation.signs 8 2 0x8041b430b39682948043b0624391429140919031 box5674_5_gram46_run0_eq (box5674_5_gram46_run8_eq)

private def box5674_5_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram46_run8 0 0 3 9 (-143255093982689) false).map Grid.toRows)
private def box5674_5_gram46_left : Option (Grid 12) := box5674_5_gram46_leftRows.map Grid.ofRows
private theorem box5674_5_gram46_left_eq : splitChild? row5674Orientation.signs box5674_5_gram46_run8 0 0 3 9 (-143255093982689) false = box5674_5_gram46_left := by decide +kernel

private def box5674_5_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram46_run8 0 0 3 9 (-143255093982689) true).map Grid.toRows)
private def box5674_5_gram46_right : Option (Grid 12) := box5674_5_gram46_rightRows.map Grid.ofRows
private theorem box5674_5_gram46_right_eq : splitChild? row5674Orientation.signs box5674_5_gram46_run8 0 0 3 9 (-143255093982689) true = box5674_5_gram46_right := by decide +kernel

private def box5674_5_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram46_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_5_gram47_run0 : Option (Grid 12) := box5674_5_gram47_run0Rows.map Grid.ofRows
private theorem box5674_5_gram47_run0_eq : (box5674_5_gram46_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_5_gram47_run0 := by decide +kernel

private theorem box5674_5_gram47_run : box5674_5_gram46_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_5_gram47_run0 :=
  box5674_5_gram47_run0_eq

def box5674_5_gram47 : Tree 12 := .close 1 0x9031
private theorem box5674_5_gram47_checked : box5674_5_gram47.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram46_left = true :=
  Tree.checkToFrom_close_eq box5674_5_gram47_run (by decide +kernel)

private def box5674_5_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram46_right.bind (run row5674Orientation.signs 8 0xb941b921b430b13021303210b396b1848192b062b932b432b29182914291b961b031b92121303210b396b1848192b162b062b932b43282914291409198702130b3963296b2939063b932))).map Grid.toRows)
private def box5674_5_gram48_run0 : Option (Grid 12) := box5674_5_gram48_run0Rows.map Grid.ofRows
private theorem box5674_5_gram48_run0_eq : (box5674_5_gram46_right.bind (run row5674Orientation.signs 8 0xb941b921b430b13021303210b396b1848192b062b932b432b29182914291b961b031b92121303210b396b1848192b162b062b932b43282914291409198702130b3963296b2939063b932)) = box5674_5_gram48_run0 := by decide +kernel

private def box5674_5_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram48_run0.bind (run row5674Orientation.signs 8 0xb941b921b430b13021303210b396b1848192b062b932b432b29182914291b961b031b92121303210b396b1848192b162b062b932b43282914291))).map Grid.toRows)
private def box5674_5_gram48_run8 : Option (Grid 12) := box5674_5_gram48_run8Rows.map Grid.ofRows
private theorem box5674_5_gram48_run8_eq : (box5674_5_gram48_run0.bind (run row5674Orientation.signs 8 0xb941b921b430b13021303210b396b1848192b062b932b432b29182914291b961b031b92121303210b396b1848192b162b062b932b43282914291)) = box5674_5_gram48_run8 := by decide +kernel

private def box5674_5_gram48_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram48_run8.bind (run row5674Orientation.signs 8 0xb941b921b430b13021303210b396b1848192b062b932b432b29182914291b961b031b92121303210b396))).map Grid.toRows)
private def box5674_5_gram48_run16 : Option (Grid 12) := box5674_5_gram48_run16Rows.map Grid.ofRows
private theorem box5674_5_gram48_run16_eq : (box5674_5_gram48_run8.bind (run row5674Orientation.signs 8 0xb941b921b430b13021303210b396b1848192b062b932b432b29182914291b961b031b92121303210b396)) = box5674_5_gram48_run16 := by decide +kernel

private def box5674_5_gram48_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram48_run16.bind (run row5674Orientation.signs 8 0xb941b921b430b13021303210b396b1848192b062b932b432b291))).map Grid.toRows)
private def box5674_5_gram48_run24 : Option (Grid 12) := box5674_5_gram48_run24Rows.map Grid.ofRows
private theorem box5674_5_gram48_run24_eq : (box5674_5_gram48_run16.bind (run row5674Orientation.signs 8 0xb941b921b430b13021303210b396b1848192b062b932b432b291)) = box5674_5_gram48_run24 := by decide +kernel

private def box5674_5_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram48_run24.bind (run row5674Orientation.signs 5 0xb941b921b430b1302130))).map Grid.toRows)
private def box5674_5_gram48_run32 : Option (Grid 12) := box5674_5_gram48_run32Rows.map Grid.ofRows
private theorem box5674_5_gram48_run32_eq : (box5674_5_gram48_run24.bind (run row5674Orientation.signs 5 0xb941b921b430b1302130)) = box5674_5_gram48_run32 := by decide +kernel

private theorem box5674_5_gram48_run : box5674_5_gram46_right.bind (run row5674Orientation.signs 37 0xb941b921b430b13021303210b396b1848192b062b932b432b29182914291b961b031b92121303210b396b1848192b162b062b932b43282914291409198702130b3963296b2939063b932) = box5674_5_gram48_run32 :=
  run_from_eq row5674Orientation.signs 8 29 0xb941b921b430b13021303210b396b1848192b062b932b432b29182914291b961b031b92121303210b396b1848192b162b062b932b43282914291409198702130b3963296b2939063b932 box5674_5_gram48_run0_eq (run_from_eq row5674Orientation.signs 8 21 0xb941b921b430b13021303210b396b1848192b062b932b432b29182914291b961b031b92121303210b396b1848192b162b062b932b43282914291 box5674_5_gram48_run8_eq (run_from_eq row5674Orientation.signs 8 13 0xb941b921b430b13021303210b396b1848192b062b932b432b29182914291b961b031b92121303210b396 box5674_5_gram48_run16_eq (run_from_eq row5674Orientation.signs 8 5 0xb941b921b430b13021303210b396b1848192b062b932b432b291 box5674_5_gram48_run24_eq (box5674_5_gram48_run32_eq))))

def box5674_5_gram48 : Tree 12 := .close 37 0xb941b921b430b13021303210b396b1848192b062b932b432b29182914291b961b031b92121303210b396b1848192b162b062b932b43282914291409198702130b3963296b2939063b932
private theorem box5674_5_gram48_checked : box5674_5_gram48.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram46_right = true :=
  Tree.checkToFrom_close_eq box5674_5_gram48_run (by decide +kernel)

def box5674_5_gram46 : Tree 12 := .split 10 0x8041b430b39682948043b0624391429140919031 3 9 (-143255093982689) box5674_5_gram47 box5674_5_gram48
private theorem box5674_5_gram46_checked : box5674_5_gram46.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram45_left = true :=
  Tree.checkToFrom_split_eq box5674_5_gram46_run box5674_5_gram46_left_eq box5674_5_gram46_right_eq box5674_5_gram47_checked box5674_5_gram48_checked

private def box5674_5_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram45_right.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_5_gram49_run0 : Option (Grid 12) := box5674_5_gram49_run0Rows.map Grid.ofRows
private theorem box5674_5_gram49_run0_eq : (box5674_5_gram45_right.bind (run row5674Orientation.signs 1 0x9031)) = box5674_5_gram49_run0 := by decide +kernel

private theorem box5674_5_gram49_run : box5674_5_gram45_right.bind (run row5674Orientation.signs 1 0x9031) = box5674_5_gram49_run0 :=
  box5674_5_gram49_run0_eq

def box5674_5_gram49 : Tree 12 := .close 1 0x9031
private theorem box5674_5_gram49_checked : box5674_5_gram49.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram45_right = true :=
  Tree.checkToFrom_close_eq box5674_5_gram49_run (by decide +kernel)

def box5674_5_gram45 : Tree 12 := .split 17 0xb2a3ba93b9324290a295a2b3b2a3ba9395a24091903191737163a397a29776937293 1 9 (79453407555902) box5674_5_gram46 box5674_5_gram49
private theorem box5674_5_gram45_checked : box5674_5_gram45.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram43_right = true :=
  Tree.checkToFrom_split_eq box5674_5_gram45_run box5674_5_gram45_left_eq box5674_5_gram45_right_eq box5674_5_gram46_checked box5674_5_gram49_checked

def box5674_5_gram43 : Tree 12 := .split 4 0xb396b932b2939063 7 9 (-135871644451701) box5674_5_gram44 box5674_5_gram45
private theorem box5674_5_gram43_checked : box5674_5_gram43.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram41_right = true :=
  Tree.checkToFrom_split_eq box5674_5_gram43_run box5674_5_gram43_left_eq box5674_5_gram43_right_eq box5674_5_gram44_checked box5674_5_gram45_checked

def box5674_5_gram41 : Tree 12 := .split 0 0x0 3 9 (-158101611023793) box5674_5_gram42 box5674_5_gram43
private theorem box5674_5_gram41_checked : box5674_5_gram41.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram21_right = true :=
  Tree.checkToFrom_split_eq box5674_5_gram41_run box5674_5_gram41_left_eq box5674_5_gram41_right_eq box5674_5_gram42_checked box5674_5_gram43_checked

def box5674_5_gram21 : Tree 12 := .split 0 0x0 1 9 (62497395918159) box5674_5_gram22 box5674_5_gram41
private theorem box5674_5_gram21_checked : box5674_5_gram21.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box5674_5_gram21_run box5674_5_gram21_left_eq box5674_5_gram21_right_eq box5674_5_gram22_checked box5674_5_gram41_checked

def box5674_5_gram3 : Tree 12 := .split 0 0x0 7 9 (-159249262494504) box5674_5_gram4 box5674_5_gram21
theorem box5674_5_gram3_checked : box5674_5_gram3.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box5674_5_gram3_run box5674_5_gram3_left_eq box5674_5_gram3_right_eq box5674_5_gram4_checked box5674_5_gram21_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
